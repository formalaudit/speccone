// Single-thread scanner for lean4export 3.1.0. This is a term traversal, never
// a checker.
#include <simdjson.h>
#include <zlib.h>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
using Hash = CC_SHA256_CTX;
#define hashinit CC_SHA256_Init
#define hashupdate CC_SHA256_Update
#define hashfinal CC_SHA256_Final
#else
#include <openssl/sha.h>
using Hash = SHA256_CTX;
#define hashinit SHA256_Init
#define hashupdate SHA256_Update
#define hashfinal SHA256_Final
#endif
#include <algorithm>
#include <array>
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using E = simdjson::dom::element;
using U = uint32_t;
using L = uint64_t;
const U NA = UINT32_MAX;
enum Kind { Val, Var, Con, App, Lam, Pi, Let, Proj, Meta };
struct Node {
  unsigned char tag = 0;
  U extra = NA;
  U a = 0, b = 0, c = 0, d = 0;
  Kind k = Val;
  U need = 0;
};
struct Decl {
  U n, t, v = NA;
  string kind;
  vector<U> rules;
};
struct Projection {
  U object, field, defbody, arity, source;
};
struct Work {
  U id, ctx, parent;
};
struct Scope {
  U binder, outer, height;
};
struct Counter {
  L visits = 0, bvars = 0, unbound = 0, direct = 0, named = 0, resolved = 0,
    ctorEdges = 0, producers = 0, boxed = 0, recUses = 0, choices = 0;
  U max_depth = 0;
} stats;
static vector<Node> ns;
static vector<string> names{""};
static vector<Decl> ds;
static unordered_map<U, Projection> named;
static unordered_map<U, U> ctor;
static unordered_set<U> inductive, recursor;
static vector<unsigned char> tags;

// Native-endian scratch files live for one invocation only. The Python side
// re-parses declarations and universe/name records with the reference decoder.
// Extra attributes are decoded lazily, preserving all literal/metadata bytes.
static ofstream metadata, attrs, columns, indexOut, provenance, transfers;
static U levels = 1, bytesExtra = 0;
static vector<U> projIds;
static string_view raw;
static void put(ostream &f, U v) {
  f.write(reinterpret_cast<const char *>(&v), sizeof v);
}
static void listOut(ostream &f, const vector<U> &v) {
  if (v.size() >= NA)
    throw runtime_error("index overflow");
  put(f, U(v.size()));
  f.write(reinterpret_cast<const char *>(v.data()), sizeof(U) * v.size());
}
static void rejectDuplicates(E e) {
  if (e.is_array()) {
    for (auto v : e.get_array().value())
      rejectDuplicates(v);
    return;
  }
  if (!e.is_object())
    return;
  array<string_view, 32> keys;
  size_t count = 0;
  for (auto f : e.get_object().value()) {
    if (count >= keys.size())
      throw runtime_error("oversized expression object");
    for (size_t j = 0; j < count; ++j)
      if (keys[j] == f.key)
        throw runtime_error("duplicate JSON key");
    keys[count++] = f.key;
    if (f.value.is_object() || f.value.is_array())
      rejectDuplicates(f.value);
  }
}
static L record = 0;
U num(E e) {
  uint64_t v = e.get_uint64().value();
  if (v >= NA)
    throw runtime_error("index");
  return U(v);
}
U at(E e, const char *s) { return num(e[s].value()); }
void adddecl(E x, string k) {
  U n = at(x, "name");
  Decl d{n, at(x, "type"), NA, k, {}};
  if (k == "thm" || k == "def" || k == "opaque") {
    auto v = x["value"];
    if (v.error() != simdjson::NO_SUCH_FIELD && !v.value().is_null())
      d.v = num(v.value());
  }
  if (k == "inductive")
    inductive.insert(n);
  if (k == "ctor") {
    ctor[n] = at(x, "induct");
    if (ctor[n] >= names.size())
      throw runtime_error("invalid constructor parent");
  }
  if (k == "rec") {
    recursor.insert(n);
    for (E y : x["rules"].get_array().value())
      d.rules.push_back(at(y, "rhs"));
  }
  if (n >= names.size() || d.t >= ns.size() || (d.v != NA && d.v >= ns.size()))
    throw runtime_error("declaration");
  for (auto rhs : d.rules)
    if (rhs >= ns.size())
      throw runtime_error("recursor RHS");
  ds.push_back(std::move(d));
}
void row(E r) {

  string_view k;
  E e;
  U ie = NA, in = NA, il = NA;
  rejectDuplicates(r);
  if (r.get_object().value().size() > 2)
    throw runtime_error("ambiguous fields");
  for (auto f : r.get_object().value()) {
    if (f.key == "ie")
      ie = num(f.value);
    else if (f.key == "in")
      in = num(f.value);
    else if (f.key == "il")
      il = num(f.value);
    else {
      if (!k.empty())
        throw runtime_error("ambiguous record");
      k = f.key;
      e = f.value;
    }
  }
  if (k.empty() || (ie != NA) + (in != NA) + (il != NA) > 1 ||
      ((record == 1) != (k == "meta")))
    throw runtime_error("invalid metadata or record");
  if (k == "meta" && (ie != NA || in != NA || il != NA))
    throw runtime_error("metadata key");
  if (ie == NA)
    metadata << raw << '\n';
  if (il != NA) {
    if (il != levels++)
      throw runtime_error("level sequence");
    return;
  }
  if (ie != NA) {
    if (ie != ns.size())
      throw runtime_error("noncontiguous");
    Node x;
    bool extra = false;
    if (k == "app") {
      x.tag = 3;
      x.k = App;
      x.a = at(e, "fn");
      x.b = at(e, "arg");
    } else if (k == "bvar") {
      x.k = Var;
      x.a = num(e);
      x.need = x.a + 1;
    } else if (k == "const") {
      x.tag = 2;
      x.k = Con;
      x.a = at(e, "name");
      if (!x.a || x.a >= names.size())
        throw runtime_error("name");
      for (E u : e["us"].get_array().value()) {
        if (num(u) >= levels)
          throw runtime_error("constant level");
        extra = true;
      }
    } else if (k == "proj") {
      x.tag = 7;
      x.k = Proj;
      x.a = at(e, "struct");
      x.b = at(e, "typeName");
      x.c = at(e, "idx");
      if (x.b >= names.size())
        throw runtime_error("projection type");
      projIds.push_back(ie);
      x.extra = x.c;
    } else if (k == "lam" || k == "forallE" || k == "letE") {
      x.tag = k == "lam" ? 4 : k == "letE" ? 6 : 5;
      x.k = k == "lam" ? Lam : k == "letE" ? Let : Pi;
      x.a = at(e, "type");
      x.b = at(e, "body");
      x.c = at(e, "name");
      if (x.c >= names.size())
        throw runtime_error("binder name");
      if (x.k == Let)
        x.d = at(e, "value");
      else {
        auto info = e["binderInfo"].get_string().value();
        if (info != "default" && info != "implicit" &&
            info != "strictImplicit" && info != "instImplicit")
          throw runtime_error("binderInfo");
      }
      extra = true;
    } else if (k == "mdata") {
      x.tag = 10;
      x.k = Meta;
      x.a = at(e, "expr");
      e["data"].value();
      extra = true;
    } else if (k == "sort") {
      x.tag = 1;
      x.a = num(e);
      if (x.a >= levels)
        throw runtime_error("sort level");
    } else if (k == "natVal" || k == "strVal") {
      x.tag = k == "natVal" ? 8 : 9;
      auto val = e.get_string().value();
      if (x.tag == 8 && (val.empty() || val.find_first_not_of("0123456789") !=
                                            string_view::npos))
        throw runtime_error("literal");
      extra = true;
    } else
      throw runtime_error("expression tag");
    if (extra) {
      if (raw.size() + bytesExtra + 1 >= NA)
        throw runtime_error("attribute size limit");
      x.extra = bytesExtra;
      attrs << raw << '\n';
      bytesExtra += U(raw.size() + 1);
    }
    if (x.k >= App) {
      if (x.a >= ie || (x.k <= Let && x.b >= ie) || (x.k == Let && x.d >= ie))
        throw runtime_error("forward ref");
      x.need = ns[x.a].need;
      if (x.k <= Let) {
        U h = ns[x.b].need;
        x.need = max(x.need, h && x.k != App ? h - 1 : h);
      }
      if (x.k == Let)
        x.need = max(x.need, ns[x.d].need);
    }
    // Cache the (metadata-transparent) head and length of every spine.
    // This avoids quadratic scans through successively longer applications.
    if (x.k == App || x.k == Meta) {
      const Node &f = ns[x.a];
      x.c = f.k == Con ? f.a : (f.k == App || f.k == Meta ? f.c : 0);
      x.d = (f.k == App || f.k == Meta ? f.d : 0) + U(x.k == App);
    }
    ns.push_back(x);
  } else if (in != NA) {
    if (in != names.size())
      throw runtime_error("name sequence");
    string n = names.at(at(e, "pre"));
    if (n.size() > 65536)
      throw runtime_error("name length");
    if (!n.empty())
      n += '.';
    if (k == "str") {
      string_view leaf = e["str"].get_string().value();
      if (leaf.find('.') != string_view::npos)
        n += "«" + string(leaf) + "»";
      else
        n += leaf;
    } else if (k == "num")
      n += to_string(e["i"].get_uint64().value());
    else
      throw runtime_error("name kind");
    names.push_back(std::move(n));
  } else if (k == "inductive") {
    for (E y : e["types"].get_array().value())
      adddecl(y, "inductive");
    for (E y : e["ctors"].get_array().value())
      adddecl(y, "ctor");
    for (E y : e["recs"].get_array().value())
      adddecl(y, "rec");
  } else if (k == "meta") {
    if (e["format"]["version"].get_string().value() != "3.1.0")
      throw runtime_error("format");
  } else if (k == "def" || k == "thm" || k == "opaque" || k == "axiom" ||
             k == "quot")
    adddecl(e, string(k));
  else
    throw runtime_error("record tag");
}
U strip(U i) {
  while (ns[i].k == Meta)
    i = ns[i].a;
  return i;
}
U head(U i, vector<U> &args) {
  i = strip(i);
  args.clear();
  while (ns[i].k == App) {
    args.push_back(ns[i].b);
    i = strip(ns[i].a);
  }
  return ns[i].k == Con ? ns[i].a : 0;
}
// Symbolic transfer functions for *actual* exported lambda bodies and
// recursor RHSs. Input numbers are left-to-right (including implicits).
// No spelling of a theorem grants it a transfer. For a CALL, -1 denotes a
// nontrivial operand to evaluate in the captured environment. The shared
// evaluator supplies the caller's values, handles partial/over-application,
// and checks the policy, declaration kind, inductive and field bounds.
enum Transfer : U { ReturnInput, Field, Compose, Call };
static void lower(U root) {
  U b = strip(root), arity = 0;
  while (ns[b].k == Lam) {
    ++arity;
    b = strip(ns[b].b);
  }
  if (!arity)
    return;
  auto input = [&](U i) {
    const Node &x = ns[strip(i)];
    return x.k == Var && x.a < arity ? arity - x.a - 1 : NA;
  };
  auto emit = [&](Transfer op, initializer_list<U> payload) {
    put(transfers, root);
    put(transfers, U(payload.size()) + 3);
    put(transfers, arity);
    put(transfers, b);
    put(transfers, op);
    for (U v : payload)
      put(transfers, v);
  };
  const Node &x = ns[b];
  if (input(b) != NA)
    emit(ReturnInput, {input(b)});
  else if (x.k == Proj && input(x.a) != NA)
    emit(Field, {input(x.a), x.b, x.c});
  else if (x.k == App && x.d <= 64) {
    const Node &inner = ns[strip(x.b)];
    if (input(x.a) != NA && inner.k == App && input(inner.a) != NA &&
        input(inner.b) != NA) {
      emit(Compose, {input(x.a), input(inner.a), input(inner.b), strip(x.b)});
      return;
    }
    // A constructor, eliminator, projection alias or helper application:
    // substitute all direct arguments now, retain the remaining expression
    // IDs for delayed evaluation. Preserve both their order and multiplicity.
    U h = b;
    vector<U> args;
    while (ns[h].k == App) {
      args.push_back(ns[h].b);
      h = strip(ns[h].a);
    }
    put(transfers, root);
    put(transfers, U(4 + 2 * args.size()));
    for (U v : {arity, b, U(Call), h})
      put(transfers, v);
    for (auto it = args.rbegin(); it != args.rend(); ++it) {
      put(transfers, *it);
      put(transfers, input(*it));
    }
  }
}
void prep() {
  tags.resize(names.size(), 0);
  for (auto &d : ds) {
    if ((d.kind == "def" || d.kind == "thm") && d.v != NA) {
      lower(d.v);
      U b = strip(d.v), arity = 0;
      while (ns[b].k == Lam) {
        ++arity;
        b = strip(ns[b].b);
      }
      if (ns[b].k == Proj) {
        auto &q = ns[strip(ns[b].a)];
        if (q.k == Var && q.a < arity) {
          named[d.n] = {ns[b].b, ns[b].c, b, arity, arity - 1 - q.a};
          tags[d.n] |= 1;
        }
      }
    }
    for (U rhs : d.rules)
      lower(rhs);
    if (ctor.count(d.n))
      tags[d.n] |= 2;
    if (recursor.count(d.n))
      tags[d.n] |= 4;
    if (names[d.n] == "Classical.choice")
      tags[d.n] |= 8;
    if (names[d.n] == "Nonempty.intro" || names[d.n] == "Exists.intro")
      tags[d.n] |= 16;
  }
}
// Index incoming edges first. For a projection of #k, walk *all* lexical
// stacks backwards. The demanded stack slot decreases only through a
// lambda/pi/let body. Memoizing (node,remaining depth) on this reverse DAG
// preserves every binding site, even if an expression has many parents.
// The forward stack records a concrete traversal and the regression trace.
// Counts identify sites in a declaration part, never path multiplicities.
struct Incoming {
  U parent, next;
  bool pushes;
};
struct Query {
  U site, proj, body, obj, field, base;
};
static vector<U> stamp, first;
static U serial = 0;
// Per declaration part: unique constants, raw projection IDs, constructor
// application sites. Parts 2 and up are the recursor rules.
void walk(const Decl &d, U start, U part) {
  vector<U> refs, projs, sites;
  vector<Scope> scope{{0, 0, 0}};
  vector<Work> todo{{start, 0, NA}};
  vector<Incoming> incoming;
  vector<Query> queries;
  if (ns[start].need)
    throw runtime_error("open root");
  if (++serial == 0)
    throw runtime_error("part overflow");
  vector<U> args;
  unordered_set<U> edges;
  while (!todo.empty()) {
    auto [i, ctx, parent] = todo.back();
    todo.pop_back();
    auto &x = ns[i];
    (void)parent;
    if (stamp[i] == serial)
      continue;
    stamp[i] = serial;
    stats.visits++;
    auto link = [&](U j, bool pushes) {
      if (ns[j].need) {
        if (incoming.size() >= NA)
          throw runtime_error("edge overflow");
        incoming.push_back({i, first[j], pushes});
        first[j] = U(incoming.size());
      }
    };
    auto add = [&](U j) {
      link(j, false);
      todo.push_back({j, ctx, i});
    };
    if (x.k == Var) {
      stats.bvars++;
      if (x.a >= scope[ctx].height)
        stats.unbound++;
    } else if (x.k == Con) {
      if (edges.insert(x.a).second) {
        refs.push_back(x.a);
        if (tags[x.a] & 2)
          stats.ctorEdges++;
      }
      if (tags[x.a] & 4)
        stats.recUses++;
      if (tags[x.a] & 8)
        stats.choices++;
    } else if (x.k == Let || x.k == Pi || x.k == Lam) {
      add(x.a);
      if (x.k == Let)
        add(x.d);
      scope.push_back({i, ctx, scope[ctx].height + 1});
      stats.max_depth = max(stats.max_depth, scope.back().height);
      link(x.b, true);
      todo.push_back({x.b, U(scope.size() - 1), i});
    } else if (x.k == Meta)
      add(x.a);
    else if (x.k == App || x.k == Proj) {
      add(x.a);
      U obj = 0, field = 0, body = 0, base = 0, proj = 0;
      if (x.k == App) {
        add(x.b);
        U name = x.c;
        if (ns[x.a].k == Con && (tags[ns[x.a].a] & (2 | 8 | 16)))
          sites.push_back(i);
        if (!(tags[name] & 1))
          continue;
        auto &q = named.at(name);
        if (x.d != q.arity)
          continue;
        obj = q.object;
        field = q.field;
        body = q.defbody;
        proj = name;
        U app = i;
        for (U j = q.arity - 1; j > q.source; --j)
          app = strip(ns[app].a);
        base = strip(ns[app].b);
        stats.named++;
      } else {
        projs.push_back(i);
        obj = x.b;
        field = x.c;
        body = i;
        base = strip(x.a);
        stats.direct++;
      }
      if (ns[base].k != Var || ns[base].a >= scope[ctx].height)
        continue;
      queries.push_back({i, proj, body, obj, field, base});
    }
  }
  vector<pair<U, U>> back;
  unordered_set<L> visited;
  unordered_set<U> resolved;
  for (auto [i, proj, body, obj, field, base] : queries) {
    visited.clear();
    resolved.clear();
    back.push_back({i, ns[base].a});
    while (!back.empty()) {
      auto [site, index] = back.back();
      back.pop_back();
      if (!visited.insert((L(site) << 32) | index).second)
        continue;
      if (!first[site])
        throw runtime_error("unbound demand");
      for (U j = first[site]; j;) {
        auto edge = incoming[j - 1];
        U b = edge.parent;
        j = edge.next;
        if (edge.pushes && !index) {
          if (!resolved.insert(b).second)
            continue;
          ++stats.resolved;
          for (U item : {d.n, part, i, proj, body, obj, field, base, ns[base].a,
                         b, ns[b].c})
            put(provenance, item);
        } else
          back.push_back({b, index - U(edge.pushes)});
      }
    }
  }
  listOut(indexOut, refs);
  listOut(indexOut, projs);
  listOut(indexOut, sites);
  for (auto &e : incoming) {
    auto &x = ns[e.parent];
    first[x.a] = 0;
    if (x.k <= Let)
      first[x.b] = 0;
    if (x.k == Let)
      first[x.d] = 0;
  }
}
void analyze() {
  stamp.resize(ns.size());
  first.resize(ns.size());
  prep();
  for (auto &d : ds) {
    U j = strip(d.t);
    while (ns[j].k == Pi || ns[j].k == Let)
      j = strip(ns[j].b);
    vector<U> args;
    U n = head(j, args);
    U boxed = args.empty()              ? 0
              : names[n] == "Nonempty"  ? 1
              : names[n] == "Subtype"   ? 2
              : names[n] == "Inhabited" ? 3
              : names[n] == "Exists"    ? 4
                                        : 0;
    if (boxed) {
      U a = args.back();
      n = head(a, args);
    }
    if (n && inductive.count(n) && d.v != NA) {
      ++stats.producers;
      stats.boxed += bool(boxed);
    }
    walk(d, d.t, 0);
    if (d.v != NA)
      walk(d, d.v, 1);
    U part = 2;
    for (U i : d.rules)
      walk(d, i, part++);
  }
}
int main(int argc, char **argv) {
  try {

    if (argc != 3)
      return 2;
    auto openFile = [&](ofstream &f, const char *suffix) {
      f.exceptions(ios::badbit | ios::failbit);
      f.open(string(argv[2]) + "/" + suffix, ios::binary | ios::out);
    };
    openFile(metadata, "meta");
    openFile(attrs, "extra");
    openFile(columns, "columns");
    openFile(indexOut, "refs");
    openFile(provenance, "binders");
    openFile(transfers, "transfers");
    gzFile in = gzopen(argv[1], "rb");
    if (!in)
      throw runtime_error("file");
    gzbuffer(in, 1 << 20);
    Hash h;
    hashinit(&h);
    using clk = chrono::steady_clock;
    auto t0 = clk::now();
    const size_t cap = 1 << 21;
    vector<char> buf(cap + simdjson::SIMDJSON_PADDING);
    size_t keep = 0;
    simdjson::dom::parser parser;
    ns.reserve(6000000);
    L size = 0;
    while (true) {
      int got = gzread(in, buf.data() + keep, cap - keep);
      if (got < 0)
        throw runtime_error("gzip");
      size += got;
      hashupdate(&h, buf.data() + keep, got);
      char *p = buf.data();
      char *end = p + keep + got;
      while (p < end) {
        char *stop = (char *)memchr(p, '\n', end - p);
        if (!stop) {
          if (got)
            break;
          stop = end;
        }
        if (stop == p)
          throw runtime_error("blank line");
        ++record;
        raw = string_view(p, stop - p);
        row(parser.parse(p, stop - p, false).value());
        p = stop == end ? end : stop + 1;
      }
      keep = end - p;
      if (keep == cap)
        throw runtime_error("record too long");
      if (keep)
        memmove(buf.data(), p, keep);
      if (!got)
        break;
    }
    if (gzclose(in) != Z_OK || ds.empty())
      throw runtime_error("truncated");
    unsigned char bytes[32];
    hashfinal(bytes, &h);
    metadata.close();
    attrs.close();
    auto t1 = clk::now();
    analyze();
    // Transfer whole column blocks instead of a stream call per word.
    vector<unsigned char> exprTags(ns.size());
    for (size_t i = 0; i < ns.size(); i++)
      exprTags[i] = ns[i].tag;
    columns.write(reinterpret_cast<const char *>(exprTags.data()),
                  exprTags.size());
    vector<U> col(ns.size());
    for (auto field : {&Node::a, &Node::b, &Node::need, &Node::extra}) {
      for (size_t i = 0; i < ns.size(); i++)
        col[i] = ns[i].*field;
      columns.write(reinterpret_cast<const char *>(col.data()),
                    col.size() * sizeof(U));
    }
    listOut(columns, projIds);
    columns.close();
    indexOut.close();
    provenance.close();
    transfers.close();
    if (stats.unbound)
      throw runtime_error("unbound bvar");
    auto t2 = clk::now();
    cout << "{\"raw_sha256\":\"";
    for (auto b : bytes)
      printf("%02x", b);
    cout << "\",\"raw_bytes\":" << size << ",\"records\":" << record
         << ",\"expressions\":" << ns.size()
         << ",\"declarations\":" << ds.size()
         << ",\"parse_s\":" << chrono::duration<double>(t1 - t0).count()
         << ",\"walk_s\":" << chrono::duration<double>(t2 - t1).count()
         << ",\"scoped_visits\":" << stats.visits
         << ",\"scoped_bvars\":" << stats.bvars
         << ",\"unbound\":" << stats.unbound
         << ",\"max_depth\":" << stats.max_depth
         << ",\"direct_projections\":" << stats.direct
         << ",\"named_projections\":" << stats.named
         << ",\"bound_paths\":" << stats.resolved
         << ",\"reverse_ctor_edges\":" << stats.ctorEdges
         << ",\"result_producers\":" << stats.producers
         << ",\"boxed\":" << stats.boxed
         << ",\"recursor_refs\":" << stats.recUses
         << ",\"choice_refs\":" << stats.choices << "}\n";
  } catch (exception &e) {
    cerr << "record " << record << " " << e.what() << "\n";
    return 1;
  }
}
