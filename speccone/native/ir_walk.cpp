// Single-thread scanner for lean4export 3.1.0. This is a term traversal, never
// a checker.
#include <simdjson.h>
#include <zlib.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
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

// Self-contained FIPS 180-4 SHA-256 (avoids OpenSSL/CommonCrypto ABI drift).
struct Hash {
  uint32_t s[8];
  uint64_t total = 0;
  unsigned char block[64];
  size_t fill = 0;
};
static inline uint32_t rotr32(uint32_t x, unsigned n) {
  return (x >> n) | (x << (32 - n));
}
static void sha256_block(Hash *h, const unsigned char b[64]) {
  static const uint32_t K[64] = {
      0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu,
      0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u, 0xd807aa98u, 0x12835b01u,
      0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u,
      0xc19bf174u, 0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
      0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau, 0x983e5152u,
      0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u,
      0x06ca6351u, 0x14292967u, 0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu,
      0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
      0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u,
      0xd6990624u, 0xf40e3585u, 0x106aa070u, 0x19a4c116u, 0x1e376c08u,
      0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu,
      0x682e6ff3u, 0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
      0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u};
  uint32_t w[64];
  for (int i = 0; i < 16; ++i)
    w[i] = (uint32_t(b[4 * i]) << 24) | (uint32_t(b[4 * i + 1]) << 16) |
           (uint32_t(b[4 * i + 2]) << 8) | uint32_t(b[4 * i + 3]);
  for (int i = 16; i < 64; ++i) {
    uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
    uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
    w[i] = w[i - 16] + s0 + w[i - 7] + s1;
  }
  uint32_t a = h->s[0], bb = h->s[1], c = h->s[2], d = h->s[3];
  uint32_t e = h->s[4], f = h->s[5], g = h->s[6], hh = h->s[7];
  for (int i = 0; i < 64; ++i) {
    uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = hh + S1 + ch + K[i] + w[i];
    uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & bb) ^ (a & c) ^ (bb & c);
    uint32_t t2 = S0 + maj;
    hh = g; g = f; f = e; e = d + t1;
    d = c; c = bb; bb = a; a = t1 + t2;
  }
  h->s[0] += a; h->s[1] += bb; h->s[2] += c; h->s[3] += d;
  h->s[4] += e; h->s[5] += f; h->s[6] += g; h->s[7] += hh;
}
static void hashinit(Hash *h) {
  static const uint32_t H0[8] = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u,
                                 0xa54ff53au, 0x510e527fu, 0x9b05688cu,
                                 0x1f83d9abu, 0x5be0cd19u};
  memcpy(h->s, H0, sizeof H0);
  h->total = 0;
  h->fill = 0;
}
static void hashupdate(Hash *h, const void *data, size_t len) {
  const auto *p = static_cast<const unsigned char *>(data);
  h->total += len;
  while (len > 0) {
    size_t take = min(len, size_t(64) - h->fill);
    memcpy(h->block + h->fill, p, take);
    h->fill += take;
    p += take;
    len -= take;
    if (h->fill == 64) {
      sha256_block(h, h->block);
      h->fill = 0;
    }
  }
}
static void hashfinal(unsigned char out[32], Hash *h) {
  uint64_t bits = h->total * 8;
  h->block[h->fill++] = 0x80;
  if (h->fill > 56) {
    memset(h->block + h->fill, 0, 64 - h->fill);
    sha256_block(h, h->block);
    h->fill = 0;
  }
  memset(h->block + h->fill, 0, 56 - h->fill);
  for (int i = 0; i < 8; ++i)
    h->block[56 + i] = static_cast<unsigned char>(bits >> (56 - 8 * i));
  sha256_block(h, h->block);
  for (int i = 0; i < 8; ++i) {
    out[4 * i] = static_cast<unsigned char>(h->s[i] >> 24);
    out[4 * i + 1] = static_cast<unsigned char>(h->s[i] >> 16);
    out[4 * i + 2] = static_cast<unsigned char>(h->s[i] >> 8);
    out[4 * i + 3] = static_cast<unsigned char>(h->s[i]);
  }
}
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
    Work cur = todo.back();
    todo.pop_back();
    U i = cur.id;
    U ctx = cur.ctx;
    auto &x = ns[i];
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
    ns.reserve(65536);
    L size = 0;
    while (true) {
      int got = gzread(in, buf.data() + keep, cap - keep);
      if (got < 0)
        throw runtime_error("gzip");
      size += got;
      hashupdate(&h, buf.data() + keep, size_t(got));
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
        row(parser.parse(p, size_t(stop - p), true).value());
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
  } catch (...) {
    cerr << "record " << record << " unknown native error\n";
    return 1;
  }
}
