// Single-thread scanner for lean4export 3.1.0. This is a term traversal, never
// a checker.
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
using U = uint32_t;
using L = uint64_t;
const U NA = UINT32_MAX;

// Arena-backed strict RFC 8259 JSON DOM parser (zero external dependencies).
struct JVal {
  enum Kind : unsigned char { Null, Bool, Uint, Num, Str, Arr, Obj };
  Kind kind = Null;
  U off = 0, len = 0;
  L u = 0;
};
struct JField {
  U koff = 0, klen = 0, val = 0;
};
struct JParser {
  vector<JVal> vals;
  vector<U> elems;
  vector<JField> fields;
  string strbuf;
  const char *s = nullptr;
  size_t n = 0, i = 0;

  void reset(const char *p, size_t len) {
    vals.clear();
    elems.clear();
    fields.clear();
    strbuf.clear();
    s = p;
    n = len;
    i = 0;
  }
  void ws() {
    while (i < n && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r' || s[i] == '\n'))
      ++i;
  }
  unsigned hex4() {
    if (i + 4 > n)
      throw runtime_error("json escape");
    unsigned v = 0;
    for (int k = 0; k < 4; ++k) {
      char c = s[i++];
      v <<= 4;
      if (c >= '0' && c <= '9')
        v |= unsigned(c - '0');
      else if (c >= 'a' && c <= 'f')
        v |= unsigned(c - 'a' + 10);
      else if (c >= 'A' && c <= 'F')
        v |= unsigned(c - 'A' + 10);
      else
        throw runtime_error("json hex");
    }
    return v;
  }
  void appendUtf8(unsigned cp) {
    if (cp <= 0x7F)
      strbuf.push_back(char(cp));
    else if (cp <= 0x7FF) {
      strbuf.push_back(char(0xC0 | (cp >> 6)));
      strbuf.push_back(char(0x80 | (cp & 0x3F)));
    } else if (cp <= 0xFFFF) {
      strbuf.push_back(char(0xE0 | (cp >> 12)));
      strbuf.push_back(char(0x80 | ((cp >> 6) & 0x3F)));
      strbuf.push_back(char(0x80 | (cp & 0x3F)));
    } else {
      strbuf.push_back(char(0xF0 | (cp >> 18)));
      strbuf.push_back(char(0x80 | ((cp >> 12) & 0x3F)));
      strbuf.push_back(char(0x80 | ((cp >> 6) & 0x3F)));
      strbuf.push_back(char(0x80 | (cp & 0x3F)));
    }
  }
  pair<U, U> parseRawStr() {
    if (i >= n || s[i] != '"')
      throw runtime_error("json string");
    ++i;
    U start = U(strbuf.size());
    while (i < n) {
      unsigned char c = static_cast<unsigned char>(s[i++]);
      if (c == '"')
        return {start, U(strbuf.size()) - start};
      if (c < 0x20)
        throw runtime_error("json control");
      if (c != '\\') {
        strbuf.push_back(char(c));
        continue;
      }
      if (i >= n)
        throw runtime_error("json escape");
      char e = s[i++];
      switch (e) {
      case '"': strbuf.push_back('"'); break;
      case '\\': strbuf.push_back('\\'); break;
      case '/': strbuf.push_back('/'); break;
      case 'b': strbuf.push_back('\b'); break;
      case 'f': strbuf.push_back('\f'); break;
      case 'n': strbuf.push_back('\n'); break;
      case 'r': strbuf.push_back('\r'); break;
      case 't': strbuf.push_back('\t'); break;
      case 'u': {
        unsigned cp = hex4();
        if (cp >= 0xD800 && cp <= 0xDBFF) {
          if (i + 2 > n || s[i] != '\\' || s[i + 1] != 'u')
            throw runtime_error("json surrogate");
          i += 2;
          unsigned lo = hex4();
          if (lo < 0xDC00 || lo > 0xDFFF)
            throw runtime_error("json surrogate");
          cp = 0x10000u + ((cp - 0xD800u) << 10) + (lo - 0xDC00u);
        } else if (cp >= 0xDC00 && cp <= 0xDFFF) {
          throw runtime_error("json surrogate");
        }
        appendUtf8(cp);
        break;
      }
      default:
        throw runtime_error("json escape");
      }
    }
    throw runtime_error("json unterminated string");
  }
  U parseVal(int depth) {
    if (depth > 64)
      throw runtime_error("json depth");
    ws();
    if (i >= n)
      throw runtime_error("json eof");
    char c = s[i];
    if (c == '{') {
      ++i;
      ws();
      vector<JField> local;
      if (i < n && s[i] == '}') {
        ++i;
      } else {
        while (true) {
          ws();
          auto [koff, klen] = parseRawStr();
          ws();
          if (i >= n || s[i] != ':')
            throw runtime_error("json colon");
          ++i;
          U v = parseVal(depth + 1);
          local.push_back({koff, klen, v});
          ws();
          if (i >= n)
            throw runtime_error("json object");
          if (s[i] == '}') {
            ++i;
            break;
          }
          if (s[i] != ',')
            throw runtime_error("json comma");
          ++i;
        }
      }
      U off = U(fields.size());
      for (const auto &f : local)
        fields.push_back(f);
      U id = U(vals.size());
      vals.push_back({JVal::Obj, off, U(local.size()), 0});
      return id;
    }
    if (c == '[') {
      ++i;
      ws();
      vector<U> local;
      if (i < n && s[i] == ']') {
        ++i;
      } else {
        while (true) {
          local.push_back(parseVal(depth + 1));
          ws();
          if (i >= n)
            throw runtime_error("json array");
          if (s[i] == ']') {
            ++i;
            break;
          }
          if (s[i] != ',')
            throw runtime_error("json comma");
          ++i;
        }
      }
      U off = U(elems.size());
      for (U v : local)
        elems.push_back(v);
      U id = U(vals.size());
      vals.push_back({JVal::Arr, off, U(local.size()), 0});
      return id;
    }
    if (c == '"') {
      auto [off, len] = parseRawStr();
      U id = U(vals.size());
      vals.push_back({JVal::Str, off, len, 0});
      return id;
    }
    if (c == 't' && i + 4 <= n && memcmp(s + i, "true", 4) == 0) {
      i += 4;
      U id = U(vals.size());
      vals.push_back({JVal::Bool, 0, 0, 1});
      return id;
    }
    if (c == 'f' && i + 5 <= n && memcmp(s + i, "false", 5) == 0) {
      i += 5;
      U id = U(vals.size());
      vals.push_back({JVal::Bool, 0, 0, 0});
      return id;
    }
    if (c == 'n' && i + 4 <= n && memcmp(s + i, "null", 4) == 0) {
      i += 4;
      U id = U(vals.size());
      vals.push_back({JVal::Null, 0, 0, 0});
      return id;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
      bool neg = false, isFloat = false, overflow = false;
      if (c == '-') {
        neg = true;
        ++i;
        if (i >= n || s[i] < '0' || s[i] > '9')
          throw runtime_error("json number");
      }
      L u = 0;
      if (s[i] == '0') {
        ++i;
      } else {
        while (i < n && s[i] >= '0' && s[i] <= '9') {
          unsigned d = unsigned(s[i++] - '0');
          if (!neg && !overflow) {
            if (u > (UINT64_MAX - d) / 10)
              overflow = true;
            else
              u = u * 10 + d;
          }
        }
      }
      if (i < n && s[i] == '.') {
        isFloat = true;
        ++i;
        if (i >= n || s[i] < '0' || s[i] > '9')
          throw runtime_error("json number");
        while (i < n && s[i] >= '0' && s[i] <= '9')
          ++i;
      }
      if (i < n && (s[i] == 'e' || s[i] == 'E')) {
        isFloat = true;
        ++i;
        if (i < n && (s[i] == '+' || s[i] == '-'))
          ++i;
        if (i >= n || s[i] < '0' || s[i] > '9')
          throw runtime_error("json number");
        while (i < n && s[i] >= '0' && s[i] <= '9')
          ++i;
      }
      U id = U(vals.size());
      if (!neg && !isFloat && !overflow)
        vals.push_back({JVal::Uint, 0, 0, u});
      else
        vals.push_back({JVal::Num, 0, 0, 0});
      return id;
    }
    throw runtime_error("json token");
  }
  U parseLine(const char *p, size_t len) {
    reset(p, len);
    U root = parseVal(0);
    ws();
    if (i != n)
      throw runtime_error("json trailing");
    return root;
  }
  string_view view(U off, U len) const { return string_view(strbuf.data() + off, len); }
};
static JParser jp;
struct E {
  U id = NA;
  const JVal &v() const { return jp.vals[id]; }
  bool is_array() const { return v().kind == JVal::Arr; }
  bool is_object() const { return v().kind == JVal::Obj; }
  bool is_null() const { return v().kind == JVal::Null; }
  L get_uint64() const {
    if (v().kind != JVal::Uint)
      throw runtime_error("json uint");
    return v().u;
  }
  string_view get_string() const {
    if (v().kind != JVal::Str)
      throw runtime_error("json string");
    return jp.view(v().off, v().len);
  }
  size_t obj_size() const {
    if (v().kind != JVal::Obj)
      throw runtime_error("json object");
    return v().len;
  }
  bool find(string_view key, E &out) const {
    if (v().kind != JVal::Obj)
      throw runtime_error("json object");
    for (U k = v().off, stop = v().off + v().len; k < stop; ++k) {
      if (jp.view(jp.fields[k].koff, jp.fields[k].klen) == key) {
        out = E{jp.fields[k].val};
        return true;
      }
    }
    return false;
  }
  E req(string_view key) const {
    E out;
    if (!find(key, out))
      throw runtime_error("missing field");
    return out;
  }
  const U *arr_begin() const {
    if (v().kind != JVal::Arr)
      throw runtime_error("json array");
    return jp.elems.data() + v().off;
  }
  const U *arr_end() const { return arr_begin() + v().len; }
  const JField *obj_begin() const {
    if (v().kind != JVal::Obj)
      throw runtime_error("json object");
    return jp.fields.data() + v().off;
  }
  const JField *obj_end() const { return obj_begin() + v().len; }
};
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
    for (const U *p = e.arr_begin(); p != e.arr_end(); ++p)
      rejectDuplicates(E{*p});
    return;
  }
  if (!e.is_object())
    return;
  array<string_view, 32> keys;
  size_t count = 0;
  for (const JField *f = e.obj_begin(); f != e.obj_end(); ++f) {
    string_view k = jp.view(f->koff, f->klen);
    if (count >= keys.size())
      throw runtime_error("oversized expression object");
    for (size_t j = 0; j < count; ++j)
      if (keys[j] == k)
        throw runtime_error("duplicate JSON key");
    keys[count++] = k;
    E val{f->val};
    if (val.is_object() || val.is_array())
      rejectDuplicates(val);
  }
}
static L record = 0;
U num(E e) {
  uint64_t v = e.get_uint64();
  if (v >= NA)
    throw runtime_error("index");
  return U(v);
}
U at(E e, const char *s) { return num(e.req(s)); }
void adddecl(E x, string k) {
  U n = at(x, "name");
  Decl d{n, at(x, "type"), NA, k, {}};
  if (k == "thm" || k == "def" || k == "opaque") {
    E v;
    if (x.find("value", v) && !v.is_null())
      d.v = num(v);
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
    E rules = x.req("rules");
    for (const U *p = rules.arr_begin(); p != rules.arr_end(); ++p)
      d.rules.push_back(at(E{*p}, "rhs"));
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
  if (r.obj_size() > 2)
    throw runtime_error("ambiguous fields");
  for (const JField *f = r.obj_begin(); f != r.obj_end(); ++f) {
    string_view fk = jp.view(f->koff, f->klen);
    E fv{f->val};
    if (fk == "ie")
      ie = num(fv);
    else if (fk == "in")
      in = num(fv);
    else if (fk == "il")
      il = num(fv);
    else {
      if (!k.empty())
        throw runtime_error("ambiguous record");
      k = fk;
      e = fv;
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
      E us = e.req("us");
      for (const U *p = us.arr_begin(); p != us.arr_end(); ++p) {
        if (num(E{*p}) >= levels)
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
        auto info = e.req("binderInfo").get_string();
        if (info != "default" && info != "implicit" &&
            info != "strictImplicit" && info != "instImplicit")
          throw runtime_error("binderInfo");
      }
      extra = true;
    } else if (k == "mdata") {
      x.tag = 10;
      x.k = Meta;
      x.a = at(e, "expr");
      (void)e.req("data");
      extra = true;
    } else if (k == "sort") {
      x.tag = 1;
      x.a = num(e);
      if (x.a >= levels)
        throw runtime_error("sort level");
    } else if (k == "natVal" || k == "strVal") {
      x.tag = k == "natVal" ? 8 : 9;
      auto val = e.get_string();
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
      string_view leaf = e.req("str").get_string();
      if (leaf.find('.') != string_view::npos)
        n += "«" + string(leaf) + "»";
      else
        n += leaf;
    } else if (k == "num")
      n += to_string(e.req("i").get_uint64());
    else
      throw runtime_error("name kind");
    names.push_back(std::move(n));
  } else if (k == "inductive") {
    E ts = e.req("types"), cs = e.req("ctors"), rs = e.req("recs");
    for (const U *p = ts.arr_begin(); p != ts.arr_end(); ++p)
      adddecl(E{*p}, "inductive");
    for (const U *p = cs.arr_begin(); p != cs.arr_end(); ++p)
      adddecl(E{*p}, "ctor");
    for (const U *p = rs.arr_begin(); p != rs.arr_end(); ++p)
      adddecl(E{*p}, "rec");
  } else if (k == "meta") {
    if (e.req("format").req("version").get_string() != "3.1.0")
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
    vector<char> buf(cap);
    size_t keep = 0;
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
        row(E{jp.parseLine(p, size_t(stop - p))});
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
    static const char HEX[] = "0123456789abcdef";
    string hex;
    hex.reserve(64);
    for (auto b : bytes) {
      hex.push_back(HEX[b >> 4]);
      hex.push_back(HEX[b & 15]);
    }
    cout << "{\"raw_sha256\":\"" << hex
         << "\",\"raw_bytes\":" << size << ",\"records\":" << record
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
