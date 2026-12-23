// Independent verifier for the binary column upper bound.
// Input is the preorder traversal described in comparison.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using L = long double;
L sqr(L x) { return x * x; }
struct Tr {
  L p, f, g;
};
// Only proposes the scalar trial tilt. All proof decisions below use integers.
struct Soft : Tr {
  array<L, 4> A;
  explicit Soft(Tr x) : Tr(x) {
    A = {0, 0, 0, 0};
    for (auto [v, w] : {pair{1 - p, f}, pair{p, 1 - g}}) {
      L a = cbrtl(sqr(1 - w)), b = cbrtl(sqr(w));
      A[0] += v * a * a * a;
      A[1] += 3 * v * b * a * a;
      A[2] += 3 * v * b * b * a;
      A[3] += v * b * b * b;
    }
  }
  // t/(1+t) at the row optimum
  L root(L r) const {
    if (r == 0 || r == 1)
      return r;
    // Tilt by s. Use a reflecting change of variables to help accuracy.
    bool flip = r > .5L;
    L a = A[flip ? 3 : 0], b = A[flip ? 2 : 1], c = A[flip ? 1 : 2],
      d = A[flip ? 0 : 3];
    if (flip)
      r = 1 - r;
    L l = 0, h = 1;
    L z = clamp(r * 3 * a / b, 1e-22L, .9L);
    for (int k = 0; k < 90; k++) {
      L q = 1 - z;
      L f0 = -3 * r * a * q * q * q, f1 = (1 - 3 * r) * b * z * q * q,
        f2 = (2 - 3 * r) * c * z * z * q, f3 = 3 * (1 - r) * d * z * z * z;
      L F = f0 + f1 + f2 + f3;
      if (F > 0)
        h = z;
      else
        l = z;
      L D = f1 + 2 * f2 + 3 * f3 - 3 * z * F;
      L v = z - F * z * q / D;
      if (fabsl(z - v) < 5.e-19L * z || h - l < 2e-20L)
        break;
      if (!(v > l && v < h) || k > 32)
        v = (l + h) / 2;
      z = v;
    }
    return flip ? 1 - z : z;
  }
};

#include <cstdint>
#ifdef NDEBUG
#error This proof requires assertions
#endif
using I = int64_t;
using W = __int128_t;
constexpr int bits = 55;
constexpr I S = I(1) << bits;
constexpr I denC = 10000000000000000LL, numC = 18187821830137466LL;
I floorQ(W x, I den = S) {
  assert(den > 0);
  W y = x / den - (x % den < 0);
  assert(-W(254) * S <= y && y <= W(254) * S);
  return I(y);
}
I ceilQ(W x, I den = S) { return -floorQ(-x, den); }
I up(I a, I b) { return ceilQ(W(a) * b); }
I down(I a, I b) { return floorQ(W(a) * b); }
I cup(I a) { return ceilQ(W(a) * numC, denC); }
I cdown(I a) { return floorQ(W(a) * numC, denC); }
// A heuristic, whose output is checked as a trial tilt only.
I choose(L x) {
  assert(x >= -1.e-14L && x <= 1 + 1.e-14L);
  return clamp(llrintl(x * S), 1LL, (long long)(S - 1));
}
// Grid logarithms. See comparison.md for the error bound.
constexpr int bitsT = 12;
constexpr I T = I(1) << bitsT, U = I(1) << 61;
I table[T + 1];
void init() {
  for (I i = T; i <= 2 * T; i++) {
    I d = i + T, z = W(i - T) * U / d, w = W(z) * z / U, v = z, y = 0;
    for (int j = 1; j <= 45; j += 2) {
      y += v / j;
      v = W(v) * w / U;
    }
    table[i - T] = 2 * y;
  }
}
I lg(I m) {
  assert(m > 0 && m < 2 * S);
  int k = __builtin_clzll(m) - (63 - bits);
  I a = m << k, t = a >> (bits - bitsT);
  I y = I(W(a - (t << (bits - bitsT))) * (U / S) * T / t);
  I y2 = W(y) * y / U, y3 = W(y2) * y / U, y4 = W(y3) * y / U;
  return floorQ(
      W(table[t - T]) - W(k) * table[T] + y - y2 / 2 + y3 / 3 - y4 / 4, U / S);
}
constexpr I errlog = 240;
I lo(I m) { return lg(m) - errlog; }
I hi(I m) { return lg(m) + errlog; }
I nh(I m) { return m ? ceilQ(-W(m) * lo(m)) : 0; }
I hh(I m) { return m > 0 && m < S ? nh(m) + nh(S - m) : 0; }
I hl(I m) { return m > 0 && m < S ? hh(m) - 4 * errlog - 2 : 0; }
I kl(I x, I a) {
  // ceil KL(x || a)
  assert(0 <= x && x <= S && 0 < a && a < S);
  W v = 0;
  if (x)
    v += W(x) * (hi(x) - lo(a));
  if (x != S)
    v += W(S - x) * (hi(S - x) - lo(S - a));
  return ceilQ(v);
}
struct Inter {
  I l, h;
  I mid() const { return (l + h) / 2; }
  I length() const { return h - l; }
  I kd() const { return max(kl(l, mid()), kl(h, mid())); }
};
I rootfloor(I m, int n) {
  // cube root n=3 or square root n=2
  assert(0 <= m && m <= S);
  L guess = n == 3 ? cbrtl(L(m) / S) : sqrtl(L(m) / S);
  assert(0 <= guess && guess < 2);
  I x = I(S * guess);
  assert(0 <= x && x <= S + 20);
  auto low = [&](I k) {
    return n == 3 ? W(up(k, k)) * k <= W(m) * S : W(k) * k <= W(m) * S;
  };
  while (!low(x))
    --x;
  assert(0 <= x && x <= S && low(x));
  return x;
}
I roottop(I m, int n) {
  assert(0 <= m && m <= S);
  if (!m)
    return 0;
  L guess = n == 3 ? cbrtl(L(m) / S) : sqrtl(L(m) / S);
  assert(0 <= guess && guess < 2);
  I x = I(S * guess);
  assert(0 < x && x <= S + 20);
  auto high = [&](I k) {
    return n == 3 ? W(down(k, k)) * k >= W(m) * S : W(k) * k >= W(m) * S;
  };
  if (!high(x))
    x += 2 + S / x;
  while (!high(x))
    ++x;
  assert(x > 0 && x <= S + 100000000LL && high(x));
  return min(S, x);
}
I pow23(I m) {
  if (!m)
    return 0;
  I z = roottop(m, 3);
  I r = up(z, z);
  assert(0 < r && r <= S);
  return r;
}
using Box = array<Inter, 3>;
void checkBox(Box B) {
  for (auto [l, h] : B)
    assert(0 <= l && l < h && h <= S);
  assert(B[0].h <= S / 2);
}
I penalty(Box B) {
  auto [p, f, g] = B;
  I v = f.kd(), u = g.kd();
  auto at = [&](I q) {
    return kl(q, p.mid()) + 2 * ceilQ(W(S - q) * v + W(q) * u);
  };
  return cup(max(at(p.l), at(p.h)));
}
// Return the index of a sufficient exclusion, or zero.
int exclude(Box B) {
  checkBox(B);
  auto [p, f, g] = B;
  if (f.l + g.l >= S)
    return 1;
  // Certified sharp region
  bool inside = true;
  int i = 0;
  for (I j : {467394845, 103723998, 96218031}) {
    if (W(B[i].l) * 1000000000 < W(S) * (j - 9999) ||
        W(B[i].h) * 1000000000 > W(S) * (j + 9999))
      inside = false;
    i++;
  }
  if (inside)
    return 2;
  auto lb = [](I a) { return rootfloor(a, 3); };
  auto ub = [](I a) { return roottop(a, 3); };
  I x = lb(f.l), X = lb(S - f.h), y = lb(g.l), Y = lb(S - g.h);
  I u = ub(f.h), U0 = ub(S - f.l), v = ub(g.h), V0 = ub(S - g.l);
  I sl = down(X, Y) + down(x, y), su = up(U0, V0) + up(u, v);
  // p*s>=1 and p*p<=s
  if (W(up(U0, v)) * su < W(down(x, x)) * down(Y, Y) ||
      W(up(u, V0)) * su < W(down(X, X)) * down(y, y))
    return 3;
  I h0 = max(down(down(X, X), y) + down(down(x, x), Y),
             down(down(y, y), X) + down(down(Y, Y), x));
  if (W(down(down(h0, h0), h0)) * (numC + denC) > W(2 * S) * denC)
    return 4;
  I affinity = roottop(up(S - f.l, g.h), 2) + roottop(up(f.h, S - g.l), 2);
  if (affinity * 25 <= S)
    return 5;
  // r = ab/(a+b)^2
  I numer = down(down(X, y), down(x, Y));
  I var = max(down(f.l, S - f.h), down(g.l, S - g.h));
  if (sl > 0 && su > 0 &&
      W(cdown(2 * down(var, numer)) - 2 * down(var, numer)) * S >
          W(hh(p.h)) * up(su, su))
    return 6;
  return 0;
}
// A hard dictionary, a tangent to h, and a mixture weight.
struct Trial {
  I p, f, g, m, w;
};
struct Choices {
  I a, b, d, e, w;
  explicit Choices(Trial t) {
    auto [p, f, g, m, u] = t;
    w = u;
    for (I i : {p, f, g, m})
      assert(i >= 1 && i < S);
    auto L0 = [](I x, I y, I z) {
      I r = -lo(z);
      return -lo(x) - 2 * lo(y) + cup(r) - r;
    };
    a = L0(S - p, S - f, S - m);
    b = L0(S - p, f, m);
    d = L0(p, g, S - m);
    e = L0(p, S - g, m);
    for (I i : {a, b, d, e})
      assert(i > 0 && i < 150 * S);
  }
};
struct Point {
  I r, h0, h1, cj;
};
struct Verify {
  vector<Choices> D;
  I p, A, B, F, G;
  I slack;
  Soft soft;
  int64_t calls = 0;
  explicit Verify(Box box, const vector<Trial> &data, I slack0)
      : p(box[0].mid()), A(pow23(S - box[1].mid())), B(pow23(box[1].mid())),
        F(pow23(box[2].mid())), G(pow23(S - box[2].mid())), slack(slack0),
        soft({L(p) / S, L(box[1].mid()) / S, L(box[2].mid()) / S}) {
    W total = 0;
    for (auto v : data) {
      assert(0 < v.w && v.w <= S);
      D.emplace_back(v);
      total += v.w;
    }
    assert(total == S);
  }
  // Lower bound on c J at a specific row law.
  Point point(I r) {
    I h = hh(r), l = hl(r);
    I s = (r == 0 || r == S) ? r : choose(soft.root(L(r) / S));
    assert(0 <= s && s <= S && (s != 0 || r == 0) && (s != S || r == S));
    auto cube = [&](I a, I b) {
      I q = ceilQ(W(a) * (S - s) + W(b) * s);
      return up(up(q, q), q);
    };
    I V = ceilQ(W(S - p) * cube(A, B) + W(p) * cube(F, G));
    I z = floorQ((r ? W(r) * lo(s) : 0) + (r < S ? W(S - r) * lo(S - s) : 0));
    assert(-40 * S < z && z < S);
    I j = 2 * l + 3 * z - hi(V);
    assert(-S <= j && j < 90 * S);
    return {r, l, h, cdown(j)};
  }
  I at(Point r, I ax, I bx, I t) {
    I h = t >= 0 ? r.h1 : r.h0;
    return ceilQ(W(ax) * (S - r.r) + W(bx) * r.r + W(t) * h) - r.cj + slack;
  }
  // Select a fixed feasible assignment per dictionary across the interval.
  bool interval(const Point &l, const Point &h, int depth = 0) {
    calls++;
    I r = (l.r + h.r) / 2, u = S - r;
    W a = 0, b = 0;
    I t = -S;
    I ent = hh(r);
    for (const auto &q : D) {
      I a0 = q.a, b0 = q.b, a1 = q.d, b1 = q.e;
      W low = W(u) * a0 + W(r) * b0, high = W(u) * a1 + W(r) * b1;
      W split = W(u) * min(a0, a1) + W(r) * min(b0, b1) + W(2 * S) * ent;
      if (split < min(low, high)) {
        a += W(q.w) * min(a0, a1);
        b += W(q.w) * min(b0, b1);
        t += 2 * q.w;
      } else if (low < high) {
        a += W(q.w) * a0;
        b += W(q.w) * b0;
      } else {
        a += W(q.w) * a1;
        b += W(q.w) * b1;
      }
    }
    I x = ceilQ(a), y = ceilQ(b);
    I dist = h.r - l.r, margin = min(l.r, S - h.r);
    // Entropy above the chord, including the curvature multiplier.
    I err = 3 * dist;
    if (margin > dist / 3)
      err = min(err, ceilQ(W(dist) * dist, margin));
    if (max(at(l, x, y, t), at(h, x, y, t)) + err < 0)
      return true;
    if (r <= l.r || r >= h.r || depth >= 55)
      return false;
    Point mid = point(r);
    return interval(l, mid, depth + 1) && interval(mid, h, depth + 1);
  }
  bool run() {
    assert(slack >= 0 && slack < 8 * S);
    return interval(point(0), point(S));
  }
};

long long nodes = 0, types[8] = {}, rows = 0, dictionaries = 0;
int deepest = 0;
void proof(Box b, int depth) {
  checkBox(b);
  assert(depth <= 100);
  deepest = max(deepest, depth);
  ++nodes;
  char tag;
  cin >> tag;
  assert(cin);
  if (tag == 'X') {
    int k = exclude(b);
    assert(1 <= k && k <= 6);
    ++types[k];
    return;
  }
  if (tag == 'C') {
    int n;
    cin >> n;
    assert(cin && n > 0 && n <= 10000);
    vector<Trial> data(n);
    for (auto &[p, f, g, u, w] : data) {
      cin >> p >> f >> g >> u >> w;
      assert(cin);
    }
    Verify test(b, data, penalty(b));
    assert(test.run());
    ++types[7];
    rows += test.calls;
    dictionaries += n;
    return;
  }
  int i = tag - '0';
  assert(0 <= i && i < 3 && b[i].length() > 1);
  Box a = b;
  a[i].h = b[i].l = b[i].mid();
  ++types[0];
  proof(a, depth + 1);
  proof(b, depth + 1);
}
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  init();
  auto a = [](int i, I den) { return Inter{S * i / den, S * (i + 1) / den}; };
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++)
      for (int k = 0; k < 4; k++) {
        proof(Box{a(i, 8), a(j, 4), a(k, 4)}, 0);
      }
  char extra;
  assert(!(cin >> extra) && cin.eof() && !cin.bad());
  cout << "boxes " << nodes << " max depth " << deepest << " counts";
  for (auto n : types)
    cout << " " << n;
  cout << "\ndictionaries " << dictionaries << " row intervals " << rows
       << "\nPASS\n";
}
