// Integer pointwise certificate for two-label calibrated laws.
#include <algorithm>

#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int B = 40;
constexpr I S = I(1) << B, inf = I(1) << 60;
I narrow(W a) {
  assert(-W(inf) <= a && a <= W(inf));
  return I(a);
}
I fl(W a, I b) {
  assert(b > 0);
  return narrow(a / b - (a % b < 0));
}
I ce(W a, I b) { return -fl(-a, b); }
I mul(I a, I b) { return narrow(W(a) * b >> B); }
I mup(I a, I b) { return -mul(a, -b); }
struct It {
  I l, h;
  It(int a = 0) : l(a * S), h(a * S) {}
  It(I u, I v) : l(u), h(v) { assert(-inf <= u && u <= v && v <= inf); }
  friend It operator+(It a, It b) { return {a.l + b.l, a.h + b.h}; }
  friend It operator-(It a, It b) { return {a.l - b.h, a.h - b.l}; }
  friend It operator-(It a) { return {-a.h, -a.l}; }
  friend It operator*(It a, It b) {
    W p = W(a.l) * b.l, q = W(a.l) * b.h, r = W(a.h) * b.l, s = W(a.h) * b.h;
    return {narrow(min(min(p, q), min(r, s)) >> B),
            narrow(-((-max(max(p, q), max(r, s))) >> B))};
  }
  friend It operator/(It a, It b) {
    assert(b.l > 0);
    return {fl(W(a.l) * S, a.l < 0 ? b.l : b.h),
            ce(W(a.h) * S, a.h < 0 ? b.h : b.l)};
  }
};
It fix(I v) { return {v, v}; }
It ratio(I a, I b) { return {fl(W(a) * S, b), ce(W(a) * S, b)}; }
It sq(It x) {
  if (x.l < 0 && x.h > 0)
    return {0, mup(max(-x.l, x.h), max(-x.l, x.h))};
  return x * x;
}
It mix(It x, It y, It t) { return x + (y - x) * t; }
It hull(It a, It b) { return {min(a.l, b.l), max(a.h, b.h)}; }
// log on positive grid via odd power series. Input exponent in [-40,20].
It unitlog(I m, I k) {
  // log(m/k), k <= m <= 2k. z <= 1/3.
  assert(k <= m && m <= 2 * k);
  It z = ratio(m - k, m + k), z2 = z * z, v = z, y = 0;
  for (int i = 1; i <= 23; i += 2) {
    y = y + v / i;
    v = v * z2;
  }
  return 2 * y + It(0, 1); // tail <= 2*(1/3)^25*9/(25*8) < 2^-40
}
It lg(I m) {
  assert(m > 0);
  static const It l2 = unitlog(2, 1);
  int n = 63 - __builtin_clzll(m);
  return (n - B) * l2 + unitlog(m, I(1) << n);
}
It lg(It u) { return {lg(u.l).l, lg(u.h).h}; }
constexpr int MAXN = 256;
struct Point {
  It s, a, h, k, l;
};
Point mix(Point a, Point b, It u) {
  return {mix(a.s, b.s, u), mix(a.a, b.a, u), mix(a.h, b.h, u),
          mix(a.k, b.k, u), mix(a.l, b.l, u)};
}
Point hull(Point a, Point b) {
  return {hull(a.s, b.s), hull(a.a, b.a), hull(a.h, b.h), hull(a.k, b.k),
          hull(a.l, b.l)};
}
struct Trial {
  It weight, p, lf[MAXN], rf[MAXN], lt[MAXN], rt[MAXN], f[MAXN], t[MAXN], lp,
      rp;
};
struct Score {
  It H, L;
};
Score mix(Score a, Score b, It t) {
  return {mix(a.H, b.H, t), mix(a.L, b.L, t)};
}
Score hull(Score a, Score b) { return {hull(a.H, b.H), hull(a.L, b.L)}; }
It C = ratio(201, 100), d = C - 1;
bool symmetric = false, skew = false;
It delta;
int n;
It theta, mlo, mhi, ml, mu, lam, v;
It x[MAXN];
Point p[MAXN], p2[MAXN];
Score M[MAXN][MAXN];
I calls = 0, leaves = 0, maxdepth = 0;
It readit(istream &fi) {
  I a;
  fi >> a;
  assert(fi);
  return fix(a);
}
void readcert(istream &fi) {
  int nt;
  fi >> n >> nt;
  assert(fi && 2 <= n && n <= MAXN && n % 2 == 0 && 0 <= nt && nt <= 400);
  theta = readit(fi);
  mlo = readit(fi);
  mhi = readit(fi);
  ml = readit(fi);
  mu = readit(fi);
  lam = readit(fi);
  v = readit(fi);
  assert(mlo.l <= mhi.l && ml.l >= 0 && mu.l >= 0 && lam.l >= 0);
  for (int i = 0; i < n; i++) {
    x[i] = readit(fi);
    if (i > 0)
      assert(x[i - 1].h < x[i].l);
    p[i] = {readit(fi), readit(fi), readit(fi), readit(fi), readit(fi)};
  }
  assert(x[0].l == -S && x[n - 1].l == S);
  for (int i = 0; i < n; i++) {
    int j = n - 1 - i;
    assert(x[i].l == -x[j].l);
    p2[i] = {p[j].s, -p[j].a, p[j].h, -p[j].k, -p[j].l};
    if (!skew)
      assert(p[i].s.l == p[j].s.l && p[i].h.l == p[j].h.l &&
             p[i].a.l == -p[j].a.l && p[i].k.l == -p[j].k.l &&
             p[i].l.l == -p[j].l.l);
  }
  vector<Trial> trials(nt);
  I mass = 0;
  for (auto &t : trials) {
    t.weight = readit(fi);
    t.p = readit(fi);
    assert(t.weight.l >= 0 && t.p.l > 0 && t.p.h < S);
    mass += t.weight.l;
    assert(mass <= S);
    t.lp = lg(t.p);
    t.rp = lg(1 - t.p);
    for (int i = 0; i < n; i++) {
      t.f[i] = readit(fi);
      t.t[i] = readit(fi);
      t.lf[i] = lg(t.f[i]);
      t.rf[i] = lg(1 - t.f[i]);
      t.lt[i] = lg(t.t[i]);
      t.rt[i] = lg(1 - t.t[i]);
    }
  }
  for (int i = 0; i < n; i++)
    for (int j = skew ? 0 : i; i + j < n; j++) {
      It H, L;
      vector<pair<int, int>> orb = {{i, j}, {n - 1 - j, n - 1 - i}};
      if (!skew) {
        orb.push_back({j, i});
        orb.push_back({n - 1 - i, n - 1 - j});
      }
      for (const auto &t : trials) {
        It U, V;
        for (auto [k, l] : orb) {
          It a = 2 * (t.lf[k] + t.lt[l]) - t.lp,
             b = 2 * (t.rf[k] + t.rt[l]) - t.rp;
          U = U + It(max(a.l, b.l), max(a.h, b.h));
          V = V + (t.f[k] - t.p) * (t.t[l] - t.p) / (t.p * (1 - t.p));
        }
        H = H + t.weight * U / int(orb.size());
        L = L + t.weight * V / int(orb.size());
      }
      for (auto [k, l] : orb)
        M[k][l] = {H, L};
    }
  delta = skew ? readit(fi) : It(0);
  if (symmetric) {
    // Bilinear extension of an odd-by-odd table. Has zero product integral.
    for (int i = 0; i < n / 2; i++)
      for (int j = i; j < n / 2; j++) {
        It u = readit(fi);
        for (auto [k, l] : {pair{i, j}, pair{j, i}}) {
          M[k][l].L = M[k][l].L + u;
          M[n - 1 - k][n - 1 - l].L = M[n - 1 - k][n - 1 - l].L + u;
          M[k][n - 1 - l].L = M[k][n - 1 - l].L - u;
          M[n - 1 - k][l].L = M[n - 1 - k][l].L - u;
          if (i == j)
            break;
        }
      }
  }
  fi >> ws;
  assert(fi.eof());
}
struct Data {
  It x, w, u, o, a, b, m;
  Point p;
  Data(It x, Point p) : x(x), p(p) {
    w = 1 + 3 * sq(x);
    u = sq(1 + x) * (1 + x) / (2 * w);
    o = 1 / w;
    a = x / w;
    b = x * sq(x) / w;
    m = sq(sq(x)) / w;
  }
};
struct Eval {
  It R, r, T, z;
  Eval(const Data &X, const Data &Y, Score s) {
    It x = X.x, y = Y.x;
    const auto &q = X.p, &p = Y.p;
    It g = sq(1 + x) * sq(1 + y), h = sq(1 - x) * sq(1 - y);
    R = (g + h) / 2;
    r = R.l > 0 ? g / (2 * R) : It(0, S);
    r.h = min(r.h, S);
    T = -s.H + q.s + p.s + q.a * (r - X.u) + p.a * (r - Y.u);
    It m = (X.m + Y.m) / 2, mid = (mlo + mhi) / 2;
    It J = ml * (m - mlo) + mu * (mhi - m) +
           lam * (sq((mhi - mlo) / 2) - (X.m - mid) * (Y.m - mid));
    It B = s.L - q.s - p.s + q.h * (Y.o - theta) + p.h * (X.o - theta) +
           q.k * (Y.a + delta) + p.k * (X.a - delta) + q.l * (Y.b - 3 * delta) +
           p.l * (X.b + 3 * delta) + J;
    z = d + v - B;
  }
  I excess(const Data &X, const Data &Y) const {
    if (z.l <= 2)
      return inf;
    if (R.h == 0)
      return -inf;
    return (C * (3 * fix(lg(R.h).h) - 2 * fix(lg(X.w.l).l) -
                 2 * fix(lg(Y.w.l).l)) +
            T - d * fix(lg((z / d).l).l))
        .h;
  }
  It second(const Data &X, const Data &Y) const {
    It x = X.x, w = X.w, wx = 6 * x;
    It ox = -X.o * wx / w, oxx = (-6 * X.o - 2 * wx * ox) / w;
    It ax = (1 - X.a * wx) / w, axx = (-6 * X.a - 2 * wx * ax) / w;
    It bx = (3 * sq(x) - X.b * wx) / w,
       bxx = (6 * x - 6 * X.b - 2 * wx * bx) / w;
    It mx = (4 * x * sq(x) - X.m * wx) / w,
       mxx = (12 * sq(x) - 6 * X.m - 2 * wx * mx) / w;
    It B2 = Y.p.h * oxx + Y.p.k * axx + Y.p.l * bxx +
            mxx * ((ml - mu) / 2 - lam * (Y.m - (mlo + mhi) / 2));
    return B2;
  }
  I error(const Data &X, const Data &Y, It dadx, It delta) const {
    // -lower bound on second partial derivative times delta^2 / 8.
    It x = X.x, y = Y.x, w = X.w, wx = 6 * x;
    It Gx = (1 + x) * sq(1 + y), Hx = (1 - x) * sq(1 - y), Rx = Gx - Hx;
    It Gxx = sq(1 + y), Hxx = sq(1 - y), Rxx = Gxx + Hxx;
    It rx = (Gx - r * Rx) / R, rxx = (Gxx - r * Rxx - 2 * rx * Rx) / R;
    It ux = (3 * sq(1 + x) / 2 - X.u * wx) / w,
       uxx = (3 * (1 + x) - 6 * X.u - 2 * ux * wx) / w;
    It G2 = 3 * (Rxx / R - sq(Rx / R)) - 2 * (6 / w - sq(wx / w));
    It D2 = C * G2 + X.p.a * (rxx - uxx) + Y.p.a * rxx + 2 * dadx * (rx - ux);
    It B2 = second(X, Y);
    It F2 = D2 + d * (B2 / z);
    return mup(max<I>(0, -F2.l), sq(delta).h / 8 + 1);
  }
};
struct Cell {
  Data X, Y;
  Score s;
  I val, zl;
  Cell(Data X, Data Y, Score s) : X(X), Y(Y), s(s) {
    auto E = Eval(X, Y, s);
    val = E.excess(X, Y);
    zl = E.z.l;
  }
};
bool certify(Cell a, Cell b, Cell c, Cell e, It dx, It dy, int dep) {
  calls++;
  maxdepth = max<I>(maxdepth, dep);
  I worst = max(max(a.val, b.val), max(c.val, e.val));
  if (worst >= 0 || dep > 20) {
    cerr << "unproved corner " << double(worst) / S << " at "
         << double(a.X.x.l) / S << ' ' << double(a.Y.x.l) / S << " dep " << dep
         << "\n";
    return false;
  }
  Data X(hull(a.X.x, e.X.x), hull(a.X.p, e.X.p)),
      Y(hull(a.Y.x, e.Y.x), hull(a.Y.p, e.Y.p));
  It sx = e.X.x - a.X.x, sy = e.Y.x - a.Y.x;
  Eval E(X, Y, hull(hull(a.s, b.s), hull(c.s, e.s)));
  if (E.z.l < S / 32 || E.R.l < S / 1024) {
    I zl = min(min(a.zl, b.zl), min(c.zl, e.zl));
    zl -= mup(max<I>(0, -E.second(X, Y).l), sq(sx).h / 8 + 1);
    zl -= mup(max<I>(0, -E.second(Y, X).l), sq(sy).h / 8 + 1);
    E.z.l = max(E.z.l, zl);
    assert(E.z.l <= E.z.h);
  }
  if (E.z.l > 0 && E.excess(X, Y) < 0) {
    leaves++;
    return true;
  }
  if (E.z.l > S / 32768 && E.R.l > S / 1024 &&
      (E.z.l > S / 512 || (E.second(X, Y).l > -W(E.z.l) * 500000 &&
                           E.second(X, Y).h < W(E.z.l) * 500000 &&
                           E.second(Y, X).l > -W(E.z.l) * 500000 &&
                           E.second(Y, X).h < W(E.z.l) * 500000))) {
    I wx = E.error(X, Y, dx, sx), wy = E.error(Y, X, dy, sy);
    if (worst + wx + wy < 0) {
      leaves++;
      return true;
    }
  }
  It half = ratio(1, 2);
  Data U((a.X.x + e.X.x) / 2, mix(a.X.p, e.X.p, half)),
      V((a.Y.x + e.Y.x) / 2, mix(a.Y.p, e.Y.p, half));
  Cell m(U, a.Y, mix(a.s, b.s, half)), o(U, e.Y, mix(c.s, e.s, half)),
      q(a.X, V, mix(a.s, c.s, half)), r(e.X, V, mix(b.s, e.s, half));
  Cell h(U, V, mix(m.s, o.s, half));
  return certify(a, m, q, h, dx, dy, dep + 1) &&
         certify(m, b, h, r, dx, dy, dep + 1) &&
         certify(q, h, c, o, dx, dy, dep + 1) &&
         certify(h, r, o, e, dx, dy, dep + 1);
}
bool verify() {
  vector<Data> X, Y;
  for (int i = 0; i < n; i++) {
    X.emplace_back(x[i], p[i]);
    Y.emplace_back(x[i], p2[i]);
  }
  vector<vector<Cell>> C(n);
  for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++)
      C[i].emplace_back(X[i], Y[j], M[i][j]);
  for (int i = 0; i < n - 1; i++)
    for (int j = skew ? 0 : i; i + j < n - 1; j++) {
      It dx = (p[i + 1].a - p[i].a) / (x[i + 1] - x[i]),
         dy = (p2[j + 1].a - p2[j].a) / (x[j + 1] - x[j]);
      if (!certify(C[i][j], C[i + 1][j], C[i][j + 1], C[i + 1][j + 1], dx, dy,
                   0))
        return false;
    }
  return true;
}
int main(int argc, char **argv) {
  static_assert(sizeof(unsigned long long) == 8);
  symmetric = argc >= 2 && string(argv[1]) == "--symmetric";
  skew = argc >= 2 && string(argv[1]) == "--skew";
  if (symmetric) {
    C = 2;
    d = 1;
  }
  assert(argc > ((symmetric || skew) ? 2 : 1));
  for (int i = (symmetric || skew) ? 2 : 1; i < argc; i++) {
    ifstream fi(argv[i]);
    assert(fi);
    readcert(fi);
    calls = leaves = maxdepth = 0;
    if (!verify())
      return 1;
    cout << argv[i] << " PASS " << calls << ' ' << leaves << ' ' << maxdepth
         << endl;
  }
}
