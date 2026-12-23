// Untrusted proposal search for make.py. D starts a diagonal, B splits
// on a cell, P describes a symmetry and L proposes a leaf. The output is
// only data. Lean checks each split, symmetry and price independently.
// The projection algorithm is adapted from ../packing/verify.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <memory>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
using Wide = __int128_t;
constexpr int radius = 14;
constexpr int N = 38, K = N * N;
constexpr I D = 1 << 20, R = 65536, total = N * D, bonus = 1 << 21;
constexpr int ad(int z) { return ((z / N + N - z % N) % N) * (N + 1) + z % N; }
I P[K], G[K], A, B;
double p[K], g[K];
struct Line {
  I stop, slope, fee;
};
vector<vector<Line>> grids;
// Seven multipliers and three distances for each.
Line marked[21];

void read_data() {
  I u[1 + N / 2] = {}, v[1 + N / 2] = {};
  for (int i = 0; i < radius; i++)
    cin >> u[i];
  for (int i = 0; i < radius; i++)
    cin >> v[i];
  cin >> A >> B;
  for (int z = 0; z < K; z++) {
    int q = abs(z / N - z % N);
    q = min(q, N - q);
    P[z] = u[q];
    G[z] = v[q];
    p[z] = double(P[z]) / D;
    g[z] = double(G[z]) / (R * D);
  }
  int n;
  cin >> n;
  grids.resize(n);
  for (auto &ls : grids) {
    int k;
    cin >> k;
    for (int i = 0; i < k; i++) {
      Line l;
      cin >> l.stop >> l.slope >> l.fee;
      ls.push_back(l);
    }
  }
  for (int i = 0; i < 21; i++) {
    int factor;
    auto &l = marked[i];
    cin >> factor >> l.stop >> l.slope >> l.fee;
    assert(factor == i / 3 + 1);
  }
  assert(cin);
}

// Entries of a mask are 1 (forced), -1 (absent), or 0 (free).
using Mask = array<int8_t, K>;
using Price = array<double, K>;
using Budget = array<I, N>;
using Bids = array<I, K>;
struct Edges {
  int n = 0, id[N];
  I mass = 0;
};
struct Node {
  Edges side[2 * N];
  int free_id[K], nf = 0;
  I mass = 0, paid = 0;
  explicit Node(const Mask &t) {
    for (int z = 0; z < K; z++)
      if (P[z]) {
        auto &a = side[z / N], &b = side[N + z % N];
        if (t[z] == 1) {
          a.mass += P[z];
          b.mass += P[z];
          mass += P[z];
          paid += G[z];
        } else if (!t[z]) {
          a.id[a.n++] = z;
          b.id[b.n++] = z;
          free_id[nf++] = z;
        }
      }
  }
};
struct Stats {
  int depth = 0, prunes = 0, leaves = 0;
  long long lines = 0;
} stats;

// A matching is a set of forced cells with no repeated row or column.
// For these rows and columns use the modified linear cost.
struct Extra {
  int factor = 0;
  I u = 0, cost = 0;
  bool tagged[2 * N]{};
  int code[2 * N]{}, at[K]{};
  double eff = 0;
  I threshold = 0;
  bool weighted(const int *k, const int *v, int m, I top) {
    u = P[0];
    if (top < u)
      return false;
    for (int i = 0; i < m; i++)
      if (k[i]) {
        int x = v[i] / N, y = v[i] % N;
        int f = abs(x - y);
        f = min(f, N - f);
        y += N;
        if (tagged[x] || tagged[y])
          return false;
        tagged[x] = tagged[y] = true;
        code[x] = code[y] = f + 3 * (k[i] - 1);
        at[v[i]] = code[x] + 1;
        factor += k[i];
        cost += k[i] * (G[f] + 3 * B * P[f]);
        eff += k[i] * P[f];
      }
    eff /= u;
    if (!factor)
      return false;
    // A tangent on the convex portion must also fit at the left
    // endpoint, the total mass already forced. See Step.endpoint.
    double a = u, h = top;
    auto xlog = [](double x) { return x > 0 ? x * log(x) : 0.; };
    double val = xlog(h) + eff * (xlog(h) - xlog(h - a));
    double lo = u * (eff + 1), hi = N * D * 15;
    lo = max(lo, h);
    for (int f = 0; f < 38; f++) {
      double q = (hi + lo) * .5;
      double eq = (1 + log(q) - eff * log(1. - a / q)) * h - q + eff * a * log(q - a);
      if (eq < val - .2)
        hi = q;
      else
        lo = q;
    }
    threshold = ceil(hi);
    return true;
  }
  Line line(int i) const { return marked[code[i]]; }
  void emit() const {
    int freq[21]{}, cnt = 0;
    for (int z = 0; z < K; z++)
      if (at[z])
        freq[at[z] - 1]++;
    for (int i : freq)
      cnt += i > 0;
    cout << "L " << cnt;
    for (int a = 0; a < 21; a++)
      if (freq[a]) {
        cout << " " << a << " " << freq[a];
        for (int z = 0; z < K; z++)
          if (at[z] == a + 1)
            cout << " " << ad(z);
      }
  }
  double mass() const { return double(u) / D; }
  // Leave room for the log interval in the kernel. With scale 10^13
  // and q < 2^26 each log has width at most 416/10^13. The
  // coefficient on the deletion difference is included in the margin.
  I quote(I q, I j) const {
    return I(ceil(R * (7 + log(double(D) / q) + eff * log(1. - double(u) / q)) + 3 * B - j +
                  6e-6 * (2 * eff + 4)));
  }
  I debit(I q) const {
    if (!u)
      return R * q;
    return R * q + cost + I(ceil(double(eff * R * u) * log(double(D) / (q - u)) + 2000.));
  }
} change;
void digits(const I *v, int len, int width) {
  const char *hex = "0123456789abcdef";
  cout << ' ';
  bool started = false;
  for (int i = len - 1; i >= 0; i--) {
    assert(v[i] >= 0 && v[i] < (I(1) << (4 * width)));
    for (int j = width - 1; j >= 0; j--) {
      int x = (v[i] >> (4 * j)) & 15;
      if (x || started) {
        cout << hex[x];
        started = true;
      }
    }
  }
  if (!started)
    cout << '0';
}
// For each line and each row (or column), cover the sum of the positive
// parts of bid - slope * count. Retain the largest deficit after the fee.
I eval(const vector<Line> &ls, const Bids &x, bool col) {
  Budget b{};
  for (auto l : ls) {
    Budget u{};
    for (int z = 0; z < K; z++)
      u[col ? z % N : z / N] += max<I>(0, x[z] - P[z] * l.slope);
    for (int i = 0; i < N; i++)
      if (!change.tagged[i + (col ? N : 0)])
        b[i] = max(b[i], u[i] - l.fee);
  }
  if (change.u) {
    for (int i = 0; i < N; i++)
      if (change.tagged[i + (col ? N : 0)]) {
        Line l = change.line(i + (col ? N : 0));
        I v = 0;
        for (int j = 0; j < N; j++) {
          int z = col ? i + N * j : j + N * i;
          v += max<I>(0, x[z] - P[z] * l.slope);
        }
        b[i] = max<I>(0, v - l.fee);
      }
  }
  return accumulate(b.begin(), b.end(), I(0));
}
// The interchange format has one digit of 48 bits per column. Each block
// of N digits holds several diagonals. Leave the farther diagonals fewer
// bits. Price and budget rounding are rechecked before emitting a leaf.
struct Layout {
  int width[N]{}, offset[N]{}, length = 0;
  explicit Layout(int s, bool mirror, bool omit) {
    static constexpr int bits[] = {23, 23, 22, 22, 22, 21, 20, 20, 19, 18, 17, 15, 14, 13};
    int used[N]{};
    for (int d = 0; d < radius; d++) {
      if (!d && (mirror || omit))
        continue;
      int w = s ? max(0, bits[d] - s) : 24;
      if (!w)
        continue;
      for (int i = 0; i <= int(d && !mirror); i++) {
        int t = i ? N - d : d, g = 0;
        while (used[g] + w > 48)
          g++;
        width[t] = w;
        offset[t] = g * N * 48 + used[g];
        used[g] += w;
        length = max(length, g + 1);
      }
    }
  }
  void emit(const Bids &b, int s, bool mirror, I rate) const {
    I a[N * radius]{};
    for (int z = 0; z < K; z++)
      if (b[z]) {
        int t = ad(z) / (N + 1), p = offset[t];
        assert(b[z] >= 0 && b[z] < (I(1) << width[t]));
        a[p / 48 + z % N] |= b[z] << (p % 48);
      }
    cout << " " << s << " " << int(mirror) << " " << rate;
    digits(a, length * N, 12);
    cout << "\n";
  }
};
// The budgets are maxima of sums of positive parts. Recompute the
// two affected rows (or row and column) after a coarse bid is moved
// by one unit. Use changes only when they reduce the total deficit.
struct Limits {
  I t[460];
  I h = 0;
  const Line *p;
  int n;
  void init(const vector<Line> &lines, bool tagged, const Bids &x, int i, bool col) {
    n = tagged ? 1 : int(lines.size());
    p = tagged ? marked + change.code[i + col * N] : lines.data();
    assert(n <= 460);
    for (int a = 0; a < n; ++a) {
      I v = -p[a].fee;
      for (int j = 0; j < N; ++j) {
        int z = col ? j * N + i : i * N + j;
        v += max<I>(0, x[z] - P[z] * p[a].slope);
      }
      t[a] = v;
      h = max(h, v);
    }
  }
  I raise(I w, I point, I delta, bool apply = false) {
    I top = 0;
    for (int a = 0; a < n; ++a) {
      I base = w - point * p[a].slope;
      I v = t[a] + max<I>(0, base + delta) - max<I>(0, base);
      top = max(top, v);
      if (apply)
        t[a] = v;
    }
    I r = top - h;
    if (apply)
      h = top;
    return r;
  }
};
// Both tangent bounds use the same row bids. The column bids depend
// on the quoted rate. When possible use the higher rate for both.
struct Lines {
  I q, t, j, d, f, left, right;
  I den = 4 * A + 3 * B;
  Lines(const Node &a, I q, I t, I j) : q(q), t(t), j(j) {
    d = change.quote(q, 0);
    f = change.quote(t, j);
    left = 2 * bonus * a.mass + B * total - change.debit(q);
    right = 2 * bonus * a.mass - change.debit(t) - I((Wide(j) * A * total + den - 1) / den);
  }
};
// Smallest legal tangent point for a given integral price.
I earliest(I d) {
  I lo = change.u ? change.threshold : 2;
  I hi = total;
  if (change.quote(lo, 0) <= d)
    return lo;
  while (lo < hi) {
    I t = (lo + hi) / 2;
    if (change.quote(t, 0) <= d)
      hi = t;
    else
      lo = t + 1;
  }
  return hi;
}
Lines combine(const Node &a, I r) {
  I den = 4 * A + 3 * B;
  I t0 = A * total / den;
  I q = earliest(r);
  I j = clamp<I>(change.quote(max<I>(t0, change.threshold), 0) - r, 0, den);
  if (t0 <= change.threshold)
    j = den;
  I t = earliest(r + j);
  return Lines(a, q, t, j);
}
// Test the two column budgets. When they fit, try to use just one
// rate by moving the two tangents towards the crossing of the budgets.
bool fits(const Mask &mask, const Node &a, const Bids &x, int k, Lines &c, bool &shared) {
  shared = true;
  I l = min(c.d, c.f), u = max(c.d, c.f);
  I h = eval(grids[k], x, false);
  if (h > min(c.left, c.right))
    return false;
  Bids z{};
  auto value = [&](I d) {
    for (int i = 0; i < K; i++) {
      I forced = mask[i] > 0 ? P[i] * bonus : 0;
      if (mask[i] >= 0)
        z[i] = forced + max<I>(0, G[i] + P[i] * d + forced - x[i]);
    }
    return h + eval(grids[k], z, true);
  };
  I high = value(u);
  if (high <= min(c.left, c.right))
    return true;
  // Reject coarse grids before trying to move the tangent points.
  if (high > (c.d >= c.f ? c.left : c.right))
    return false;
  I low = value(l);
  if (low > min(c.left, c.right))
    return false;
  // Separate rates work. Try to share the column check as well.
  auto trial = [&](Lines p, I v) {
    if (v <= min(p.left, p.right)) {
      c = p;
      return true;
    }
    return false;
  };
  if (trial(combine(a, u), high))
    return true;
  if (trial(combine(a, l), low))
    return true;
  while (u - l > 1) {
    I mid = (u + l) / 2;
    Lines cand = combine(a, mid);
    if (cand.left <= cand.right)
      l = mid;
    else
      u = mid;
    if (trial(cand, value(mid)))
      return true;
  }
  shared = false;
  return true;
}

// The maximum deficit at a row is a maximum of a constant and an
// affine function of slope one in any one bid. Locate their intersection.
I kink(const Limits &h, I bid, I mass) {
  I a = 0, b = -(1LL << 58);
  for (int j = 0; j < h.n; j++) {
    I slope = h.p[j].slope * mass;
    I base = h.t[j] - max<I>(0, bid - slope);
    a = max(a, base);
    b = max(b, base - slope);
  }
  return a - b;
}
int transpose(int z) { return z % N * N + z / N; }
// For symmetric boxes with diagonal marks, average a solution and
// its transpose. Opposite bids then sum to the common charge.
bool symmetric(const Mask &mask) {
  for (int i = 0; i < N; i++)
    if (change.tagged[i] && change.code[i] % 3)
      return false;
  for (int z = 0; z < K; z++)
    if (mask[z] != mask[transpose(z)])
      return false;
  return true;
}
// Round bids, adjusting them one at a time at the breakpoints of the
// piecewise linear costs. Use a complementary pair of bids if possible.
bool compress(const Mask &mask, const Node &a, const Bids &b, int k, const Lines &l, bool mirror) {
  I rate = max(l.d, l.f), bound = min(l.left, l.right) / (1 + mirror);
  bool omit = !mirror;
  for (int i = 0; i < N; i++)
    if (!mask[i * (N + 1)])
      omit = false;
  Bids target{};
  for (int z = 0; z < K; z++)
    if (P[z] && mask[z] >= 0) {
      I v = G[z] + P[z] * rate;
      target[z] = mirror ? ((v + 16383) >> 14) << 14 : v;
    }
  int n = mirror ? N : 2 * N;
  auto limits = make_unique<Limits[]>(n);
  for (int s = 16; s >= (omit ? 2 : 0); s--) {
    Layout table(s, mirror, omit);
    I step = I(1) << (14 + s);
    Bids x{}, y{}, upper{}, raw{};
    for (int z = 0; z < K; z++) {
      if (!P[z] || mask[z] < 0)
        continue;
      int d = ad(z) / (N + 1);
      if (mirror && d >= radius)
        continue;
      I forced = P[z] * bonus * mask[z];
      I v = 0, cap = (I(1) << table.width[d]) - 1;
      if (mirror && !d)
        v = ((target[z] + 16384) >> 15) << 14;
      else if (!mask[z]) {
        I ideal = b[z];
        if (mirror) {
          cap = min(cap, target[z] / step);
          ideal = (ideal + max<I>(0, target[z] - b[transpose(z)])) / 2;
        }
        upper[z] = cap;
        raw[z] = min(cap, (ideal + step / 2) / step);
        v = step * raw[z];
      }
      x[z] = v + forced;
      if (mirror) {
        if (d)
          x[transpose(z)] = target[z] - v + forced;
      } else
        y[z] = max<I>(0, target[z] - v) + forced;
    }
    I cost = 0;
    for (int i = 0; i < n; i++) {
      auto &h = limits[i];
      h.h = 0;
      h.init(grids[k], change.tagged[i], i < N ? x : y, i % N, i >= N);
      cost += h.h;
    }
    for (int pass = 0; cost > bound && pass < 4; pass++) {
      I prev = cost;
      for (int i = 0; i < a.nf && cost > bound; i++) {
        int z = a.free_id[i];
        if (!upper[z])
          continue;
        auto &h = limits[z / N], &c = limits[(mirror ? 0 : N) + z % N];
        I &r = x[z], &t = mirror ? x[transpose(z)] : y[z];
        I mass = P[z], u = kink(h, r, mass), v = target[z] - kink(c, t, mass);
        I pivot = clamp<I>(r, min(u, v), max(u, v)) / step;
        auto diff = [&](I j, bool apply = false) {
          I w = j * step;
          return h.raise(r, mass, w - r, apply) +
                 c.raise(t, mass, max<I>(0, target[z] - w) - t, apply);
        };
        I delta = 0, best = raw[z];
        for (I j : {pivot, pivot + 1}) {
          I bid = clamp<I>(j, 0, upper[z]);
          I gain = diff(bid);
          if (gain < delta) {
            best = bid;
            delta = gain;
          }
        }
        if (delta < 0) {
          cost += diff(best, true);
          raw[z] = best;
          r = step * best;
          t = max<I>(0, target[z] - r);
        }
      }
      if (prev == cost)
        break;
    }
    if (cost > bound)
      continue;
    assert(eval(grids[k], x, false) + (mirror ? 0 : eval(grids[k], y, true)) == cost);
    table.emit(raw, s + 15 * omit, mirror, mirror ? rate : 0);
    return true;
  }
  return false;
}
struct Proposal {
  int k;
  I q, t, j;
  Bids bids;
  Extra extra;
  bool shared;
};
Proposal best;
bool accept(const Mask &mask, const Node &a, const Price &x, I q, I t, I j) {
  // Round each tangent point down to the beginning of the plateau
  // of its upper-rounded rate. The debit is increasing on this interval.
  auto refine = [&](I z) {
    I hi = z, lo = change.u ? change.threshold : 2;
    lo = max<I>(lo, z - 2 * (z / R + 1));
    auto v = change.quote(z, 0);
    if (!change.u)
      return clamp<I>(I(ceil(D * exp(7.0 + (3. * B - v + 6.01e-05) / R))), lo, hi);
    while (lo < hi) {
      I t = (lo + hi) / 2;
      if (change.quote(t, 0) > v)
        lo = t + 1;
      else
        hi = t;
    }
    return hi;
  };
  q = refine(q);
  t = refine(t);
  Bids bids{};
  for (int z = 0; z < K; z++) {
    if (!mask[z] && P[z]) {
      I n = max<I>(0, llround((x[z] + 4 * p[z]) * R * D / 16384));
      assert(n < (1 << 24));
      bids[z] = n * 16384;
    } else if (mask[z] == 1)
      bids[z] = P[z] * bonus;
  }
  Lines trial(a, q, t, j);
  for (int k = 0; k < best.k; k++) {
    bool shared;
    if (fits(mask, a, bids, k, trial, shared)) {
      best = {k, trial.q, trial.t, trial.j, bids, change, shared};
      return true;
    }
  }
  return false;
}
void submit(const Mask &mask, const Node &a) {
  stats.leaves++;
  int k = best.k;
  change = best.extra;
  change.emit();
  const Bids &b = best.bids;
  Lines v(a, best.q, best.t, best.j);
  stats.lines += grids[k].size() * (best.shared ? 2 : 3);
  cout << " " << k << " " << v.q << " " << v.t << " " << v.j;
  if (best.shared) {
    if (symmetric(mask) && compress(mask, a, b, k, v, true))
      return;
    if (compress(mask, a, b, k, v, false))
      return;
  }
  Bids raw{};
  for (int z = 0; z < K; z++)
    if (!mask[z])
      raw[z] = b[z] >> 14;
  Layout(0, false, false).emit(raw, 0, false, 0);
}

int meshidx = -1;
inline double h(double v) { return v == 0 ? 0 : -v * log(v); }
double partial(double m, int i) {
  if (change.tagged[i]) {
    auto line = change.line(i);
    return double(line.fee) / (R * D) + m * double(line.slope - 4 * R) / R;
  }
  if (meshidx < 0)
    return 2 * h(m);
  I t = llround(m * D);
  auto &gs = grids[meshidx];
  auto x = lower_bound(gs.begin(), gs.end(), t, [](Line l, I m) { return l.stop < m; });
  return double(x->fee + t * (x->slope - 4 * R)) / (D * R);
}
// Greedy base-polytope projection for a single concave row cost.
// Pool adjacent intervals until their weighted slopes are increasing.
void project(const Edges &es, Price &x, const Price &y, int side) {
  if (es.n == 0)
    return;
  if (change.tagged[side]) {
    double v = double(change.line(side).slope - 4 * R) / R;
    for (int i = 0; i < es.n; i++)
      x[es.id[i]] = p[es.id[i]] * v;
    return;
  }
  struct Pool {
    int end;
    double weight, cost;
  };
  Pool pool[N];
  double ratio[N];
  int list[N];
  for (int j = 0; j < es.n; ++j) {
    int z = es.id[j];
    ratio[j] = (y[z] - g[z]) / p[z];
    list[j] = j;
    assert(abs(ratio[j]) < 1e30);
  }
  sort(list, list + es.n, [&](int a, int b) { return ratio[a] < ratio[b]; });
  double m = double(es.mass) / D, last = partial(m, side);
  int n = 0;
  for (int j = 0; j < es.n; ++j) {
    int z = es.id[list[j]];
    m += p[z];
    double t = partial(m, side);
    Pool e{j + 1, p[z], t - last + y[z] - g[z]};
    last = t;
    while (n && e.cost * pool[n - 1].weight < pool[n - 1].cost * e.weight) {
      --n;
      e.cost += pool[n].cost;
      e.weight += pool[n].weight;
    }
    pool[n++] = e;
  }
  int j = 0;
  for (int i = 0; i < n; ++i) {
    double r = pool[i].cost / pool[i].weight;
    while (j < pool[i].end) {
      int z = es.id[list[j++]];
      x[z] = p[z] * r + g[z] - y[z];
    }
  }
}

// Sort the residual slopes. The two minima of the resulting one-dimensional
// piecewise objective give the contact masses. At the kink m0, interpolate
// between the two fee slopes. Reject unpromising candidates cheaply.
struct Slope {
  double v, w;
  bool operator<(const Slope &s) const { return v < s.v; }
};
double margin;
bool propose(const Mask &mask, const Node &a, const Price &x, const Price &y, double base,
             double &critical) {
  Slope list[K];
  for (int j = 0; j < a.nf; ++j) {
    int z = a.free_id[j];
    double r = (x[z] + y[z] - g[z]) / p[z];
    assert(abs(r) < 1e30);
    list[j] = {r, p[z]};
  }
  sort(list, list + a.nf);
  double b = double(B) / R, c = double(A) / R;
  double m0 = N * c / (3 * b + 4 * c);
  double best = 1e50, t0 = double(a.mass) / D;
  double u = change.mass(), f = change.eff;
  // Invert the derivative on the convex part. There is a closed
  // form when the multiplier is one. Otherwise bisect the interval.
  auto opt = [&](double val, double l, double h) {
    double e = exp(clamp(val, -45., 4.));
    if (!change.u)
      return clamp(e, l, h);
    if (f != 1) {
      l = max(l, (1. + f) * u);
      if (l >= h)
        return h;
      if (log(l) - f * log(1. - u / l) >= val)
        return l;
      if (log(h) - f * log(1. - u / h) <= val)
        return h;
      for (int k = 0; k < 15; k++) {
        double m = (l + h) / 2;
        if (log(m) - f * log(1. - u / m) > val)
          h = m;
        else
          l = m;
      }
      return .5 * (l + h);
    }
    if (e <= 4 * u)
      return l;
    return clamp((e + sqrt(e * (e - 4 * u))) / 2, l, h);
  };
  double t1 = t0, t2 = t0;
  double sum = base;
  double sl = 0.;
  if (t0 >= m0)
    sl = -4 * c;
  for (int j = 0; j < a.nf; ++j) {
    double r = list[j].v, w = list[j].w;
    double m = t0 + w;
    if (t0 < m0 && m >= m0)
      sl = clamp(1 + log(m0) - f * log(1. - u / m0) + r, -4 * c, 3 * b);
    if (t1 >= t0)
      t1 = opt(3 * b - 1 - r, t0, m);
    if (t2 >= t0)
      t2 = opt(-4 * c - 1 - r, t0, m);
    t0 = m;
  }
  if (t0 < m0)
    sl = 3 * b;
  double s2 = min(t1, max(m0, t2));
  if (t2 >= m0)
    sl = -4 * c;
  if (t1 <= m0)
    sl = 3 * b;

  if (change.u) {
    I bound = change.threshold;
    t1 = max(t1, double(bound) / D);
    s2 = max(s2, double(bound) / D);
  }
  I j = clamp<I>(llround(3 * B - sl * R), 0, 4 * A + 3 * B);
  for (int k = 0; k < 2; k++) {
    double t = k ? s2 : t1;
    double slope = log(max(1e-30, t)) - f * log(1. - u / t) + 1 - (k ? sl : 3 * b);
    double intercept = k ? N * c * (3 * b - sl) / (3 * b + 4 * c) : -N * b;
    double q = sum + double(a.mass) / D * slope - t - intercept + f * u * log(t - u);
    for (int z = 0; z < a.nf; z++) {
      double v = list[z].v + slope;
      if (v >= 0)
        break;
      q += v * list[z].w;
    }
    if (q < best) {
      critical = slope;
    }
    best = min(best, q);
  }
  margin = best;
  if (best < -1e-12)
    return false;
  return accept(mask, a, x, max<I>(2, llround(t1 * D)), max<I>(2, llround(s2 * D)), j);
}
// Branch where forcing or excluding one free cell changes the marginal
// entropy costs the most across the available range of row and column sums.
constexpr double strength = 115.;
int selectCell(const Node &a, const Price &impact) {
  double pos[N * 2], lim[N * 2];
  for (int i = 0; i < N * 2; i++) {
    auto &es = a.side[i];
    pos[i] = double(es.mass) / D;
    I cnt = es.mass;
    for (int k = 0; k < es.n; k++)
      cnt += P[es.id[k]];
    lim[i] = double(cnt) / D;
  }
  double best = -1e50;
  int pick = -1;
  for (int k = 0; k < a.nf; k++) {
    int z = a.free_id[k];
    int i = z / N, j = z % N + N;
    double w = p[z];
    double on = h(pos[i] + w) - h(pos[i]) + h(pos[j] + w) - h(pos[j]);
    double off = h(lim[i] - w) - h(lim[i]) + h(lim[j] - w) - h(lim[j]);
    // After fixing the diagonal, prefer a cell whose projected
    // marginal price is close to the active tangent.
    double q = on + off - strength * impact[z];
    if (q > best + 1e-15)
      best = q, pick = z;
  }
  return pick;
}

int at(int d, int i) { return i % N * N + (i + d) % N; }
// Detect a rotation or reversal whose largest possible word is below
// the smallest word consistent with the mask. Return -1 if none is found.
int lex(const Mask &t, int d) {
  for (int shift = 0; shift < N; shift++)
    for (int dir : {1, -1}) {
      if (t[at(d, shift)] != 1)
        continue;
      for (int i = 0; i < N; i++) {
        int u = at(d, i), v = at(d, N + shift + dir * i);
        if (t[u] > 0 && t[v] < 0)
          return (dir > 0 ? shift : shift + N);
        if (u == v)
          continue;
        if (t[u] * t[v] != 1)
          break;
      }
    }
  return -1;
}
bool cheaply_bad(const Node &a, double base) {
  // Mixture of the forced set and the entire available set.
  double u = double(a.mass) / D, v = u, topl = -double(a.paid) / (R * D);
  for (int i = 0; i < 2 * N; i++) {
    auto &e = a.side[i];
    I m = e.mass;
    for (int j = 0; j < e.n; j++)
      m += P[e.id[j]];
    topl += 2 * h(double(m) / D);
  }
  for (int i = 0; i < a.nf; i++) {
    int z = a.free_id[i];
    v += p[z];
    topl -= g[z];
  }
  if (v - u < 1e-12)
    return false;
  double a0 = double(A) / R, b0 = double(B) / R;
  double slope = (topl - base) / (v - u);
  for (double ss : {3 * b0, -4 * a0}) {
    double x = clamp(exp(min(3., ss - slope - 1)), u, v);
    if ((x - u) * slope + base - h(x) - max(b0 * (3 * x - N), min(3 * b0 * x, a0 * (N - 4 * x))) <
        0.)
      return true;
  }
  return false;
}
// The search heuristics below do not enter the proof. A positive
// node may close by moving the row and column prices, or by applying
// several deletion inequalities with different multipliers.
constexpr int minGap = 21, minFixed = 4, maxFree = 30, stops = 3;
constexpr double extra = .4, range0 = 2.25;
bool search(int d, Mask mask, const Price &parent, int depth, bool symmetric,
            bool probing = false) {
  stats.depth = max(stats.depth, depth);

  int s = lex(mask, d);
  if (s >= 0) {
    if (probing)
      return false;
    stats.prunes++;
    cout << "P " << s << '\n';
    return true;
  }
  auto store = make_unique<Node>(mask);
  const Node &a = *store;
  auto state = make_unique<Price>(parent);
  auto &y = *state;
  auto trial = make_unique<Price>();
  auto &x = *trial;
  best.k = grids.size();
  auto base = [&]() {
    double value = -double(a.paid + change.cost) / (R * D);
    for (int i = 0; i < 2 * N; i++)
      value += partial(double(a.side[i].mass) / D, i);
    return value;
  };
  auto scores = make_unique<Price>();
  auto tmp = make_unique<Price>();

  double critical = 0.;
  auto sweep = [&](bool accelerate = false) {
    Price old;
    if (accelerate)
      old = y;
    for (int i = 0; i < N; i++)
      project(a.side[i], x, y, i);
    for (int i = N; i < 2 * N; i++)
      project(a.side[i], y, x, i);
    if (accelerate) {
      for (int j = 0; j < a.nf; j++) {
        int z = a.free_id[j];
        y[z] += .22 * (y[z] - old[z]);
      }
    }
  };

  // Extrapolate the iterates before the alternating projections.
  auto fast = [&](int steps) {
    auto &past = *tmp;
    for (int i = 0; i < steps; i++) {
      if (i > 0 && i < steps - 1) {
        double w = (i - 1.) / (i + 2.);
        for (int j = 0; j < a.nf; j++) {
          int z = a.free_id[j];
          double current = y[z];
          if (i > 1)
            y[z] += w * (current - past[z]);
          past[z] = current;
        }
      }
      sweep();
    }
  };
  change = {};
  meshidx = -1;
  double price = base();
  int ns = depth ? 9 : 96;
  if (cheaply_bad(a, price))
    ns = depth ? 5 : 40;
  for (int i = 0; i < ns; i++) {
    sweep(i >= 1 && i < ns - 2);
    if (i == 1 || i + 1 == ns || (i > 4 && i % 16 == 0)) {
      if (propose(mask, a, x, y, price, critical))
        break;
    }
  }
  for (int i = 0; i < a.nf; ++i) {
    int z = a.free_id[i];
    (*scores)[z] = abs(x[z] + y[z] - g[z] + p[z] * critical);
  }
  double plain = margin;
  auto children = make_unique<Price>(y);
  auto valid = []() { return best.k < int(grids.size()); };
  if (!valid() && plain > -.55) {
    fast(17);
    propose(mask, a, x, y, price, critical);
    plain = margin;
  }
  if (!valid() && plain > -.14) {
    for (int i = 0; i < 9; i++) {
      sweep(i < 6);
      if ((i == 3 || i == 8) && propose(mask, a, x, y, price, critical))
        break;
    }
  }
  // A sparse set of forced cells benefits most from deletion. Start
  // with a local density estimate and then try changing one coefficient.
  if (!valid() && d <= 2) {
    auto dist = [](int i, int j) {
      int n = abs(i - j);
      return min(n, N - n);
    };
    int v[5 * N], m = 0;
    for (int z = 0; z < K; z++)
      if (mask[z] > 0 && dist(z / N, z % N) <= (d ? 2 : 1))
        v[m++] = z;
    double crowd[5 * N]{};
    for (int j = 0; j < m; j++)
      for (int i = 0; i < m; i++)
        if (i != j) {
          int gap = dist(v[i] / N, v[j] / N) + dist(v[i] % N, v[j] % N);
          crowd[j] += exp(-gap / 5.);
        }
    int order[5 * N];
    iota(order, order + m, 0);
    sort(order, order + m, [&](int i, int j) { return crowd[i] < crowd[j]; });
    using Weights = array<int, 5 * N>;
    Weights keep{};
    double score = plain;
    Price seed = *children;
    auto test = [&](Weights k, int n) {
      if (valid())
        return;
      change = {};
      if (!change.weighted(k.data(), v, m, a.mass) || change.threshold > total)
        return;
      y = seed;
      fast(n);
      propose(mask, a, x, y, base(), critical);
      if (margin > score) {
        score = margin;
        keep = k;
        seed = y;
      }
    };
    for (int r : {5, 6, 4, 7, 3, 2, 1}) {
      Weights k{};
      bool used[2 * N]{};
      for (int i = 0; i < m; i++) {
        int j = order[i], a = v[j] / N, b = N + v[j] % N;
        if (used[a] || used[b])
          continue;
        k[j] = r > 3 ? clamp<int>(lround(r - 2.6 * crowd[j]), 0, 7) : r;
        if (k[j])
          used[a] = used[b] = true;
      }
      test(k, 7);
    }
    if (!valid()) {
      Weights k{};
      for (int i = 0; i < min(4, m); i++) {
        k[order[i]] = i ? 2 : 4;
        test(k, 7);
      }
    }
    for (int round = 0; round < 3 && !valid() && score > -.6; round++) {
      double prior = score;
      for (int i = 0; i < m && !valid(); i++) {
        int j = order[i], q = keep[j];
        for (int r : {0, q + 1, q - 1, 4, 2, 7}) {
          if (r == q || r < 0 || r > 7)
            continue;
          auto k = keep;
          k[j] = r;
          test(k, 6);
        }
      }
      test(keep, 28);
      if (score < prior + .001)
        break;
    }
  }
  if (valid()) {
    for (int j = 0; j < 6 && best.k > 2; j++) {
      meshidx = j < 2 ? -1 : max(0, best.k - 2 + j % 2);
      sweep();
      propose(mask, a, x, y, base(), critical);
    }
    if (probing)
      return true;
    submit(mask, a);
    return true;
  }
  if (probing)
    return false;
  if (!a.nf || depth >= 420) {
    cerr << "Failed at depth " << depth << " d " << d << " m " << a.mass << "\n";
    for (int z = 0; z < K; z++)
      if (mask[z] > 0)
        cerr << z << ' ';
    cerr << '\n';
    return false;
  }
  int z = -1;
  int pos0 = 0;
  for (int i = 0; i < N; i++)
    pos0 += mask[at(0, i)] == 1;
  bool sharp = depth >= 68 || plain > -.56 || pos0 >= 9;
  // Force a single bit if its opposite immediately violates minimality.
  for (int shift = 0; shift < N && z < 0; shift++)
    for (int dir : {1, -1}) {
      if (z >= 0)
        break;
      for (int i = 0; i < N; i++) {
        int u = at(d, i), v = at(d, N + shift + dir * i);
        if (u == v || mask[u] * mask[v] == 1)
          continue;
        if (i > 0) {
          if (mask[u] == 1 && !mask[v])
            z = v;
          if (!mask[u] && mask[v] == -1)
            z = u;
        }
        break;
      }
    }
  // Decide whether the maximum gap is less than three before spreading
  // the next choices. A large gap leaves an inexpensive endpoint.
  if (z < 0 && !d) {
    for (int i = 1; i <= 3; i++) {
      if (mask[at(0, i)] > 0)
        break;
      if (!mask[at(0, i)]) {
        z = at(0, i);
        break;
      }
    }
  }
  if (z < 0 && d)
    for (int i = 0; i < N; i++)
      if (!mask[at(d, i)]) {
        z = at(d, i);
        break;
      }
  if (z < 0 && !d && symmetric) {
    int gap = 1;
    while (gap < N && mask[at(0, gap)] < 0)
      gap++;
    int pos = 0, free = 0;
    for (int i = 0; i < N; i++) {
      pos += mask[at(0, i)] > 0;
      free += mask[at(0, i)] == 0;
    }
    // Probe a cell in the open arc when the gap is large.
    if (gap >= minGap && pos >= minFixed && free && free <= maxFree) {
      int pick = -1;
      double best = -1e30;
      for (int i = stops; i < gap - stops; i++) {
        int j = i + 1;
        if (mask[at(1, i)])
          continue;
        double v = -.35 * exp(-min(i, gap - j) / 4.0);
        for (int k = 0; k < N; k++) {
          double a = abs(i - k);
          a = min(a, N - a);
          double b = abs(i + .5 - k);
          b = min(b, N - b);
          if (mask[at(1, k)])
            v -= extra * exp(-a / range0);
          if (mask[at(0, k)] > 0)
            v -= exp(-b / 3.2);
        }
        if (v > best + 1.e-10) {
          best = v;
          pick = i;
        }
      }
      if (pick >= 0) {
        int a0 = at(1, pick), a1 = at(N - 1, pick + 1);
        if (x[a0] < x[a1])
          swap(a0, a1);
        mask[a0] = 1;
        if (search(0, mask, *children, depth + 1, false, true)) {
          cout << "B " << a0 / N << " " << a0 % N << '\n';
          submit(mask, Node(mask));
          mask[a0] = mask[a1] = -1;
          return search(0, mask, *children, depth + 1, true);
        }
        mask[a0] = 0;
      }
    }
  }
  if (z < 0) {
    static const Price empty{};
    int plain = selectCell(a, empty);
    if (plain / N == plain % N) {
      // Spread the early positive choices around the circle.
      // A forced gap nearby is useful for the same reason.
      double best = -1.e50;
      for (int i = 0; i < N; i++) {
        if (mask[at(0, i)])
          continue;
        double value = 0;
        for (int j = 0; j < N; j++) {
          int flag = mask[at(0, j)];
          if (flag) {
            int delta = min(abs(i - j), N - abs(i - j));
            value -= exp(-0.5 * delta) * (flag > 0 ? 1 : -0.3);
          }
        }
        if (value > best + 1.e-10) {
          best = value;
          z = at(0, i);
        }
      }

    } else if (sharp) {
      // Resolve nearly tight or dense clusters with refreshed prices.
      change = {};
      meshidx = -1;
      y = *children;
      fast(29);
      propose(mask, a, x, y, base(), critical);
      for (int i = 0; i < a.nf; ++i) {
        int z = a.free_id[i];
        (*scores)[z] = abs(x[z] + y[z] - g[z] + p[z] * critical);
      }
      z = selectCell(a, *scores);
    } else {
      double h[N] = {};
      bool pos[2 * N]{};
      auto near = [&](int i, int j) { return min(abs(i - j), N - abs(i - j)); };
      for (int z = 0; z < K; z++)
        if (mask[z] > 0) {
          int a = z / N, b = z % N;
          pos[a] = pos[b + N] = true;
          for (int i = 0; i < N; i++) {
            constexpr double range = 3.2;
            h[i] += (exp(-near(i, a) / range) + exp(-near(i, b) / range)) * .5;
          }
        }
      double best = -1e10;
      for (int i = 0; i < N; i++) {
        int j = (i + 1) % N, r = at(1, i), c = at(N - 1, j);
        for (int e : {r, c}) {
          if (mask[e])
            continue;
          int repeated = pos[e / N] + pos[N + e % N];
          double gain = -h[i] - h[j] - repeated * 5.;
          if (gain > best + 1e-10)
            best = gain, z = e;
        }
      }
      if (z < 0 || best < -4.8)
        z = plain;
    }
  }
  y = *children;
  // While the restrictions are symmetric, one positive branch
  // covers either orientation. Its complement omits both cells.
  int u = (z % N) * N + z / N;
  bool both = symmetric && u != z;
  if (both && x[z] < x[u])
    swap(u, z);
  cout << "B " << z / N << " " << z % N << '\n';
  mask[z] = 1;
  if (!search(d, mask, y, depth + 1, symmetric && !both))
    return false;
  mask[z] = -1;
  if (both)
    mask[u] = -1;
  return search(d, mask, y, depth + 1, symmetric);
}

int main() {
  ios::sync_with_stdio(false);
  read_data();
  Price init;
  for (int z = 0; z < K; z++)
    init[z] = g[z] / 2;
  for (int d = radius - 1; d >= 0; d--) {
    Mask root{};
    for (int z = 0; z < K; z++) {
      int dd = abs(z / N - z % N);
      if (min(dd, N - dd) < d)
        root[z] = -1;
    }
    root[at(d, 0)] = 1;
    stats = {};
    cout << "D " << d << '\n';
    if (!search(d, root, init, 0, d == 0))
      return 1;
    cerr << "d = " << d << ", leaves = " << stats.leaves << ", symmetry cuts = " << stats.prunes
         << ", depth = " << stats.depth << ", line tests = " << stats.lines << '\n';
  }
}
