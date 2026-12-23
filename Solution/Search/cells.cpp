// Local objective and derivatives for the numerical search. The Lean
// checker uses integer arithmetic and never calls this file.
// For each cell the unknowns are p[0..7] (global affine forms) and
// v[0..6] (local variables). The two matrices below are those of CellGram.
// The Schur complement leaves only eight dimensions for assembly.
#include <algorithm>
#include <cmath>
using std::log;
using std::sqrt;

static_assert(sizeof(int) == 4);
constexpr int N = 15;
struct Local {
  double R[7][9];
};
struct System {
  double g[N], h[N][N], val;
};
template <int K> inline bool chol(double (&a)[K][K], double &val) {
  for (int i = 0; i < K; i++) {
    for (int j = 0; j < i; j++) {
      double s = a[i][j];
      for (int k = 0; k < j; k++)
        s -= a[i][k] * a[j][k];
      a[i][j] = s * a[j][j];
    }
    double d = a[i][i];
    for (int k = 0; k < i; k++)
      d -= a[i][k] * a[i][k];
    if (!(d > 0))
      return false;
    val -= log(d);
    a[i][i] = 1. / sqrt(d);
  }
  return true;
}
template <int K> inline void inverse(double (&a)[K][K]) {
  // invert triangular then solve
  for (int i = 1; i < K; i++) {
    for (int j = 0; j < i; j++) {
      double s = a[i][j] * a[j][j];
      for (int k = j + 1; k < i; k++)
        s += a[i][k] * a[k][j];
      a[i][j] = -s * a[i][i];
    }
  }
  for (int i = 0; i < K; i++) {
    for (int j = i; j < K; j++) {
      double s = 0.;
      for (int k = j; k < K; k++)
        s += a[k][i] * a[k][j];
      a[i][j] = s;
    }
  }
  for (int i = 1; i < K; i++)
    for (int j = 0; j < i; j++)
      a[i][j] = a[j][i];
}
struct Der {
  int x, y, j;
  double c;
};
template <int K, int L>
inline void append(System &s, double (&a)[K][K], const Der (&D)[L]) {
  for (int i = 0; i < L; i++) {
    auto [x, y, j, alpha] = D[i];
    double ca = alpha * (x == y ? 1. : 2.);
    s.g[j] -= ca * a[x][y];
    for (int b = 0; b <= i; b++) {
      auto [v, w, k, beta] = D[b];
      double v1 = a[x][v] * a[y][w];
      if (w != v)
        v1 += a[x][w] * a[y][v];
      s.h[j][k] += ca * beta * v1;
      if (b != i)
        s.h[k][j] += ca * beta * v1;
    }
  }
}
template <bool grad>
inline bool atom(const double *p, const double *price, const double *v,
                 System &s) {
  double C = v[6];
  double c = price[3];
  if (!(C > 0))
    return false;
  double q[3], der[3];
  for (int i = 0; i < 3; i++) {
    if (price[i] > 0) {
      if (!(v[i] > 0))
        return false;
      q[i] = p[2 * i + 1] + 2. * price[i] * (1. + log(v[i] / price[i]));
      der[i] = 2. * price[i] / v[i];
    } else {
      q[i] = p[2 * i + 1];
      der[i] = 0.;
    }
  }
  const double u = v[3], w = v[4], r = v[5];
  double A[3][3] = {
      {q[0], -v[0], -u - w}, {-v[0], p[0], -r}, {-u - w, -r, p[6]}};
  double B[4][4] = {{q[1], -v[1], -C, u},
                    {-v[1], p[2], w, r},
                    {-C, w, q[2], -v[2]},
                    {u, r, -v[2], p[4]}};
  double fee = p[7] + 2. * c * log(C / c);
  if (!(fee > 0.) || !chol(A, s.val) || !chol(B, s.val))
    return false;
  s.val -= log(fee) + log(C);
  for (int i = 0; i < 3; i++)
    if (price[i] > 0.)
      s.val -= log(v[i]);
  if constexpr (!grad)
    return true;
  inverse(A);
  inverse(B);
  const Der dA[] = {{0, 0, 1, 1.},     {1, 1, 0, 1.},  {2, 2, 6, 1.},
                    {0, 0, 8, der[0]}, {0, 1, 8, -1.}, {0, 2, 11, -1.},
                    {0, 2, 12, -1.},   {1, 2, 13, -1.}};
  const Der dB[] = {{0, 0, 3, 1.},      {1, 1, 2, 1.},     {2, 2, 5, 1.},
                    {3, 3, 4, 1.},      {0, 0, 9, der[1]}, {0, 1, 9, -1.},
                    {2, 2, 10, der[2]}, {2, 3, 10, -1.},   {0, 3, 11, 1.},
                    {1, 2, 12, 1.},     {1, 3, 13, 1.},    {0, 2, 14, -1.}};
  append(s, A, dA);
  append(s, B, dB);
  for (int i = 0; i < 3; i++) {
    if (price[i] > 0) {
      s.h[i + 8][i + 8] -= (s.g[2 * i + 1] * der[i] - 1. / v[i]) / v[i];
      s.g[i + 8] -= 1. / v[i];
    } else {
      s.g[i + 8] = 0.;
      for (int j = 0; j < N; j++)
        s.h[i + 8][j] = s.h[j][i + 8] = 0.;
      s.h[i + 8][i + 8] = 1.;
    }
  }
  double dc = 2. * c / C;
  s.g[7] = -1. / fee;
  s.h[7][7] = 1. / (fee * fee);
  s.g[14] -= dc / fee;
  s.h[7][14] = s.h[14][7] = dc / (fee * fee);
  s.g[14] -= 1. / C;
  s.h[14][14] += 1. / (C * C) + dc * (dc / (fee * fee) + 1. / (C * fee));
  return true;
}
// local triangular elimination of witness variables
inline int schur(System &s, Local &l) {
  for (int i = N - 1; i >= 8; i--) {
    double v = s.h[i][i];
    if (!(v > 0.))
      return -1;
    v = 1. / v;
    s.h[i][i] = v;
    double y = s.g[i] * v;
    for (int j = 0; j < i; j++) {
      double a = s.h[i][j];
      s.g[j] -= a * y;
      for (int k = 0; k <= j; k++)
        s.h[j][k] -= a * v * s.h[i][k];
    }
  }
  for (int i = 8; i < N; i++) {
    for (int j = 0; j < 9; j++) {
      double v = (j == 8 ? s.g[i] : s.h[i][j]);
      for (int k = 8; k < i; k++)
        v += s.h[i][k] * l.R[k - 8][j];
      l.R[i - 8][j] = -v * s.h[i][i];
    }
  }
  return 0;
}
extern "C" double loss(int n, const double *f, const double *a,
                       const double *v) {
  System s = {};
  for (int i = 0; i < n; i++)
    if (!atom<false>(f + 8 * i, a + 4 * i, v + 7 * i, s))
      return INFINITY;
  return s.val;
}
extern "C" double assemble(int n, int m, const double *f, const double *a,
                           const double *v, const int *ptr, const int *ids,
                           const double *co, double *g, double *H, Local *l,
                           double *decr) {
  double val = 0., d = 0.;
  for (int i = 0; i < n; i++) {
    System s = {};
    if (!atom<true>(f + 8 * i, a + 4 * i, v + 7 * i, s))
      return INFINITY;
    if (schur(s, l[i]))
      return INFINITY;
    val += s.val;
    for (int k = 8; k < N; k++)
      d += s.g[k] * s.g[k] * s.h[k][k];
    for (int k = 0; k < 8; k++)
      for (int j = 0; j < k; j++)
        s.h[j][k] = s.h[k][j];
    for (int k = 0; k < 8; k++) {
      for (int j = ptr[8 * i + k]; j < ptr[8 * i + k + 1]; j++) {
        int c = ids[j];
        g[c] += co[j] * s.g[k];
        double *h = H + m * c;
        for (int w = 0; w < 8; w++) {
          double alpha = co[j] * s.h[k][w];
          for (int z = ptr[i * 8 + w]; z < ptr[i * 8 + w + 1]; z++)
            h[ids[z]] += alpha * co[z];
        }
      }
    }
  }
  *decr = d;
  return val;
}
extern "C" void recover(int n, const double *dp, Local *l, double *dv) {
  for (int i = 0; i < n; i++)
    for (int k = 0; k < 7; k++) {
      double val = l[i].R[k][8];
      for (int j = 0; j < 8; j++)
        val += dp[8 * i + j] * l[i].R[k][j];
      dv[7 * i + k] = val;
    }
}
