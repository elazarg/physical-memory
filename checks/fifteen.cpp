// Interval certificate for the three loop inequalities in notes/FIFTEEN.md.
// A double-precision search proposes weights. Each accepted box must
// independently pass slack_bound<Interval>, including all comparisons in the proof.
// C++17 with signed 128-bit integers, e.g. g++ -O3 -std=c++17.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error This checker requires assertions.
#endif
using namespace std;
const long long ONE = 1LL << 40;
using I = __int128_t;
// Closed intervals in multiples of 2^-40. Endpoints have magnitude <2^61,
// so products and rounded divisions fit in signed 128-bit intermediates.
// Strict and weak comparisons require a proof for all points of both intervals.
struct Interval {
  long long l, h;
  Interval() = default;
  Interval(double x) {
    assert(floor(x * ONE) == x * ONE && abs(x) < 1000000);
    l = h = x * ONE;
  }
  static Interval z(I l, I h) {
    assert(l <= h && (l > -(I(1) << 61)) && h < (I(1) << 61));
    Interval t;
    t.l = l;
    t.h = h;
    return t;
  }
  static I divf(I a, I b) {
    assert(b > 0);
    return a >= 0 ? a / b : -((-a + b - 1) / b);
  }
  friend Interval operator+(Interval a, Interval b) { return z(I(a.l) + b.l, I(a.h) + b.h); }
  friend Interval operator-(Interval a, Interval b) { return z(I(a.l) - b.h, I(a.h) - b.l); }
  friend Interval operator-(Interval a) { return z(-a.h, -a.l); }
  friend Interval operator*(Interval a, Interval b) {
    I A = I(a.l) * b.l, B = I(a.l) * b.h, C = I(a.h) * b.l, D = I(a.h) * b.h;
    return z(divf(min({A, B, C, D}), ONE), -divf(-max({A, B, C, D}), ONE));
  }
  friend Interval operator/(Interval a, Interval b) {
    assert(b.l > 0);
    return z(divf(I(a.l) * ONE, a.l < 0 ? b.l : b.h), -divf(-I(a.h) * ONE, a.h < 0 ? b.h : b.l));
  }
  static long long root(long long a) {
    if (a <= 0)
      return 0;
    // The floating estimate is only a starting value for exact integer square root.
    long long r = sqrt(double(a) * ONE);
    I v = I(a) * ONE;
    while (I(r) * r > v)
      r--;
    while (I(r + 1) * (r + 1) <= v)
      r++;
    assert(I(r) * r <= v && I(r + 1) * (r + 1) > v);
    return r;
  }
  friend Interval sqrt(Interval a) {
    assert(a.h >= 0);
    return z(root(a.l), root(a.h) + 1);
  }
  friend bool operator<(Interval a, Interval b) { return a.h < b.l; }
  friend bool operator>(Interval a, Interval b) { return b < a; }
  friend bool operator<=(Interval a, Interval b) { return a.h <= b.l; }
  friend bool operator>=(Interval a, Interval b) { return b <= a; }
  friend bool operator==(Interval a, Interval b) { return a.l == b.h && a.h == b.l; }
};
template <class T> T mn(T a, T b) { return min(a, b); }
template <class T> T mx(T a, T b) { return max(a, b); }
template <> Interval mn(Interval a, Interval b) { return Interval::z(min(a.l, b.l), min(a.h, b.h)); }
template <> Interval mx(Interval a, Interval b) { return Interval::z(max(a.l, b.l), max(a.h, b.h)); }
template <class T> T sq(T t) { return t * t; }
template <class T> T rt(T t) { return sqrt(mx(T(0), t)); }
template <class T> T co(T t) { return (1 - sq(t)) / (1 + sq(t)); }
template <class T> T si(T t) { return 2 * t / (1 + sq(t)); }
template <class T> T ss(T t) { return t / sqrt(1 + sq(t)); }
template <class T> T v(T u, T c) { return rt(1 + u * (u - 2 * c)); }

// Closed parameter ranges [u,U], [t,T], [a,b].
struct Box {
  double u, U, t, T, a = -1, b = 1;
};
struct Weights {
  double m, n, p = -1;
  bool scale = false;
};
// r contains u = xy/yz, t = tan(theta/2), alpha = (Ax-Ay)/xy.
// w.m is mu, w.n is nu (if scale is false) or nu/u (if true).
// w.p >= 0 chooses a fixed tan(phi/2) in the hyperbola bound.
// An unavailable bound returns 100, deliberately a failing score.
template <class T> T slack_bound(Box r, Weights w) {
  T u = r.u, U = r.U, t = r.t, z = r.T, a = r.a, b = r.b;
  T c = co(z), C = co(t), h = mn(si(t), si(z)), s = ss(z), sl = ss(t);
  T mu = w.m, lo = w.scale ? u * w.n : T(w.n), hi = w.scale ? U * w.n : T(w.n);
  T M = 1 - mu, l = M - hi, m = (mu + lo) / M;
  if (!(l > 0))
    return 100;
  // Upper bound for A_0.
  T A = 100;
  if (w.n == 0)
    A = b;
  // Lens containing X or the point 2 nu e.
  if (hi <= c && v(u, c) + 1 - u <= 2 - 2 * hi)
    A = mn(A, T(1));
  // A point where the two boundary circles of the lens intersect.
  if (w.scale || 10 * u > hi) {
    T g = w.scale ? T(w.n) : hi / u;
    T p = mn(lo * c + rt(1 - lo * lo) * h, hi * c + rt(1 - hi * hi) * h);
    A = mn(A, 2 * g + rt(1 + 4 * g * (g - p)));
  }
  // Project the hyperbola onto a tilted normal.
  if (a > 0) {
    T cp = c, sp = si(z), d = 0;
    if (w.p >= 0) {
      if (!w.scale && !(u > 0))
        return 100;
      cp = co(T(w.p));
      sp = si(T(w.p));
      T g = w.scale ? T(w.n) : hi / u;
      auto loss = [&](T x) { return 4 * g * sq(x - w.p) / ((1 + sq(x)) * (1 + sq(T(w.p)))); };
      d = mx(loss(t), loss(z));
    }
    if (cp >= 0 && sp <= a) {
      auto f = [&](T x) {
        if (x == 1)
          return 1 + d;
        return x + hi * (cp - rt(sq(x) - sq(sp))) + d;
      };
      A = mn(A, mx(f(a), f(b)));
    }
  }
  if (!(A < 100))
    return 100;
  // Upper bound for B_0.
  T B = 0;
  if (w.m > 0) {
    if (w.scale)
      B = rt(sq(mu) + sq(T(w.n)) + 2 * mu * w.n * C) - w.n;
    else if (w.n == 0)
      B = mu;
    else
      B = mu * (mu * U + 2 * hi * C) / (rt(sq(mu * U) + sq(hi) + 2 * mu * U * hi * C) + hi);
  }
  // Upper bound for D_0.
  T D;
  if (m >= 1)
    D = -M;
  else if (m >= s) {
    T eta = v(u, c) + 1 - u;
    // Use the third loop to rule out a large displacement of D.
    bool improved = (m - s) * 8 * (1 - m) >= (1 + sl * sl - 2 * m * sl) * eta;
    if (improved)
      D = -M;
    else if ((v(U, c) + U - 1) / U <= 2 * m)
      D = -M;
    else
      return 100;
  } else {
    // Rotate e towards Z by at most twice arcsin m.
    T j = mn(m, s);
    T p = (1 - 2 * sq(j)) * c + 2 * j * rt(1 - j * j) * si(z);
    D = M * (U - 2 * p) / (1 + v(U, p));
  }
  // Lower bound for C_0.
  if (w.m == 0)
    return A + B + D;  // C_0 >= 0
  T Z = mn(l, mu) * (1 + (u - 2 * C) / (1 + v(u, C)));
  if (mu <= l) {
    // Apply the complex triangle inequality to the three distances from C.
    T f = mu * u + h * rt(sq(l) - sq(mu)) - C * mu;
    T z0 = 4 * mu * f / (l + rt(sq(l) + 4 * mu * u * f));
    Z = mx(Z, z0);
  }
  return A + B + D - Z;
}

// Weight proposals and coverage. Every successful return at a leaf goes
// through the interval check in eval, regardless of the double score.
double dyadic(double x) { return round(x * 65536) / 65536; }
int boxes = 0, leaves = 0, max_depth = 0;
void visit(Box r, int dep) {
  assert(0 <= r.u && r.u < r.U && 0 <= r.t && r.t < r.T && -1 <= r.a && r.a < r.b && r.b <= 1);
  boxes++;
  max_depth = max(max_depth, dep);
  Weights best{};
  double e = 1e6;
  auto eval = [&](Weights w) {
    if (w.m < 0 || w.m > .5 || w.n < 0 || w.n > 8)
      return false;
    double score = slack_bound<double>(r, w);
    if (score < e) {
      best = w;
      e = score;
    }
    if (score < 1e-10 && slack_bound<Interval>(r, w) <= 0) {
      ++leaves;
      return true;
    }
    return false;
  };
  for (int i = 0; i <= 20; i++) {
    double mu = i / 40.;
    if (eval({dyadic(mu), dyadic(1 - 2 * mu)}))
      return;
    if (eval({dyadic(mu), 0}))
      return;
  }
  for (int i = 0; i <= 20; i++)
    for (int j = 1; j <= 24; j++) {
      double mu = dyadic(i / 40.), nu = dyadic((1 - 2 * mu) * j / 24.);
      if (eval({mu, nu}))
        return;
      if (r.U <= 1 && eval({mu, dyadic(j / 16.), -1, true}))
        return;
    }
  if (r.a > 0 && r.t < 1.3) {
    double p0 = dyadic(r.a / (1 + sqrt(1 - r.a * r.a)) - 1. / 65536);
    for (int i = 3; i <= 20; i++)
      for (int j = 1; j <= 22; j++)
        if (eval({dyadic(i / 40.), dyadic(j / 16.), p0, true}))
          return;
  }
  if (e < .08 || dep > 12) {
    for (double dx = .015625; dx >= .00001; dx *= .5) {
      auto h = best;
      for (int i = -1; i <= 1; i++)
        for (int j = -1; j <= 1; j++)
          if (eval({h.m + i * dx, h.n + j * dx, h.p, h.scale}))
            return;
      if (best.p > 0 && eval({best.m, best.n, best.p - dx, best.scale}))
        return;
    }
  }
  if (dep >= 32) {
    fprintf(stderr, "Uncovered box at depth %d.\n", dep);
    exit(1);
  }
  // Only split alpha once the coarser bounds have failed.
  if (r.a < 0 && r.t < 1.4 && r.U <= 1 && dep >= 3 && r.b == 1) {
    double p[] = {r.a, .5, .75, .875, .96875, r.b};
    for (int k = 0; k < 5; k++) {
      Box z = r;
      z.a = p[k];
      z.b = p[k + 1];
      visit(z, dep + 1);
    }
    return;
  }
  Box L = r, H = r;
  double wu = (r.U - r.u) / (r.U + .7), wt = (r.T - r.t) / (r.T + .25), wa = r.a > 0 ? r.b - r.a : 0;
  if (wa >= wu * .25 && wa >= wt)
    L.b = H.a = (r.a + r.b) / 2;
  else if (wu * .25 > wt)
    L.U = H.u = (r.u + r.U) / 2;
  else
    L.T = H.t = (r.t + r.T) / 2;
  visit(L, dep + 1);
  visit(H, dep + 1);
}
int main() {
  // Adjacent closed boxes, with shared endpoints, cover [0,256] x [0,5].
  for (double u = 0; u < 256; u = u ? 2 * u : .25) {
    double U = u ? 2 * u : .25;
    for (double a = 0; a < 5;) {
      double b = a + (a < 1 ? 1. / 16 : 1. / 4);
      visit({u, U, a, b}, 0);
      a = b;
    }
  }
  printf("Verified %d boxes with %d leaves and maximum depth %d.\n", boxes, leaves, max_depth);
}
