# Shrinking an experiment in a changing spacetime

This supplies the local step for [REPETITION](REPETITION.md).
The issue is the target. In [CONE_LIMITS](CONE_LIMITS.md) the signed
squared interval is squared time minus squared spatial distance.
In a changing metric there is no such formula. Centering exponential
coordinates at the lower tip makes the interval from **that tip**
exact. For the other pairs, expand in all variables except the
coordinate along a single null ray.

**Local shrinking lemma.** Take a small open diamond in a smooth
spacetime of spatial dimension $d\ge2$. Include its two tips and a
countable dense set in the diamond, without null pairs. Suppose that
growing finite prefixes, including the tips, can be placed in a
sufficiently small target chart of the same dimension with timelike
and spacelike pairs preserved. The target metrics may vary, converging
smoothly in a larger chart to a smooth Lorentz metric. Assume the
comparisons are local in those charts and the Lorentzian distances
of the two images of the tips tend to zero.

Then some nonempty open subdiamond of the source is conformally
diffeomorphic to an open subset of the limiting metric described
below. In spatial dimension at least three $W_{abcd}W^{abcd}$
vanishes there. In spatial dimension two the Cotton tensor vanishes
there.

One can always shrink the target chart for this local problem. Take
many successive timelike samples between the tips. Given a desired
chart size, some consecutive pair has images sufficiently close in
chart time on a subsequence if the number of samples is large enough.
Their Lorentzian distance tends to zero by the reverse
triangle inequality. All the intervening events are close by the local
speed bound. Use a small chart inside a larger normal region with
room for the comparisons and changes of frame. In the application
the uniform speed bound keeps global causal curves between these
events inside the larger chart.

This is a research proof using [COLLAPSE, Lemmas 4 and 6–8](COLLAPSE.md).
The estimates below replace the target product assumption in that
argument. The geometric inputs of the proof are listed at the end.

## Coordinates at the first tip

Consider any sequence of short timelike frame intervals $[p_n,q_n]$
with Lorentzian lengths tending to zero. The tips need not be samples.
Use exponential normal coordinates at $p_n$ with the timelike basis
vector taken from a smooth unit observer field. Rotate the spatial
frame to put the inverse exponential of $q_n$ along the positive
first spatial direction, using any direction if its spatial component
vanishes. Pass to a subsequence with converging frames. There is no
unbounded boost in this choice of basis.

Write $\alpha=t-x^1,\ \beta=t+x^1$ and $y$ for the transverse
coordinates in this tangent space. The flat form is
$\eta=-d\alpha\,d\beta+|dy|^2$. Use raw coordinates
$$
 p_n=(0,0,0),\qquad q_n=(m,N,0),\qquad 0<m\le N .
$$
Here and below $m,N$ depend on $n$. Put $a=\sqrt{mN}$, the Lorentzian
length, and $\rho=m/a=\sqrt{m/N}$. Normalize by
$$
  (\alpha,\beta,y)=(mu,Nv,az),\qquad \widehat g_n=a^{-2}g_n
  \quad\text{in the new coordinates}.
$$
The new tips are zero and $(1,1,0)$. We have $m\to0$ and can take
$N\to\nu\ge0$.

Choose a small constant $b$ so the relevant original points, including
all probes and allowable frame tips, have raw coordinate norms at most
$b$, with $N\le b$. Allow a fixed large multiple of $b$ for ambient
normal charts. This choice is possible by shrinking the original
configuration as above. All smooth bounds needed below are uniform
by smooth dependence of the geodesic equation and the inverse function
theorem on a smaller common chart. The raw coordinates vary with $n$.

### Diamonds stay bounded

Let $X=(\alpha,\beta,y)$ lie in the frame diamond. It lies in the
causal future of the origin, so by the exact radial formula
$$
 \alpha,\beta\ge0,\qquad |y|^2\le\alpha\beta.
$$
Parametrize a causal path through $X$ between the frame tips by
$T=\alpha+\beta$, a time function on the small chart. In normal
coordinates $E=g_n-\eta$ satisfies
$E_X(X,\cdot)=0$ by the Gauss lemma, and $|E_X|\le C T^2$ along
the path. Thus, with primes denoting derivatives in $T$,
$$
\begin{split}
 (\alpha')^2+|y'|^2-\alpha'
 &=\eta(X',X')\le |E_X(X'-X/T,X'-X/T)|\\
 &\le C T^2\big((\alpha')^2+|y'|^2\big)+C(\alpha^2+|y|^2).
\end{split}
$$
Here $\beta'=1-\alpha'$ and all estimates hold almost everywhere for
$T>0$. Absorb the first term for small $b$. Since
$\alpha^2+|y|^2\le T\alpha$, we get $\alpha'\ge-CT\alpha$.
Integrating **backwards from the upper tip** gives
$\alpha\le e^{C(m+N)^2}m$. Also $\beta\le2N$, so $|y|\le C a$.
Thus the normalized diamonds stay in one fixed box even when
$m/N\to0$.

## The limiting metric

For $\nu=0$ use $W=\mathbb R^{d+1}$. For $\nu>0$ take the strip
$|\nu v|<4b$, with unrestricted $u,z$. On compact subsets of $W$ the
normalized metrics converge smoothly to
$$
 \widehat g=-du\,dv + dz^\top G(v)\,dz
       +2\,dz^\top B(v)z\,dv+z^\top A(v)z\,dv^2 . \tag{1}
$$
For $\nu=0$ this is the flat form. For $\nu>0$ it is a plane wave in
coordinates adapted to the exponential map. For background see
[Blau, Frank and Weiss](https://arxiv.org/abs/hep-th/0603109).
Here we only need the form (1).

Indeed, on the raw $\beta$-axis the Gauss lemma gives
$E_{\beta j}=0$ for every index $j$. Differentiating $E_X(X,\cdot)=0$
there gives zero first derivatives of $E_{\beta\beta}$ too. At the
origin these conclusions hold by normal coordinates. Taylor expand
in $(\alpha,y)=a(\rho u,z)$ at fixed $\beta=Nv$. After division by
$a^2$ the $\beta\beta$ term in the pullback contributes $N^2$ times
a smooth quadratic expression in $(\rho u,z)$, and the $\beta y$
terms contribute $N$ times a smooth linear expression in the same
variables. The coefficient functions converge smoothly. If $\nu>0$
then $\rho\to0$. The $\alpha\alpha$ and $\alpha y$ coefficients carry
factors $\rho^2$ and $\rho$ respectively, and the $\alpha\beta$
coefficient has its flat value on the axis. The $yy$ block gives
$G(v)>0$. When $\nu=0$, all unweighted error coefficients also tend
to zero at the origin. These statements hold with all derivatives
on compact sets by the integral form of Taylor's formula.

Two features of (1) matter here.

1. The vector $\partial_u$ is parallel and null, so $v$ is affine
   on geodesics and a future causal curve with constant $v$ runs
   along a single $\partial_u$ generator. Orient $\partial_u$ to
   the future, so $v$ is nondecreasing on future causal curves.
2. The map $(u,v,z)\mapsto(\lambda^2 u,v,\lambda z)$ multiplies
   the metric by $\lambda^2$. At the image of a fixed point the
   scalar $W_{abcd}W^{abcd}$ is therefore $\lambda^{-4}$ times
   its value at that point. As $\lambda\downarrow0$ the image
   converges to a regular point on the axis. Thus the scalar
   vanishes everywhere. Its vanishing is conformally invariant.

In spatial dimension two there is only one transverse coordinate.
Put $w=\sqrt{G(v)}z$. The extra terms beside $-du\,dv+dw^2$ become
$2D(v)w\,dw\,dv+F(v)w^2dv^2$. Replacing $u$ by $U=u-D(v)w^2$
leaves
$$
       -dU\,dv+dw^2+A_0(v)w^2dv^2,\qquad A_0=F-D'.
$$
Here $dv$ is parallel and the Ricci tensor is $-A_0(v)dv^2$.
The scalar curvature is zero. The covariant derivative of the
Schouten tensor is therefore a multiple of $dv^{\otimes 3}$.
Antisymmetrizing gives zero Cotton tensor. In three spacetime
dimensions [this tensor is conformally invariant](https://arxiv.org/abs/gr-qc/0309008).

### Bounded pairs

On compact subsets of $W\times W$ the signed squared intervals in
the original normal region divided by $a^2$ converge smoothly to
those of (1), using the convention positive for timelike. Strictly
timelike or spacelike limiting comparisons hold eventually.
Comparable pairs have a unique geodesic segment between them in
$W$, and a causal curve between null related events must follow it.

Here are details justifying use of the whole strip. When $\nu=0$
restrict to any fixed box in the normalized coordinates and use smooth
convergence to flat space on a much larger box. When $\nu>0$ make
the further, **fixed** change
$$
 u=A_0\bar u,\qquad v=C_0\bar v,\qquad
 z=\sqrt{A_0C_0}\,\bar z,\qquad C_0=100 b/\nu .
$$
Divide the metric by $A_0C_0$. This simply replaces $m,N$ by
$A_0m,C_0N$. By choosing $A_0$ large, every given compact set lies
in a ball of radius $1/10$ in the barred variables. On the unit
ball the transformed metrics, for large $n$, and the limit are
uniformly close to the flat form in $C^2$ for sufficiently small
$b$, by the same Taylor bounds since $C_0N\to100b$. The extra
room in the raw chart is used here.

In either case use a common convex normal neighborhood for the
points, available by the inverse function theorem applied to the
geodesic boundary value problem near the flat metric. Equivalently,
on a fixed ball the exponential maps in these coordinates are
$C^1$ close to Euclidean translation, and the squared Euclidean
radius is strictly convex along short geodesics for sufficiently
small Christoffel symbols. The resulting segment for each $n$ is
the original one by uniqueness in the larger raw chart. This proves
smooth convergence of the intervals, by smooth dependence on both
endpoints. Orientation is fixed by continuity from the origin.
The limiting segment stays in $W$ since $v$ is affine. Any alleged
second segment or causal competitor has compact image, so enlarge
the box or $A_0$ to include it too and apply the same convex
neighborhood argument. This gives the asserted comparison properties.

## Probes outside the frame

A probe with scaled coordinates $Q=(U,V,w)$ may escape to infinity
although its **raw** coordinates are bounded by $b$. We need the limit
of its past on the frame, including the tangent planes of its cone.

Write $S_n(P,Q)$ for the normalized signed squared interval,
$P=(u,v,z)$. In raw normal coordinates take two points on the
$\beta$-axis. Their interval is zero. Its first differential is that
of $(\alpha-\alpha')(\beta-\beta')$ by first variation. Indeed the
connecting segment runs along the axis with constant tangent, whose
metric dual there is the flat one by the Gauss lemma. This also holds
on the diagonal. Expand in the two sets of remaining variables, keeping
both $\beta$ coordinates fixed. Exactly,
$$
 S_n(P,Q)=(u-U)(v-V)-\xi^\top M_n\,\xi,\qquad
 \xi=(z,w,\rho u,\rho U). \tag{2}
$$
Here $M_n$ is a smooth symmetric matrix of the **raw** endpoint
coordinates. Its raw derivatives are uniformly bounded. At the
origin its quadratic form is $|z-w|^2$ by the normal coordinate
formula for the second differential. Thus $M_n=M_0+O(b)$, where
$M_0$ denotes this constant matrix, on the whole region used. In
particular we retain the extra longitudinal arguments $\rho u,\rho U$.
Dropping them for a distant apex would be unjustified.

Pass to a subsequence with a contact $S_n(P_n,Q_n)=0$ at points
$P_n$ in a fixed compact subset of $W$. If no such subsequence
exists, the past is eventually all or empty on each compact connected
box, and a diagonal choice suffices. Set
$$
 L=1+|U|+|V|,\qquad R=1+|w|+\rho|U|.
$$
At contact, by absorbing the small error in the $w$ block of (2),
$$
 |w|^2\le C\left(1+|z|^2+|u-U|\,|v-V|
                     +\rho^2(u^2+U^2)\right).
$$
Consequently $L\to\infty$ when the apex escapes, and
$$
 \limsup R/L\le C,\qquad \limsup NR^2/L\le Cb . \tag{3}
$$
For the latter use $N|V|\le b$, $N\rho^2|U|=m|U|\le b$.
Also $\limsup N|v|\le4b$ at the bounded contact. Terms involving
fixed bounds on $z,u$ vanish after multiplication by $N/L$, except
possibly a multiple of $N|V|/L$, which also tends to zero. The
constants in (3) are independent of which fixed compact set contains
the contact.

### The limiting side of the cone

Differentiate (2) in $P$. On each fixed compact subset, for large
$n$,
$$
\begin{split}
 \frac{D_P S_n}{L}
  &=\frac{(-V,-U,2w)}{L}+O(b)+o(1),\\
 \frac{|D^2_P S_n|}{L}
  &\le C\,\frac{1+NR+N^2R^2}{L}.
\end{split} \tag{4}
$$
Indeed derivatives hitting the matrix carry factors $m,N,a$ in
the $u,v,z$ directions. Derivatives of $\xi$ are bounded. The
matrix error in the first line is bounded by a constant times
$bR/L+NR^2/L+o(1)$ by (3). The leading gradient has norm bounded
away from zero. Take $b$ small enough to retain that bound.

* If $\nu=0$ the Hessian bound tends to zero by (3). Using the
  zero at contact to bound the additive constant, a subsequence of
  $S_n/L$ converges in $C^1$ on compact sets to a nonconstant affine
  function. Its normal is null by convergence of the metrics at
  contact, since the differential of the interval on a null cone
  away from its vertex is null.
* If $\nu>0$, $V$ is bounded and $|U|\to\infty$. We have
  $R=O(\sqrt L)$. The $u$ and $z$ derivatives divided by $L$ tend
  to zero. In (2) the matrix factors for these derivatives are $m$
  and $a$, respectively, and $R/L\to0$. The $v$ derivative has
  fixed sign after taking a subsequence and is bounded away from
  zero. The Hessian bound now gives subsequential $C^1$ convergence
  on compact sets to a function only of $v$ with one simple zero.

In both cases the limit separates two half spaces. The past, if
nontrivial, limits to the past side of a null hyperplane in the flat
case and to $\{v\le v_0\}$ in the second case. To track the sheet,
take a point strictly on the positive side of the limiting signed
interval. The timelike relation at this point has a fixed orientation
on a subsequence. Every other point of that side has the same
orientation, by joining them inside it by a compact path and using
uniform convergence there. If this is the future of the probe the
past limit is empty. Near each boundary point the local graphs from
(4) separate the two sides with the same orientation. Time reversal
handles limits of futures. For a bounded apex the previous section
gives the ordinary past or future of its limiting point.

These descriptions give the needed one-sided convergence. For
$P_n\to P$ in the interior of the limiting past we have $P_n\ll Q_n$
eventually. Outside the closed limit we have $P_n\not\le Q_n$
eventually. Boundary points are approximable from the inside. Nested
pasts therefore have nested limits. At a common smooth boundary
point their tangent hyperplanes agree. On a limiting hyperplane the
only possible causal motion stays on one generator.

### A second enlargement

Near any limiting cone point $P$ away from the apex, take $H_n$ to
be the signed interval for a bounded probe or the interval divided
by $L$ for an escaping probe, with the appropriate sign. In both
cases it converges in $C^1$ to a defining function with nonzero
null differential at $P$ and its second derivatives are bounded.
For $P'_n\to P$ and any $\epsilon_n\downarrow0$,
$$
 \frac{H_n(P'_n+\epsilon_n X)}{\epsilon_n}
 =\frac{H_n(P'_n)}{\epsilon_n}+D H_n(P'_n)X+O(\epsilon_n)
$$
on bounded sets. If points on both sides are present at that
scale the constant is bounded. Thus the same affine thresholds as
in [CONE_LIMITS](CONE_LIMITS.md#a-second-magnification) hold at
arbitrary relative rates of shrinking.

## Applying the local argument

We spell out where the earlier proof uses its hypotheses. All the
source constructions take place in a much smaller chart inside the
given diamond. Choose timelike verticals and spacelike horizontal
slices, shrinking the chart so coordinate cones are uniformly as
close as needed to flat. Use the [source replacements](COLLAPSE.md#which-regions-can-be-shrunk)
in the following steps.

1. **Surround the samples.** Use the finite net of lower and upper
   samples $Z$ and the open union of diamonds $O$ from
   [the slab construction](COLLAPSE.md#the-smallest-diamond-around-an-experiment).
   Retain room in the original diamond for probes from both sides.
   Here the lower envelope is the least of the arrival graphs from
   lower tips and the upper envelope the greatest of the reverse
   graphs from upper tips. The central cylinder, the distant balls
   used in Lemma 7 and the contacts with neighboring tips use strict
   inequalities with slack, so the near-flat bounds suffice. Each
   diamond is connected and reaches a vertical through the central
   cylinder. For $z\in O$, every fiber other than its own meets
   the part spacelike to $z$. Indeed a lower tip strictly before $z$
   arrives strictly before $z$'s future cone on that fiber, and the
   reverse holds for an upper tip. Continuous endpoints and the
   connected punctured projection give the required connectedness.
   Any tip spacelike to $z$ can enter this part by one timelike step.
2. **Choose the frame.** Among target diamonds enclosing the images of
   $Z$, with tips in the reserved small region, choose one within a
   factor $1+1/n$ of least Lorentzian length. The infimum is positive
   because a fixed pair of samples in $Z$ has strictly timelike images.
   It tends to zero by the original two tips. The scaled images of
   $Z$ and all the samples in $O$ stay bounded by the diamond estimate.
   Pass diagonally to limits $f$ there and limiting cones for every
   other sample in the original diamond. By the bounded-pair and
   probe estimates these satisfy precisely the weak comparisons of
   [COLLAPSE](COLLAPSE.md#the-smallest-diamond-around-an-experiment).
   In particular $f(Z)$ cannot fit on a single null geodesic.
   Otherwise move the extremes of that finite set slightly outwards
   in timelike directions. They give a strict enclosing diamond of
   length less than $1/2$ in the limit where the original frame has
   length one. The displaced tips are admissible for large $n$ since
   the inverse scaling and chart maps have uniformly bounded derivatives
   on this box and the original samples have room to spare. This
   contradicts near minimality.
3. **Exclude further collapse.** [Lemma 4](COLLAPSE.md#one-coordinate-cannot-see-a-cone)
   uses only variation of source cone directions in a convex chart.
   [Lemma 6](COLLAPSE.md#no-two-directions-at-one-point) uses the
   finite connected graphs of that lemma, the supporting hyperplanes
   of nested pasts, and the second enlargement above. At that
   enlargement causal comparisons still give causal vectors in the
   frozen metric by the uniform Taylor bounds for bounded pairs at
   the diagonal. Two different limiting directions at a constant
   patch would force every step in the enlarged finite set to be
   a causal vector orthogonal to two different null lines, hence zero.
   This contradicts normalizing the enlarged set to diameter one.

   Consequently the probes of a constant patch that stay away from
   its value have one common null direction, using local constancy
   from nesting as in Lemma 6. The remainder of
   [Lemma 7](COLLAPSE.md#the-slab-does-not-go-to-a-point-anywhere)
   uses just the following properties of the limiting cones. An event
   weakly after a boundary point and in the same past lies on its
   boundary generator, by push-up and uniqueness of null segments.
   For the limiting hyperplanes the generator and one point determine
   the hyperplane, and comparable points in it are on the same
   generator. These hold by (1) and the description after (4).
   In detail, sandwich each sample spacelike to the center of the
   patch between opposite probes. Its image lies on the common
   null geodesic, or, if both probes escape, on the same null
   hyperplane. A timelike zigzag in the spacelike part from the
   constant patch reduces the latter case to the former. For the
   source probes use the light contacts on the vertical through
   the sample, moving slightly to the spacelike side and then
   to dense samples.

   If a tip $w$ were off that geodesic, it would thus be strictly
   related to the center, say later. On a distant central ball
   spacelike to both, the images lie on the geodesic. Each point
   of the ball has a light contact on the vertical through $w$
   strictly after $w$. The limiting past of each later probe cuts
   the geodesic in an initial interval with all points before its
   end interior. Indeed points on the geodesic before the image
   of the center strictly precede $f(w)$, since $f(w)$ is off the
   geodesic. A boundary segment further along would force the
   geodesic to be a generator with no such interior points.
   Lemma 4 makes the map constant on the ball. Apply the sandwich
   argument from two sufficiently separated points in this ball.
   Their two geodesics have both the constant image and $f(w)$
   in common, hence agree. Every tip is spacelike to at least one
   of these points. This puts all tips on one geodesic, contrary to
   the frame choice.

   Finally [Lemma 8](COLLAPSE.md#nor-to-a-light-ray) excludes a
   patch mapping into one null geodesic. A crossing probe in $O$
   or among the tips with image off that geodesic would give the
   same initial-interval argument on a smaller patch, forcing
   constancy. Otherwise propagate along broken light paths in the
   connected $O$ and out to every tip. Local broken light paths
   reach a neighborhood by flowing along $d+1$ independent local
   null geodesic fields. Again all the tips would lie on one geodesic.
4. **Extend.** If two strictly ordered samples in a small subdiamond
   of $O$ lost strictness, the intervening open set would map into
   a point or a null segment. Thus the limiting placement preserves
   timelike comparisons strictly. The local part of
   [the countable argument](CHANGING.md#keeping-the-same-events-between-tests)
   preserves spacelike pairs and extends it continuously and injectively.
   One-sided limits exist since the scaled images stay in a fixed
   box with a time coordinate $u+v$ and bounded causal speeds there,
   by (1) and smallness of $b$. Choose the subdiamond small enough
   to use the local null arrival graphs for the no-jump argument.
   Invariance of domain makes the image open. Chronology on a small
   causally convex subdiamond is preserved even intrinsically in
   the image. Subdivide a timelike path and join nearby successive
   images inside normal neighborhoods in the image. Reflection follows
   from causal convexity of the source. The chronology theorem now
   gives a smooth conformal diffeomorphism onto that open set.

This proves the local shrinking lemma. No time reflection of either
metric has been used. In [REPETITION](REPETITION.md) a curvature
test at one event and propagation along light rays replace the final
static curvature argument.
