# At what regularity can dimension disappear?

Take ordinary time over a connected closed smooth manifold $X$ of
positive dimension $d$. Place finitely many events freely, interpreting
strict precedence by elapsed time greater than distance and
incomparability by absolute time difference strictly less than
distance. Keep just the resulting order, up to relabelling. The
locations can change for each test. All signals to stationary
observers arrive. The data are **which** finite orders occur.

**Theorem.** If every finite order of a continuous Riemannian metric
on $X$ also occurs on $Y$ with a $C^{1,1}$ metric, $\dim X\le\dim Y$.
Even with a merely continuous target, $\min(\dim X,3)\le\dim Y$.

Conversely let $d\ge3$, $H$ be any smooth background metric, $p$ a
point and $V$ any open neighbourhood of it. Fix $0<\alpha<1$ and
$\varepsilon>0$. There is a single metric $\lambda^2H$ realizing
**every finite order**, with all of the following properties.

* $1/2\le\lambda\le 1$, $\lambda=1$ outside $V$ and
  $\|\lambda-1\|_{C^{1,\alpha}}<\varepsilon$.
* $\lambda$ is smooth except at $p$, twice differentiable there,
  $C^{1,\beta}$ for every $0<\beta<1$, and in $W^{2,q}$ for every
  finite $q\ge1$.
* Fix also an increasing continuous modulus $\omega$ vanishing at
  zero with $\omega(r)/r\to\infty$ as $r\downarrow0$. One may demand
  $\|\lambda-1\|_{C^{1,\omega}}<\varepsilon$, for instance for
  $\omega(r)=r\log(e/r)$ near zero.

For a prescribed finite list a smooth perturbation suffices.
The sites in this result are free. The [earlier argument](ONEPOINT.md)
also encodes arbitrary finite distance tables for experiments at rest,
using a different metric. The present proof needs no large change in
the speed of light and does not give those tables.

## A finite order in a narrow region

We give a robust local construction for any finite nonempty order $P$.
Use a small Gaussian chart with $H=ds^2+h_s(y)$, so the transverse
metric and its inverse are bounded by $A$ times the Euclidean form.
In auxiliary coordinates $(u,z)\in\mathbb R\times\mathbb R^{d-1}$
place the vertices at $v_i=(r_i,r_i^2,r_i^3,0,\ldots,0)$ with
distinct ranks $0<r_i<1$ increasing in a linear extension. Draw straight
segments for covers. They meet only at common endpoints and miss all
other vertices, by the Vandermonde determinant for triples and
quadruples. Write $\Gamma$ for the drawing and $W$ for a common
bound on the transverse slopes $|dz/du|$ of its segments.

For every $a$ take a compactly supported smooth function $b_a$ with
$b_a(v_i)=-1$ for $a\le i$ and $+1$ otherwise. On a common open
neighbourhood of $\Gamma$ require
$$
                 \partial_u b_a\le0,\qquad d_z b_a=0 .
$$
This is possible because the signs are nonincreasing on every cover.
Use constants on small disjoint vertex balls. Along each edge interpolate
monotonically in the middle third of its $u$ range, constant on the
outer thirds. Extend unchanged transversely to a narrow tube around the
part outside the balls, overlapping the balls where constant. Away
from the balls the tubes can be disjoint. Multiply by a smooth cutoff
equal to one near $\Gamma$ and supported inside this union. Intersect
these neighbourhoods over $a$. Choose a smooth $0\le\chi\le1$ equal
to one on the drawing, supported in the common neighbourhood.

Use small $L>0$ and much smaller dimensionless $\delta>0$.
Map $(u,z)$ to $(s,y)=(Lu,L\delta z)$ and write $x_i$ for the images
of the vertices. Put
$$
 t_i=(1-B\delta^2)Lr_i,\qquad
 \lambda_\delta=1-(B+K)\delta^2\chi(s/L,y/(L\delta))
$$
with $\lambda_\delta=1$ outside the chart. Choose $L$ small enough
that all rescaled supports and $H$-balls of radius $3L$ about the
event sites lie in a fixed box $U$ inside the chart. We choose $K,B$
below before $\delta$.

**Local lemma.** For every sufficiently small $\delta$ the events
realize $P$ strictly for $-dt^2+\mu(t,x)^2H$ whenever $\mu$ is
continuous, at least $1/2$ everywhere, and
$|\mu-\lambda_\delta|\le\delta^2$ on $[0,L]\times U$.

Take $K>4+AW^2$. On a cover path parametrized by $s$, set
$t=(1-B\delta^2)s$. The spatial speed times $\mu$ is at most
$$
       (1-(B+K-1)\delta^2)\sqrt{1+AW^2\delta^2}<1-B\delta^2.
$$
This proves the required strict comparisons.

To exclude all other paths use the functions
$$
 F_a(s,y)=(1-(B+2K)\delta^2)s+
              4KL\delta^2 b_a(s/L,y/(L\delta)).
$$
At vertex $i$ the difference $F_a(x_i)-t_i$ is
$2KL\delta^2(2b_a(v_i)-r_i)$, negative inside the upper set of $a$
and positive outside. The squared dual norm of the differential is
$$
 (1-(B+2K-4K\partial_u b_a)\delta^2)^2+
             16K^2\delta^2|d_z b_a|_{h_s^{-1}}^2.
$$
On the rescaled support of $\chi$ the norm is at most
$1-(B+2K)\delta^2<1-(B+K+1)\delta^2\le\mu$ for small $\delta$.
Elsewhere bound both derivatives by $M$ in Euclidean norms and
choose $B$ satisfying
$$
      2(B+2K-4KM)>16K^2AM^2+4.
$$
The squared norm is at most $1-4\delta^2+O(\delta^4)$, below
$(1-\delta^2)^2\le\mu^2$ for small $\delta$.

A causal path between events has $H$-length at most $2L$, so it stays
in $U$. Along it $t-F_a(x)$ increases strictly since its derivative
with respect to time is at least $1-|dF_a|_H/\mu>0$ almost everywhere.
Starting at $a$ it therefore cannot reach any vertex outside the
upper set. This rules out both causal directions for incomparable
pairs. For continuous static metrics a minimizing Lipschitz path
exists by compactness and the infimum length agrees with that of
piecewise smooth paths, as in
[Burtscher, Corollary 3.13](https://arxiv.org/pdf/1212.6962).
Thus equality of distance and elapsed time would already give a causal
path. This proves the strict distance version too.

## Gluing with small derivatives

For fixed drawing, chart and $L$, put $q_\delta=1-\lambda_\delta$.
The supremum bounds for orders zero, one and two of differentiation
are $O(\delta^2),O(\delta),O(1)$ respectively. The support has
volume $O(\delta^{d-1})$. In particular
$$
 [Dq_\delta]_\beta=O(\delta^{1-\beta}),\qquad
 \|q_\delta\|_{W^{2,q}}=O(\delta^{(d-1)/q})
$$
for finite $q$. For the first estimate bound the difference by
both twice the supremum and the Lipschitz constant times separation.
The $\omega$ seminorm tends to zero too. Use $O(r/\omega(r))$ for
small separations $r$, and the small supremum for the rest.

A finite list can be drawn as a disjoint union. For all orders use
disjoint open balls $V_j$ with disjoint closures inside
$V\setminus\{p\}$ accumulating only at $p$. Use one box inside
each, with $\rho_j=d_H(p,V_j)>0$. Put
$\beta_j=\max(\alpha,1-1/(j+1))$. With all constants for box $j$
fixed, choose $\delta_j$ so small that
$$
  \|q_j\|_{C^{1,\beta_j}}+\|q_j\|_{W^{2,j}}+[Dq_j]_\omega
           <2^{-j}\min(\varepsilon',\rho_j^2)
$$
for sufficiently small $\varepsilon'>0$. Set $\lambda=1-\sum q_j$.
The tail converges in all the indicated norms, using a fixed finite
atlas with bounded chart domains. Away from $p$ the sum is locally
finite. Since $|D\lambda(x)|=O(d_H(p,x)^2)$ near $p$, the derivative
is itself differentiable there. Each order survives by the local
lemma. The constants for the second derivatives depend on the drawing.
A uniform bound off $p$ would give a Lipschitz first derivative,
splitting a segment at $p$ if necessary. The dimension theorem below
rules this out.

## Smooth or analytic time dependence

Consider also $-dt^2+h_t$ on $\mathbb R\times X$, with $h_t$ jointly
continuous and $cH\le h_t\le CH$ for positive constants. Use piecewise
smooth future timelike curves for strict precedence. Spacelike pairs
exclude even Lipschitz causal curves in either direction. Each event
can reach any vertical observer within a fixed duration
$D>\sqrt C\,\operatorname{diam}_H X$. A causal path has $H$-speed at
most $1/\sqrt c$, giving Cauchy time slices.

For $d\ge3$ one can take $h_t=e^{-2f(t,x)}H$ with $f\ge0$ smooth,
$1/2\le e^{-f}\le1$ and $e^{-f}$ arbitrarily close to one uniformly
in $C^{1,\alpha}$ including time derivatives, while every finite
order occurs arbitrarily late. The metric is geodesically complete.
The factors converge to one on translated bounded slabs at both
ends in $C^{1,\beta}$ for every $0<\beta<1$. One can
confine the changes to intervals of arbitrarily small total duration.

Indeed list the orders with infinite repetition. Choose $L_j$ so that
$\sum 3L_j$ is as small as required. Take smooth cutoffs $0\le\xi_j\le1$
supported in $(-L_j,2L_j)$ and equal to one on $[0,L_j]$.
For $f_j=-\xi_j\log\lambda_{\delta_j}$ use the same derivative bounds
with constants depending on $j$. Choose $\delta_j$ with
$$
 \|f_j\|_{C^{1,\beta_j}}+
 \int_{\mathbb R}(\|f_j(t,\cdot)\|_\infty+
          \|\partial_t f_j(t,\cdot)\|_\infty)\,dt
       <2^{-j}\varepsilon'.
$$
Translate in time to successive intervals going to infinity with gaps
at least two, and sum. Local finiteness gives smoothness and the summable
tails give convergence on translated slabs. Each experiment uses
its central interval.

For completeness on a nonconstant affinely parametrized geodesic put
$T=\dot t$, $c_0=g(\dot\gamma,\dot\gamma)$,
$E=(T^2+|c_0|)^{1/2}>0$. The time equation gives
$\dot T=(\partial_t f)(T^2+c_0)$. On intervals with $T\ne0$,
$|d\log E/dt|\le\|\partial_t f(t,\cdot)\|_\infty$. Integrate from
the start or the last zero of $T$, where $E=\sqrt{|c_0|}$. The
integral bound gives a uniform bound on $E$ and hence on spatial
speed in either direction. Over finite affine intervals position
and velocity stay in a compact set, so the solution extends.

**Analytic version.** For a closed real-analytic submanifold of
Euclidean space with analytic $H$ we can take real-analytic $f$,
replacing confinement to the intervals by arbitrarily small
$\int\sup_X(1-e^{-f})\,dt$. Before translation extend each $f_j$
nonnegatively with compact support in space and time using
tubular projection and a cutoff. Convolve with an ambient Gaussian
to obtain $g_j\ge0$ entire in the complexified ambient coordinates.
Choose the widths so that the $C^2$ error and the two integral errors
together are below $2^{-j}\min(\varepsilon',\delta_j^2/8)$.
This follows by uniform approximation of derivatives and continuity
of translation in the time integral of the spatial supremum norm for
the compactly supported extensions. All widths are fixed before
choosing dates.

For translations $G_j(t,x)=g_j(t-T_j,x)$ and central intervals
$J_j=[T_j,T_j+L_j]$ choose $T_j$ successively so large that

* on $J_j\times X$ the sum of earlier terms is below $\delta_j^2/8$,
* on each $J_i\times X$ for $i<j$, $G_j<2^{-j}\delta_i^2/8$,
* on the complex ball of radius $j$, $|G_j|<2^{-j}$.

Real Gaussian decay gives the first two conditions. For the third,
the real part of the sum of squares in the kernel tends uniformly
to infinity on that ball as its real time support recedes. The series
converges normally on complex compact sets. Each translated error
and its first two derivatives tend to zero at both ends, with summable
$C^2$ bounds, so the convergence and integral properties persist.
On each central interval the sum differs from the intended $f_j$
by less than $\delta_j^2$, sufficient by the local lemma and
$|e^{-a}-e^{-b}|\le |a-b|$ for $a,b\ge0$.

## Why a uniform Lipschitz bound suffices

We show the dimension bound also for the changing histories just
defined. For inclusion of finite orders only the target needs
uniform $C^{1,1}$ bounds in space and time, measured in a fixed
finite spatial atlas on translated unit time intervals.

**Smoothing.** For each finite strict placement on the target,
smooth the spatial coefficients using partition of unity and
space-time convolution in the charts. The smooth histories have
common bounds on derivatives through order two and
$(c/2)H\le h_t\le2CH$, and converge uniformly. Timelike witnesses
persist by strictness on finitely many compact smooth pieces.
A causal curve along some subsequence for a required spacelike
pair would have a uniformly convergent subsequence by the speed
bound. Freeze the limiting coefficients at any point of the limit
curve. On a sufficiently short subinterval and for sufficiently
large indices all spatial velocities lie in the frozen unit ball
enlarged by any prescribed factor $1+\eta$. Convexity passes the
bound to difference quotients, hence to the limiting velocity
almost everywhere. The limit is causal, a contradiction. Thus the
same finite placement survives. The smoothing scale can depend on
the placement.

**Short diamonds.** There is a common $\ell>0$ for the smooth
histories such that on any closed causal diamond of duration at
most $\ell$ there is a continuous choice of causal segment for
every causally ordered pair. The speed bound puts the diamond
inside one relatively compact convex coordinate ball for small
$\ell$. Choose an affinely parametrized causal geodesic on $[0,1]$
by global hyperbolicity and
[Avez–Seifert](https://link.springer.com/article/10.1007/s41114-019-0019-x)
for distinct endpoints, constant otherwise. It lies in the diamond.
For $T=\dot t>0$ the speed bound and geodesic equation give
$|\dot T|\le C_2 T^2$. Hence $\max T\le e^{C_2\ell}\ell$ and the
coordinate velocity is $O(\ell)$. For two such solutions with the
same endpoints the coordinate difference $w$ satisfies
$$
 \|\ddot w\|_\infty\le C_3(\ell^2\|w\|_\infty+
                                \ell\|\dot w\|_\infty)
$$
by the common Lipschitz bound on Christoffel symbols. Both norms
on the right are bounded by $\|\ddot w\|_\infty$ because $w$
vanishes at the endpoints. This gives uniqueness for small $\ell$.
Velocity and acceleration bounds give subsequential $C^1$ convergence
with varying endpoints, and uniqueness gives continuity.

**The finite obstruction.** Use the sphere construction of
[the geometry paper, Section 4](https://hexagonmath.org/abs/2612.10834v1).
Triangulate $S^m$ by cells of chord diameter below $\eta<2/(m+2)$.
Take an interior point $a_A$ relative to each cell $A$ and a
flat event $(\eta\dim A,a_A)$. Decrease the time factor slightly
to avoid all light contacts while retaining strict precedences.
Each face strictly precedes its cell if proper. For any $u\in S^m$
every face of a cell containing $u$ is spacelike to every face of
a cell containing $-u$, including the cells themselves, since
$2-2\eta>m\eta$.

In spatial dimension at least $m+1$ this order fits in any open
set by scaling in coordinates flat at one point. Straight paths
witness timelike pairs and the speed bound confines competitors
to a shrinking region where the cones are uniformly close to flat
ones, preserving spacelike pairs. Continuity suffices. Add bottom
and top to the order, take $k$ successive copies with every
earlier member below every later one, and add one isolated element
unrelated even to the tips. Use successive tiny diamonds along a
vertical line spacelike to a fixed event on a different vertical.

If all these orders occurred on a uniformly $C^{1,1}$ target of
spatial dimension $m$, smooth separately for each $k$. All copies
must be within a common $D$ in time of the isolated event, using
$D>\sqrt{2C}\operatorname{diam}_H X$ with the target data.
Some copy has duration at most $2D/k$. For large $k$ use the short
diamond between its tips. Map the barycentric subdivision continuously
into it, taking vertices to cell events. On each simplex of nested
cells cone the opposite face to the last vertex using the chosen
segments. This agrees on common faces, is continuous even at the
cone point and stays causally between the first and last events.
Project to the spatial chart. By Borsuk–Ulam two antipodes have
equal projections, so their images are causally ordered on a
vertical, possibly equal. The first cell event at one antipode
then causally precedes the last at the other, a contradiction.
Taking $m$ the target dimension gives the assertion.

## The low dimensions even for continuous metrics

Use the same repeated orders with tips and an isolated element.
This time use the incidence order of $K_3$ or $K_5$, vertices
below edges precisely when incident. They occur for every $k$
exactly in spatial dimension at least two or three, respectively.

For the flat examples put the vertices at time zero. Give every
edge a ball containing strictly its endpoints only, with all
other sites strictly outside, and use the centre and radius as
its event. Distinct edge events are spacelike by triangle inequality,
since either pair has a vertex missing from the other. Take an
equilateral triangle of unit vectors $a,b,c$ about the origin.
For $a,b$ use centre $-2c$ and squared radius $7/2$ and likewise
for the other two pairs. For $K_5$ add poles $\pm w$ of length
$1/2$ normal to the plane. The first three balls still work.
Use the origin and squared radius $1/2$ for the poles. For $a,w$
use centre $a+w$ and squared radius $3/2$, and similarly by
symmetry. Scale and stack as above.

For the converse take a short copy in one chart, with no smoothing.
For each edge project the two timelike paths from its endpoints
to its event, reversing one projection. Paths of disjoint edges
cannot meet. Over an intersection the earlier point's starting
vertex would causally precede the later point's edge event. An
unrelated vertex cannot lie on such a path either. If earlier it
precedes the edge event and if later it follows one endpoint.
These are all forbidden causal pairs. In a line the path between
the outer vertices of three meets the middle one. In a plane any
continuous map of $K_5$ identifies points of two disjoint edges by
the planar van Kampen obstruction. This proves both claims.

Run `./check.sh regularity` for [exact finite calculations](../checks/regularity_check.py)
on the ball witnesses, graph and sign conditions for 5,231 orders
in fixed linear extensions and parameter inequalities for 81
sample choices. These do not check the analytic arguments. The
proofs above are written, reviewed by Claude Opus 5.6, which
suggested using the incidence obstruction. The full manuscript
is `regularity.tex` in the separate manuscript checkout.
