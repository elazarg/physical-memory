# How much does a closed universe have to stand still?

With ordinary time over a smooth closed space, the possible outcomes
of all finite programs [determine the shape up to scale](RECONSTRUCTION.md).
If the spatial metric can change with time, the answer to the
[question in CLOSED](CLOSED.md) is **no**, even with no horizons.

* On $S^1\times S^2$ two analytic histories agree on every finite test.
  In one the Weyl tensor vanishes somewhere. In the other it never does.
  Their entire causal orders differ. Even **one countable list of strict
  comparisons** tells them apart.
* On $S^3$ and $T^3$ one can give each space a single smooth history
  admitting **every finite order**. The same works on any connected
  closed smooth manifold of dimension at least three, even $S^4$.
  The histories can differ from ordinary time over prescribed metrics
  for a total time as short as desired.
* With free sites, [small perturbations](REGULARITY.md#smooth-or-analytic-time-dependence)
  even in $C^{1,\alpha}$ suffice for any fixed $0<\alpha<1$. A
  uniform $C^{1,1}$ estimate together with uniform positive lower
  and upper metric bounds restores dimension.
* The threshold of three is sharp. On a [closed surface](SURFACES.md#when-the-surface-changes-with-time)
  finite programs still determine topology even when signals can be lost.
* If we give up the small changes in travel times, every finite order
  can even be realized at [arbitrarily prescribed laboratories](FIXED-LABS.md)
  on vertical geodesics, with only a common time shift and scale to choose.
* Mark the **same short clock interval** on one timelike observer
  across tests. With arbitrarily fine ticks there, [read values
  recover the whole conformal geometry](ONE-CLOCK.md) in equal
  spatial dimension at least two. [Four windows on that arc](FOUR-TICKS.md#four-instructions-when-the-geometry-changes)
  inside a small enough chart already force conformal equivalence,
  without requiring the resulting map to match the arcs pointwise.

All examples are globally hyperbolic and geodesically complete. The
analytic examples also satisfy the dominant energy condition for the
effective stress tensor with zero cosmological constant. No matter
model is imposed. The second construction makes no energy claim.

The two arguments use different freedoms in repeating an experiment.
In the first, one can wait for almost the same conditions. In the
second, larger experiments can require later dates. Neither argument
changes the history of the universe to suit a program.

## What counts as the same experiment

Use $g=-dt^2+h_t$ on $\mathbb R\times X$ with $X$ connected and closed.
All the examples have smooth $h_t\le H$ for one fixed Riemannian metric
$H$. For $D$ larger than the diameter of $H$, every event is strictly
before **every** event more than $D$ later. A shortest spatial route for
$H$ suffices. On every bounded time interval there is also a positive
lower bound $h_t\ge cH$. Thus a causal curve parametrized by $t$ has
bounded speed there. At a finite end time it has an endpoint and can
be extended. The time slices are Cauchy and every signal reaches every
inextendible timelike observer, in the sense of [HORIZONS](HORIZONS.md#proofs).

Threads and registers may move freely on timelike paths. They can stay
at constant spatial coordinates outside a bounded interval. No date,
trajectory or event is identified between runs. We ask which read values
are possible. By [PATTERNS, Lemmas 6–7](PATTERNS.md#proofs), strict
comparisons suffice even to copy the source of each read and the full
landing order at each register, hence final values. With free motion one
can equivalently compare finite orders with comparable events timelike
and incomparable events spacelike. Perturb unused light contacts away
and join successive events of each chain by timelike paths.

This also gives equality for the [finite knowledge experiments](KNOWLEDGE.md#one-apparatus-for-all-plays)
with freely chosen lines, fresh registers and schedules. The information
partitions have to agree across all allowed choices of the written bits.
Prescribing laboratories and dates would change the problem.

## Waiting for almost the same conditions

Suppose that for every bounded time interval, translates $k_{t+s}$ of
a second history approximate $h_t$ uniformly as tensors on that interval.
Then every finite strict order of $h$ occurs in $k$. In fact the **same
spatial points and time differences** work for that order. This applies
also to strict patterns on prescribed vertical lines, keeping the sites.

To see this, put all marked events in the interval. A causal path between
two of them stays in it since time increases. For a strict reach, keep
a piecewise smooth timelike path with a positive margin on its finitely
many closed pieces. For a miss, suppose a subsequence admits causal
paths between the fixed events. They have a common speed bound and a
subsequence converges uniformly. The limit is causal. Indeed, near any
point of the limit curve use a coordinate chart and freeze the spatial
metric at that point. Over short intervals all sufficiently late curves
have speed at most $1+\epsilon$ in this frozen metric. Pass the bound
on displacements to the limit and let $\epsilon$ go to zero at points
of differentiability. This contradicts the miss. Finitely many strict
signs therefore survive together. Compare [CLOSURE](CLOSURE.md#comparing-worlds)
for the analogous statement about arrivals.

### Two oscillations

Take a circle coordinate $x$ of period $2\pi$ and the unit round metric
$d\Omega^2$ on $S^2$. Set

$$
\begin{split}
g_\theta&=-dt^2+a_\theta(t)^2\,dx^2+d\Omega^2,\\
a_\theta(t)&=1+\frac{2}{43}\big(b(2t)+b(2\sqrt2\,t+\theta)\big),\\
b(u)&=\cos u+\tfrac14\cos(2u).
\end{split}
$$

The circle oscillates while the sphere stays fixed.
$38/43\le a_\theta\le48/43$. All geodesics extend for all affine time.
The sphere speed and $a_\theta^2\dot x$ are constant along a geodesic.
Constancy of its squared norm then bounds $\dot t$ too, so on each
finite affine interval the geodesic and its velocity stay in a compact set.

Translating by $\pi n$ fixes the first oscillation and adds
$2\pi\sqrt2\,n$ to the second phase. These phases are dense modulo
$2\pi$ by irrationality. Approximations work uniformly even on the
whole real axis, with every fixed number of derivatives. **All phases
admit exactly the same finite orders.** For $0$ and $\pi$ take
$p+q\sqrt2=(3+2\sqrt2)^j$. Then $p$ is odd, $q$ even, and translating
by $\pi q/2$ misses a half-turn by only $\pi/(p+q\sqrt2)$ in either
direction.

### An exact difference

Write $a=a_\theta$. The two surface factors have Gaussian curvatures
$K=a''/a$ and $1$ (positive on the sphere). In a product orthonormal
frame the Ricci tensor is $\operatorname{diag}(-K,K,1,1)$ and the
scalar curvature is $2(K+1)$. Subtract the traces from the curvature
operator on two-planes. The Weyl operator is diagonal with entries
$(K+1)/3$ on the two factor bivectors and $-(K+1)/6$ on the four mixed
bivectors. Thus it vanishes precisely when $a+a''=0$.

Let $(u,h)$ range over $(2t,4)$ and $(2\sqrt2\,t+\theta,8)$. Direct
differentiation gives

$$
a+a''=\frac{2}{43}\sum_{(u,h)}
   \big[(h-1)(1-\cos u)+(h-\tfrac14)(1-\cos 2u)\big].
$$

Every coefficient is positive. For phase zero this vanishes at $t=0$.
For phase $\pi$ it never vanishes, since that would require
$t=\pi n$ and $\sqrt2\,n+\tfrac12$ integral. The infimum is still zero.
Vanishing of the Weyl tensor at a point is conformally invariant. By the
[chronology theorem of Hawking, King, McCarthy and Malament](https://doi.org/10.1007/s41114-019-0019-x)
(see Theorem 4.63 of Minguzzi's survey), the two entire chronological
orders cannot be isomorphic. This test concerns a zero at a point.
Both worlds have tides in every open region.

The second harmonic makes an additional bound easy. Since
$\cos u+\cos 2u=2(\cos u+1/4)^2-9/8$,

$$
a-a''=1+\frac{2}{43}\sum_{(u,h)}[b(u)+h(\cos u+\cos 2u)]
\ \ge\ 1-\frac{2}{43}\left(\frac52+12\frac98\right)=\frac{11}{43}.
$$

Thus $-1\le K<1$. In the same orthonormal frame the Einstein tensor
has covariant components $\operatorname{diag}(1,-1,-K,-K)$. The energy
density bounds every absolute principal pressure, which is the
[dominant energy condition for this diagonal form](https://arxiv.org/pdf/1810.02487#page=15)
in the convention $8\pi G=1$.

### How many phases are genuinely different?

There are continuum many conformal classes. Here is a way of checking
that the example does not depend on attaining a special value. Allow
even reversal of time. A conformal diffeomorphism between phases
$\theta,\phi$ exists exactly when

$$
 \theta\equiv \pm(\phi+2\pi\sqrt2\, n)\pmod{2\pi}
 \quad\text{for some integer } n .
$$

Where the Weyl tensor is nonzero, its two-dimensional eigenspace on
bivectors picks out the two factors. Only the two coordinate lines in
this eigenspace consist of simple bivectors, since the exterior square
of a linear combination vanishes just when the product of its coefficients
does. Their planes have different signatures. A conformal map respects
the eigenspaces (the operator scales by a scalar), simplicity and
signature. Thus it preserves both plane fields, everywhere by continuity.
Since the factors are connected it splits into two maps. The square of
the conformal factor then depends only on the first variable and only on
the second, so is constant. The unit spheres force it to be one by area.

On the first factor the isometry preserves $K$. This nonconstant analytic
function of $t$ has nonzero derivative on a dense open set. There the
isometry preserves the tangent lines to the level circles, hence also
their orthogonals. This extends everywhere. It therefore takes $t$ to
$\pm t+s$, and equality of the circle lengths gives
$a_\theta(t)=a_\phi(\pm t+s)$. Comparing the distinct frequencies
$2,4,2\sqrt2,4\sqrt2$ gives $s=\pi n$ and the stated condition.
Conversely the indicated change of time works. Each class contains only
countably many phases, even though those phases are dense.

## Letting larger experiments run later

**Theorem.** Fix any smooth Riemannian metric $H$ on a connected closed
manifold $X$ of dimension $d\ge3$. For every $\epsilon>0$ there is a
single smooth, geodesically complete $-dt^2+h_t$ with $0<h_t\le H$,
admitting every finite order arbitrarily late. We can require all of
the following together.

1. The set of times when $h_t\ne H$ has length less than $\epsilon$.
   Each spatial point is changed in at most one bounded interval.
2. At every time, the distances of $h_t$ differ from those of $H$ by
   at most $\epsilon$, uniformly over all pairs of points.
3. For a signal sent at time $t$ at $x$ to the vertical observer at $y$,
   the first arrival time $A$ satisfies
   $0\le d_H(x,y)-(A-t)<\epsilon$. Both errors tend uniformly to zero as
   $|t|\to\infty$.

These are **additive** bounds. There is no uniform small relative
error or derivative bound.

**Proof.** Pick disjoint $H$-balls $B_n$ of radii $r_n\to0$ with
$2r_n<\epsilon$. The [local construction in ONEPOINT](ONEPOINT.md#copying-a-table-inside-a-ball)
gives $H_n=\lambda_n^2 H$, with $0<\lambda_n\le1$ and $\lambda_n=1$
outside $B_n$, such that ordinary time over $H_n$ admits every order
on at most $n$ events. Moreover the required time span can be made
arbitrarily short.

Indeed the table has one site for each subset of $n$ labels. Its
distances approximate $s n|A\mathbin{\triangle} B|$ to within $s/2$,
for an arbitrarily small scale $s>0$. Mark site $A$ at time
$s(n+1)|A|$. Strict inclusion is exactly strict precedence and
incomparability is spacelike. Map each element of a poset to its
principal downset. The whole table takes time $s n(n+1)$.

Choose positive-time intervals $I_n$ in order, of total length less
than $\epsilon$, with gaps longer than $D$. Use a smooth cutoff
$0\le\chi_n\le1$ supported inside $I_n$ and equal to one on its middle
third. Put

$$
 h_t=H+\sum_{n\ge1}\chi_n(t)(H_n-H).
$$

The sum is locally finite. Choose the table scale to fit the middle
third with room to spare. During that third all of space has metric
$H_n$. No causal path between two marks can leave the third and return.
Thus all the indicated signs hold in the **one** history. Every finite
order occurs in all sufficiently late such intervals.

The bound on distances follows from $H_n\le h_t\le H$ during $I_n$
and $0\le d_H-d_{H_n}\le 2r_n$. To see the last inequality, replace the
part of a shortest path from first entry to last exit of the ball by an
$H$-shortest path, using an endpoint if inside. For the actual signal,
$A-t\le d_H(x,y)<D$, so the time interval of travel meets at most one
$I_n$. Throughout the trip $h_t\ge H_n$ if it meets $I_n$, giving
$A-t\ge d_{H_n}(x,y)$. If it meets none the delay is unchanged.

### Completeness

Long gaps keep affine time from running out. We can lengthen them
after fixing the shapes of the changes. Set

$$
 B(t)=\tfrac12\sup_{x,\,w\ne0}
 \frac{|(\partial_t h_t)_x(w,w)|}{(h_t)_x(w,w)},\qquad
 L_n=\sum_{j\le n}\int_{I_j} B(t)\,dt .
$$

Each $L_n$ is finite and independent of the gaps. Make the static gap
after $I_n$ longer than $D+\exp L_n$.

For a nonconstant geodesic with affine parameter $\tau$, let
$T=dt/d\tau$, $c=g(\dot\gamma,\dot\gamma)$ and
$E=(T^2+|c|)^{1/2}$. The time equation is
$\dot T=-\tfrac12(\partial_t h_t)(\dot x,\dot x)$, so
$|\dot T|\le B(t)E^2$. On every stretch where $T\ne0$,

$$
 \left|\frac{d\log E}{dt}\right|\le B(t).
$$

At a turning point $E=\sqrt{|c|}$. Consequently before first crossing
the far end of the $n$-th gap, for $n$ beyond the starting time,
$E\le E_{\rm start}\exp L_n$. Integrate on the monotone stretch from
the start or the most recent zero of $T$. There is no contribution for
$t<0$. The speed bound makes crossing each successive gap cost at least
$1/E_{\rm start}$ in affine time. Escape to $+\infty$ is impossible
in finite affine time, and below zero the time coordinate is affine.
With $t$ bounded the same estimate on a compact slab bounds all velocity
components, so the geodesic extends. This applies in both affine
directions and also to spacelike geodesics. $\square$

### A single reference event brings back dimension

Allow only **one** extra piece of information. In each history fix
one event $z$, at any place and date, once for all experiments. A
test may require an event to be spacelike to $z$. For histories with
$0<h_t\le H$ as above and positive spatial dimension, these finite
tests determine the spatial dimension.

For each $m\ge1$ take the [sphere mesh of WINDINGS](WINDINGS.md#dimension-and-the-cost-of-a-second-route)
for $S^m$ using chord distances. Call its order $P_m$. It fits at
arbitrarily small scale in any smooth spacetime of spatial dimension
at least $m+1$ by the strict flat construction in a chart. It cannot fit
in a sufficiently small causally convex normal neighborhood in spatial
dimension at most $m$. Indeed, the [cell construction of CLOSED](CLOSED.md#the-pattern-of-a-closed-space)
would give a continuous map $S^m\to\mathbb R^m$ separating antipodes,
contrary to Borsuk–Ulam. The proof needs continuous choices of causal
segments in the neighborhood and a spatial projection with timelike
fibers, both available here.

Add a bottom and top to $P_m$. Ask for $k$ copies in sequence, each
entirely before the next, all spacelike to the fixed $z$. This is
possible for every $k$ precisely in spatial dimension at least $m+1$.
In that dimension choose another point on the same slice as $z$.
A sufficiently short vertical segment there is spacelike to $z$.
Place the copies in disjoint successive small diamonds on this segment.
In lower dimension all events are in the **same compact slab**
$[t_z-D,t_z+D]\times X$ for every $k$. Some copy lasts at most $2D/k$.
The uniform speed bound on that slab and the two tips force it to
shrink spatially too. Passing to a subsequence gives a limiting point,
contradicting the local obstruction.

In particular even on a single universal history,
**for each $k$ there is a suitable $z$** differs from **there is a
single $z$ suitable for every $k$**. A uniform upper bound on travel
times holds in both statements. The argument for a fixed $z$ works
also without marking an event if the history is periodic, since one
can shift $z$ into a fixed period. This is a result about marked
orders. The free-placement compiler does not supply a fixed event.

### How common is this?

In the space of **all** smooth families $h_t$ on a fixed $X$ of
dimension at least three, with smooth convergence on compact time
intervals, a residual set admits every finite order arbitrarily late
and arbitrarily early. For one order and one time bound, realizability
beyond the bound is open by the strict comparison argument above.
It is dense because a neighborhood controls only a bounded interval.
Insert a static interval with the required table farther out, joining
smoothly by convex interpolation. Intersect these open dense sets for
the countably many orders, integer bounds and two directions. This
space is Baire, since positivity on each compact slab is open and
positivity everywhere is a countable intersection of such conditions
in the Fréchet space of smooth symmetric tensors.

One can require all signals to arrive as well. Insert intervals of
length bigger than twice a fixed background diameter, on which
$h_t<2H$, arbitrarily far in both directions. These are again countably
many open dense requirements and each interval allows communication
across the whole slice. This residual statement uses a topology that
permits arbitrary changes far away in time. Completeness and the small
errors above belong to the explicit construction.

## Keeping the same events between tests

**Proposition.** In the setting $0<h_t\le H$ above, take two such
histories of the same spatial dimension $d\ge2$ on possibly different
connected closed manifolds. Choose a countable dense set $E$ of events
in the source with no null pairs. If there is **one placement** of $E$
in the target preserving every timelike precedence and every spacelike
pair, the spacetimes are conformally diffeomorphic.

Such an $E$ exists by choosing points successively in a countable basis,
avoiding the finitely many earlier light cone boundaries. Its placement
need not be assumed dense in the target. This extends the countable
part of [RECONSTRUCTION](RECONSTRUCTION.md#one-countable-experiment-would-suffice).

**Proof.** Approach each source event $p$ along an increasing sequence
of samples strictly before it and a decreasing sequence strictly after
it. Their images converge to $F^-(p)\le F^+(p)$. Indeed the image times
are monotone and bounded by comparison with samples on the other side.
On that compact slab the speed bound makes the places Cauchy. Interleaving
subsequences gives independence of the sequences, using closedness of
causality in a globally hyperbolic spacetime. The image of a sample
lies between its two limits.

For $p\ll q$ put two strictly ordered samples between them, giving
$F^+(p)\ll F^-(q)$. For spacelike $p,q$ no choice of limits can be
timelike related, by approximation. They cannot even be causally related.
Otherwise move the earlier source event a little into its past while
keeping the pair spacelike. Its images are then strictly earlier, a
contradiction by the push-up property.

Suppose there is a jump $a=F^-(p)\ne F^+(p)=b$. At each nonjump event
$q$ on a small future null cone of $p$, the common image $z$ satisfies
$a\le b\le z$ and $a\not\ll z$, by approximation from both sides of the
cone. If $a\ll b$ this is impossible. Otherwise, fix a null segment from
$a$ to $b$. Each such $z$ equals $b$ or continues that segment without a
corner, since a corner would give $a\ll z$. So all these images are
comparable. Distinct generators of the small cone are spacelike to one
another in a causally convex normal neighborhood. Hence all but at most
one generator consist of jumps.

Yet there are only countably many jumps. Along each vertical the
open target time intervals of jumps are disjoint. Fix a countable
dense set of spatial points. For every jump select $d+1$ nearby verticals
in this set hit by the small future cone away from the exceptional
generator, in affinely independent spatial directions. The map from
the apex to these $d+1$ arrival times is locally invertible. In a
convex normal chart differentiate the squared interval to each target
vertical at a null contact. The endpoint derivative in the vertical
direction is nonzero, and the apex row is proportional to the initial
null covector. After normalizing the time components, the spatial
parts can be chosen affinely independent by density and $d\ge2$.
Thus for each tuple of verticals and jump times the selected apices
are isolated, hence countable by second countability. This contradicts
the uncountably many jumps forced by any one jump.

The common map $F$ is continuous by squeezing between the approaching
samples. It preserves and reflects chronology. For a null pair it
preserves causal comparability by closedness and excludes strict
precedence by approximation with spacelike pairs. Nor can two distinct
events have the same image, since they have distinct chronological
pasts. Project each image slice onto the target space. Strict spacelike
separation gives an injection, hence a homeomorphism onto the entire
target space by invariance of domain and compactness.

Along a fixed source vertical, image times must go to infinity in
the future. Otherwise the entire image of the slice at $t$, between
the images on that vertical at $t-D$ and $t+D$, is trapped in a time
gap tending to zero on a bounded target slab. The speed bound forces
its spatial diameter to tend to zero, contradicting surjectivity of
the projection. Here choose $D$ strictly larger than the background
diameter as above. The same holds in the past. The bounds apply
uniformly across each slice. Over each target place the graph time
varies continuously with $t$ by compactness and uniqueness of the
source place. It therefore takes every real value. This gives a
chronological isomorphism, hence the asserted conformal map. $\square$

For either pair of three-dimensional examples above all finite parts
of this test can be copied and the whole list cannot. For the sphere
and torus even the spatial projections in the proof are impossible,
since their fundamental groups differ. This is a statement about a
countable order. It does not require interpreting a dense sequence
of operations as a legal program.

## What sampling would add

Sample events independently with a continuous, everywhere positive
probability density relative to spacetime volume. For example, normalize
$e^{-t^2}$ in these histories. Every strict finite order that occurs
has positive probability by openness, and light contacts have probability
zero by the local graph description of causal boundaries and Fubini.
Thus the two analytic examples agree on **which probabilities are
positive**, for any such choices of density. By
[Braun, Theorem 1.5](https://doi.org/10.1088/1361-6382/ae456c)
some finite order must have **different probabilities**. Equality of
all those laws would give a conformal isometry. Compare the
[static result](PRIOR.md#finite-patterns), where the support suffices
to recover the shape.

## Next question and checks

For periodic changes, time translates form a compact family.
[REPETITION](REPETITION.md) gives an argument for recovery of the
conformal geometry in equal spatial dimension at least two, under
a curvature condition at just one source event. In the two-frequency
family it recovers the frequency ratio and describes the phases
exactly. What happens in the remaining periodic cases?

These are unrefereed written arguments. Run `./check.sh changing`.
The [checker](../checks/changing_check.py) computes the Einstein and
Weyl tensors from the metric, verifies the polynomial identities for
both bounds, and checks twelve phase approximants and the finite
Hamming tables through eight labels. The limit, extension and geometric
existence arguments are on paper. No priority claim is intended.
