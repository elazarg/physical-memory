# How much smoothness does reconstruction use?

Pick the three-sphere and the three-torus. Give each any smooth Riemannian
metric. Choose an error, however small, in travel times between **all**
pairs of points on each space.

- Given a budget of $k$ operations, the two metrics can be changed within
  this error, keeping both smooth, so that **every program within budget
  has exactly the same possible results on both spaces**.
- Allow one exceptional point on each space and the budget can be dropped.
  The new distances are geodesic and induce the original topology.
  The metric is smooth Riemannian off that point. Even **at** the point
  the tangent is Euclidean.

Either space can be replaced by **any prescribed connected closed smooth
manifold of dimension at least three**, independently of the other. In
particular one can take the three-sphere and the four-sphere. Both lists
of outcomes are maximal in the respective models below. On a
[surface](SURFACES.md) topology survives even with no smoothness.

The error here is $\sup_{x,y}|d'(x,y)-d(x,y)|$ on the same manifold.
The construction can decrease distances by arbitrarily large *factors*
on tiny scales. It gives no small bound on the change of the metric
tensor. In the first assertion the smooth metrics depend on the budget.
For any fixed two smooth closed spaces that differ in shape, some finite
program distinguishes them by [reconstruction](RECONSTRUCTION.md).

For finite orders with freely chosen events the later
[regularity theorem](REGULARITY.md) keeps the new metric uniformly
close even in $C^{1,\alpha}$ for each prescribed $0<\alpha<1$.
It does not supply the arbitrary finite distance tables used below
for stationary parts. Lipschitz first derivatives suffice to recover
dimension from all finite orders.

The geometric arguments are written proofs, unrefereed. [Lean checks](#checks)
the passage from approximate Hamming tables to orders and read outcomes.

## What the programs observe

Use ordinary time and signal speed one for the chosen distance. All
signals arrive. Positions are freely chosen for each run. We compare
the models separately.

1. **At rest**, each thread and register has one site. The comparison
   class consists of all symmetric metric delays.
2. **Free motion** allows both threads and registers to follow paths slower
   than signals, including piecewise shortest paths extended at rest in
   both time directions. The greatest class allows every finite partial
   order of events, as in [LAWS](LAWS.md#statements).

There are no clock readings or prescribed positions. We preserve the
source of each read (including forwarding and the initial value) and the
full landing order on each register. Hence read values and final values
agree too. The two models need not agree with *each other*.

Say a space copies a finite metric $D$ to error $\eta$ if there are sites
$v_i$ and a scale $s>0$ with

$$
  |d'(v_i,v_j)/s-D_{ij}|<\eta
$$

for all pairs. Scaling issue times by the same $s$ keeps strict
comparisons true for sufficiently accurate copies.

### One table for every order up to a given size

For $n\ge1$ take all subsets of $\{1,\ldots,n\}$. Use scaled Hamming
distance and the following event times.

$$
 D(A,B)=n|A\mathbin{\triangle}B|,\qquad t(A)=(n+1)|A|.
$$

The event at $A$ reaches the event at $B$ strictly before it occurs
exactly when $A\subsetneq B$. For strict inclusion the margin is
$|B|-|A|\ge1$. For incomparable sets, writing $h=\big||A|-|B|\big|$,
the distance is at least $n(h+2)$ and the time difference in absolute
value is $(n+1)h$. This leaves at least one unit the other way.
Thus errors below $1/2$ suffice. Every order on at most $n$ elements
embeds by sending each element to the set of elements below **or equal**
to it. The same table and times work for all the orders.

Take $n=2k$ for $k\ge1$. By [PATTERNS, Lemmas 6–7](PATTERNS.md#proofs),
make all comparisons strict and put a separator between consecutive
landing or view times on each register. With $b$ active registers and
$m\le k$ operations this uses $m+(m-b)$ events. Complete the witnessing
pattern to a finite order by taking all strict precedences, including
the chains. Transitivity follows from the relay inequality. The desired
misses are absent from this order. In a copy, join successive events
of each chain by shortest paths at speed less than one. The strict
signs enforce all the original comparisons. This proves the free motion assertion once we can copy
one finite table. For a smaller table tailored to a single order see
[UNIVERSAL](UNIVERSAL.md#from-distances-to-every-order).

### One finite table at rest

An execution uses at most $2k$ sites. As above, delay reads a little,
then perturb issue times to make all marks distinct on each register.
There are only finitely many lists of comparisons up to renaming the
threads and registers. They specify thread orders, operation kinds and
registers, and the orders of the marks. No bound on the alphabet of
values is needed. Keep one witness for each realizable list, identifying
coincident sites. Take their disjoint union at a common cross-distance
greater than all the diameters. This is one finite metric. The minimum
of the finitely many positive gaps gives a common accuracy requirement.

There is even an explicit, very wasteful alternative. Put
$M=\binom{2k}{2}+k$ and $H=M!\,2^M$. One can use the entire integer
grid $\{0,\ldots,H\}^{2k}$ in the maximum norm with copy error below
$1/4$. To see this, take the off-diagonal distances between distinct
sites and the issue times as at most $M$ variables. Translate times to
be nonnegative. Impose the weak triangle inequalities, and demand gaps
at least one for positive distances, successive issues on each thread
and successive marks at each register. These constraints are feasible
by scaling. Their integer coefficients have magnitude at most two,
with right sides zero or one.

Minimizing the sum of the nonnegative variables gives a compact
minimizing face, hence a vertex. At a vertex choose a full rank set of
tight rows. Cramer's rule and multiplication by the absolute determinant
give integers at most $H$, with gaps still at least one. Map each site
to its distances from all sites, padding with zeros. The triangle
inequality and the coordinate of the site itself give an isometry into
the grid. Each comparison of two marks changes by less than $1/2$ in
rescaled units. This proves the claim.

Combine the two tables by the same disjoint union trick. This handles
both models with a single change of metric.

## Copying a table inside a ball

Let $d_0$ be the distance of a smooth metric $g$. Fix an arbitrarily small
open $d_0$-ball $B$ of radius $r$, a finite metric $D$ and $\eta>0$.
There is a smooth positive function $\lambda\le1$, equal to one outside
a compact subset of $B$, such that $g'=\lambda^2g$ copies $D$ inside
$B$ to error $\eta$. We may assume at least two sites.

Draw the complete graph in a coordinate box in $B$. In three coordinates
use points on a scaled arc of $(u,u^2,u^3)$ and straight segments between
them. No four of the points are coplanar and no three collinear. Thus
edges meet only at common ends.

For each label $a$ make a smooth function $F_a$ supported in $B$ with
value $D_{ai}$ at vertex $v_i$. On an edge $ij$ with $g$-arclength
parameter $u$ use

$$
 F_a(u)=(1-h(u))D_{ai}+h(u)D_{aj},
$$

where $h$ increases smoothly from zero to one, constant near both ends,
and is the same for every $a$ on this edge. Give $F_a$ zero transverse
derivative there. Indeed, use constants on small vertex neighborhoods
and extend the edge functions by normal projection in thin tubes away
from the vertices. Tubes can be disjoint and meet the vertex neighborhoods
only in the constant parts. Multiply by a smooth cutoff equal to one
near the graph and supported in this union.

The continuous function $L=\max_a|dF_a|_g$ equals $D_{ij}h'(u)$ on that
edge by the triangle inequality, with equality attained at $a=i$.
Choose $s>0$ so small that $sL\le1/2$ everywhere. Choose $\delta>0$
less than $1/4$ with $\delta$ times the longest edge length less than
$s\eta$. Take $\lambda\ge sL$ everywhere and $\lambda\le sL+\delta$
on the graph. For example, approximate $sL$ smoothly within $\delta/3$,
add $\delta/2$ and blend with one outside a neighborhood of the graph
by a cutoff supported in $B$.

Every path from $v_i$ to $v_j$ costs at least the change of $sF_i$,
even if it leaves the ball. The edge itself gives the other bound,

$$
 sD_{ij}\le d'(v_i,v_j)\le sD_{ij}+\delta\,\mathrm{length}_g(ij)
 < s(D_{ij}+\eta).
$$

These bounds still hold after changes in disjoint balls, since every
$F_a$ vanishes there. For any two points $0\le d_0-d'\le 2r$.
In a new shortest path replace everything from first entry to last
exit by an old shortest path between those points, using an endpoint
if it is inside. This costs at most $2r$ extra, however many times
the path crossed the boundary. The same estimate works when earlier
changes in disjoint balls have only shortened distances. This proves
the assertion for a fixed budget.

In fact for each budget the smooth distances admitting the required
approximate table form a relatively **open dense** set in the uniform
distance on smooth distances. Openness follows by keeping the sites
and scale fixed in finitely many strict inequalities. Their intersection
over all budgets is empty by [CLOSED](CLOSED.md#the-pattern-of-a-closed-space).
This contrasts with [the Baire argument for length distances](GENERIC.md).

## One exceptional point

Choose a point $p$ and a short unit speed radial geodesic from it.
Use centers at distances $R_j=2^{-j}R_*$ on this radius, $j\ge1$,
inside a normal ball. Use disjoint balls with radii

$$
 0<\rho_j\le R_j 2^{-j^2-10}.
$$

Take $R_*$ small enough for $2\sum_j\rho_j$ to be below the requested
error. List all finite positive integer metrics, each infinitely often.
Copy the $j$-th one in ball $j$ to error $1/j$.

The finite stage distances $d_j$ decrease uniformly to a pseudometric
$d_\infty$, with remaining error at most $2\sum_{i>j}\rho_i$. For
$x\ne p$ choose a small closed neighborhood avoiding $p$ and the other
endpoint $y$. Only finitely many modifications meet it. Escaping it
costs a positive amount uniformly in $j$, so $d_\infty(x,y)>0$. This
handles every distinct pair. Since $d_\infty\le d_0$, compactness gives
the original topology. A convergent subsequence of finite stage
midpoints gives a midpoint in the limit. Bisection and completeness
give a shortest path.

Locally off $p$ the tensor stabilizes and the same escape bound excludes
outside shortcuts between sufficiently close points. In fact this
metric space is the completion of the punctured Riemannian manifold.
For endpoints off $p$, lengths of paths avoiding $p$ bound the limit
distance from above. Conversely, on a finite stage shortest path
replace the part from first to last contact with a small normal sphere
about $p$ by an arc of that sphere. Choose radii in the gaps between
the modified balls. The arc costs $O(r)$ for sphere radius $r$, and
the final metric can only further shorten the remaining path. Pass
to the limit in the stage and then let $r$ decrease to zero.

Every copied table retains its two bounds in the limit. For a real
finite metric $D$, rounding $mD$ up entrywise gives an integer metric by
subadditivity of the ceiling. Divide a copy by the extra factor $m$.
This gives arbitrarily accurate copies in **every neighborhood of $p$**.
The two reductions above now work for every budget on this one space.

### What remains visible at the exceptional point

For $x,y\in B_0(p,r)$ the stage using just centers with $R_j>8r$
has distance $d_0(x,y)$. It is unchanged on $B_0(p,4r)$ and leaving
this larger ball costs at least $3r$, while the old distance is at
most $2r$. Consequently for every fixed positive integer $N$,

$$
 0\le \sup_{x,y\in B_0(p,r)}(d_0(x,y)-d_\infty(x,y))
 \le 2\sum_{R_j\le 8r}\rho_j=o(r^N).
$$

The last bound follows by summing the tail starting at the first
eligible index. On the old sphere of radius $2r$ the new distance
from $p$ exceeds $r$ for small $r$. A shortest path therefore puts the
new $r$-ball inside the old $2r$-ball. Rescaling by $1/r$ in normal
coordinates gives the ordinary Euclidean tangent at every sequence
of scales. The estimate compares **distances** with the original
distances. It says nothing about derivatives of the tensor.

In fact no continuous positive definite extension exists. Every
neighborhood contains arbitrarily large finite sets whose largest
distance is less than twice their smallest, by copying equilateral
tables. A continuous positive definite metric would be locally
bi-Lipschitz to Euclidean distance, giving a uniform packing bound.
Thus even a Euclidean tangent at every point does not rescue
reconstruction.

## Context

[UNIVERSAL](UNIVERSAL.md) uses a complete hyperbolic surface with
infinitely many handles. Here the manifold is closed and fixed before
the table is chosen. [GENERIC](GENERIC.md) treats the different
question of density among all compatible length metrics.

There is a substantial approximation literature. In particular see
[Ferry and Okun (1995)](https://doi.org/10.1090/S0002-9939-1995-1246524-7)
and the formulation in [Theorem 2.36](https://arxiv.org/pdf/2507.17557#page=11)
on Gromov–Hausdorff approximation under a cell-like map. We make no
priority claim for approximation by graph constructions. The proof
here supplies the local support and the bounds on **specified pairs**
used in the program arguments without invoking an approximation theorem.

## Checks

[Hamming.lean](../PhysicalMemory/Hamming.lean) proves two statements
audited in [Notes.lean](../Notes.lean). `hamming_orders` handles orders
of at most $n$ events using one approximate table. `hamming_outcomes`
assumes shortest paths and copies for every $n$. It transfers **read
values** from any source world to freely moving parts. The operation
count, the stronger preservation of landing orders, the argument at
rest and the constructions of distances remain written proofs.

Run `./check.sh universal rough`. The former tests the separate
order construction in UNIVERSAL. The latter checks inclusion margins,
the embedding by predecessors, distance coordinates and replay for small
integer tables, and the [surface tests](SURFACES.md#checks). These computations
do not verify the geometric or limiting arguments.
