# Programs see surface topology without smoothness

Let $X,Y$ be connected closed surfaces, each with **any geodesic distance
inducing its topology**. Use ordinary time. Signals always arrive.
Positions are freely chosen. Compare either parts at rest on both
surfaces or freely moving threads and registers on both. In fact the
tests below give the same answer with any choice of which parts may move,
provided staying at rest is allowed.

**Theorem.** If the same read outcomes are possible on the two surfaces
for every program, the surfaces are homeomorphic. It suffices to use bits
written once, with a separate writer per bit. Final values and landing
orders need never be queried. The same tests distinguish a closed
surface from any connected closed manifold of dimension at least three
with a compatible length distance.

This recovers topology, without claiming that homeomorphic surfaces
give the same results. Even smooth metrics on the same surface can be
[distinguished](RECONSTRUCTION.md). The analogue for topology in
dimension three [fails with just one exceptional point](ONEPOINT.md).
It also [fails for smooth changing spaces](CHANGING.md). The
[surface result survives](#when-the-surface-changes-with-time) even
when a smooth metric changes with time and signals can be lost.

## A program for a graph

For a finite simple graph $H$ on $n$ vertices, write 1 once to each of
$n$ initially zero bits. For every singleton and every edge take a fresh
reader. Have it read the bits of that set first, in any fixed order,
then all the remaining bits. Ask for ones followed by zeros. This costs
$n+n(n+|E(H)|)$ operations. Call $H$ successful if these reads are
possible.

Let $x_i$ and $t_i$ be the position and time of the **landing** on bit
$i$. Set $f_i(x)=t_i+d(x_i,x)$. Success is equivalent to the existence
of these sites and times such that, for each requested set $S$, some $x$
satisfies

$$
 f_i(x)<f_j(x)\qquad(i\in S,\ j\notin S).
$$

Indeed, use the reader's position at its last read of a one. All earlier
ones are still visible there, since the reader is slower than signals.
A bit missed later cannot yet be visible. Conversely, place each writer
at its bit and issue at $t_i$. Each reader can stay at its witness
position and perform its reads inside the strict gap, using an unbounded
upper interval if all bits were requested.

**Graph criterion.** $G$ embeds in $X$ if and only if it is a minor of
some successful $H$. A minor allows edge contraction and deletion of
edges and vertices. The extra vertices let the test adjust to the
metric. We do not assume that one fixed sampling of a drawing works
for all metrics.

## From reads to a drawing

Suppose $H$ is successful. Let $C_i$ be the open set where $i$ alone is
first. It is nonempty by the singleton test. Along a shortest path from
a point of $C_i$ to $x_i$, $f_i$ drops by the distance traveled and no
other $f_j$ drops faster. Hence $C_i$ contains $x_i$ and is path connected.

For an edge $ij$ use the open set

$$
 U_{ij}=\{x:\min(f_i(x),f_j(x))<f_a(x)\text{ for every }a\ne i,j\}.
$$

From the pair witness follow shortest paths towards $x_i$ and $x_j$.
Each stays in $U_{ij}$ by the same argument. Together they give a path
in $U_{ij}$ joining the two sites. Sets for disjoint edges are disjoint.
For distinct edges meeting at $i$ their open sets intersect only in
$C_i$. In particular this argument allows ties lasting a whole segment.
It needs no regularity of the boundary of a nearest-site region.

Triangulate the surface. Replace these finitely many paths by piecewise
linear paths in their respective open sets with endpoints fixed. One
can do this by subdividing into short pieces in coordinate disks and
perturbing in the open sets so that there are only finitely many
intersections. Erase loops. Inside each $C_i$ join all intersections
of edges incident at $i$, and the point $x_i$, by finitely many
piecewise linear arcs. This gives pairwise disjoint connected graphs
$B_i$. An edge path meets no $B_a$ other than those at its ends.
Retain the part up to its first meeting with $B_j$ starting at its
last previous meeting with $B_i$. The interiors of the retained paths
are disjoint since all original crossings are already in the $B_i$.
Subdivide at attachments, retain a spanning tree in each $B_i$ and
contract it. This draws $H$ on the surface. Further minors embed too,
since a drawn edge with distinct ends can be contracted in a disk.

## From a drawing to reads

This direction only uses the drawing and shortest paths. It works
in any geodesic metric space. Embed $G$ in $X$. In the abstract graph
give each edge length one. Keep distinct components at a fixed distance
larger than all component diameters and one. Write $z(q)$ for the drawing of point $q$. By
compactness choose $a>0$ so that two image points less than $6a$ apart
come from points less than $1/20$ apart in the abstract graph.

Take a finite $a$-net of sites on the image, including all the vertices.
Trace each drawn edge by a piecewise shortest path within $a$ of the
drawing at each parameter, keeping its ends fixed. A fine partition
works by uniform continuity. These traces are rectifiable, even if the
original drawing was not. Give the sites offsets $|t_i|<a$ so small
that each site wins strictly at itself.

We may also arrange that **no three arrival times tie anywhere on the
traces**. For distinct $i,j,k$ a triple tie forces $(t_j-t_i,t_k-t_i)$
to be a value of

$$
 x\longmapsto (d(x_i,x)-d(x_j,x),\ d(x_i,x)-d(x_k,x)).
$$

Along a trace parametrized by arclength this map is Lipschitz. Its
image has area zero, by covering an interval by $O(1/h)$ intervals
of length $h$ and their images by disks of radius $O(h)$. The linear
map from offsets to the two differences is onto, so this excludes only
a null set of offsets. There are finitely many triples and traces.

Make $H$ on the sites, joining two when they tie for first somewhere
on a trace. These ties and the sites themselves give all requested
witnesses, so $H$ is successful. Two observations recover $G$.

1. **Localization.** At a trace point corresponding to $q$ some net
   site is within $2a$. Any winner is then within $4a$ of the trace
   point and within $5a$ of $z(q)$. Its label in the abstract graph
   lies less than $1/20$ from $q$.
2. **Connectivity.** The set of labels winning anywhere along a closed
   subinterval induces a connected subgraph of $H$. The times at
   which each label wins form closed sets covering the interval.
   Their intersection graph is connected, and every intersection of
   different labels supplies an edge. This works even with infinitely
   many changes of winner.

At each vertex take its own label and the winners on the first third
of each incident trace measured from that vertex. These form a connected
branch set, and different vertices give disjoint sets. On the middle
third of each trace the winners form a connected set meeting both end
sets. Different middle thirds have disjoint label sets, and they avoid
nonincident vertex sets. Indeed the corresponding disjoint portions of
the unit graph are separated by at least $1/3$, more than twice the
localization error. Trim connecting paths between the two end sets
as above. This gives $G$ as a minor of $H$, including any isolated
vertices. The graph criterion follows.

## Why the graphs determine the surface

Here is a way to keep track of orientability even when two Euler
characteristics agree. Barycentrically subdivide a finite simplicial
triangulation of $X$ and take its graph $G$. Every three-cycle is a
face, since three pairwise comparable simplices form a chain. Every
vertex has degree at least three.

If $G$ embeds in $Y$, take a small regular neighborhood of the drawing.
It retracts onto $G$. With $V$ vertices and $E$ edges, its boundary
walks have total length $2E$ and each has length at least three
(no loops, parallel edges or turns back at a leaf). Every complementary
piece has Euler characteristic at most its number of boundary circles,
with equality only for a disk. Gluing along circles gives

$$
 \chi(Y)\le V-E+2E/3=\chi(X).
$$

In equality the drawing has triangular disk faces throughout. The same
triangle cannot occur on both sides, since at each vertex the two edges
of that triangle would have to be consecutive on both sides, forcing
degree two. Thus all $2E/3$ triangles of the original subdivision
are used exactly once. Matching the graph and extending across these
disks gives a homeomorphism.

Equality of the successful graph lists gives embeddings in both
directions by the criterion, hence equality of Euler characteristics
and the conclusion. More precisely, a *single finite successful test*
on $X$ separates it from every nonhomeomorphic surface $Y$ with
$\chi(Y)\ge\chi(X)$. Choose $H$ for the subdivided triangulation
above. Its size can depend on the metric of $X$.

### Distinguishing a surface from higher dimensions

Given a closed surface $Y$, choose a closed orientable surface of genus
$g$ large enough that $2-2g<\chi(Y)$. The subdivided graph $G$ above
for that surface cannot embed in $Y$ by the Euler bound. It embeds
in any coordinate box of dimension at least three, by the
[moment curve construction](ONEPOINT.md#copying-a-table-inside-a-ball).
For any compatible length distance on a closed manifold of that dimension
the drawing therefore supplies a successful $H$ containing $G$ as a
minor. Its bit program fails on $Y$ with **every** compatible length
distance. The graph $H$ can depend on the higher-dimensional metric.

The topological inputs here are the standard triangulation and
regular neighborhood facts for surfaces. See
[Colin de Verdière's notes on embedded graphs](https://monge.univ-eiffel.fr/~colinde/cours/all-algo-embedded-graphs.pdf).

## When the surface changes with time

**Theorem.** Let spacetime be smooth, connected and globally hyperbolic
with a compact Cauchy surface $X$. Allow freely moving threads and
registers on inextendible timelike curves. Signals may never arrive.
If $\dim X=2$, the same one-write programs determine the homeomorphism
type of $X$, including among spacetimes of other positive spatial
dimensions. No common clock, marked event or bound on travel times is
needed.

By [Bernal and Sánchez, Theorem 1.1](https://arxiv.org/pdf/gr-qc/0401112#page=2),
after a conformal change we can write the metric as $-dt^2+h_t$ on
$\mathbb R\times X$. The verticals are timelike. Here are the two
changes in the graph criterion.

**From reads to a drawing.** Every write has a landing event $p_i$,
since its own singleton reader saw it. Let $f_i(x)$ be the first
time $p_i$ can signal the vertical at $x$, allowing $+\infty$.
These functions are continuous into the extended reals. A bounded
subsequence of arrivals gives a reach at the limit by closedness of
causality. Every time strictly after a finite arrival gives a timelike
reach, which persists nearby. As above, at the last read of a one,
all requested signals have arrived and all excluded ones are absent.
Thus all requested $f_i$ are finite there and strictly below every
excluded one.

Use the same open sets $C_i$ and $U_{ij}$, requiring the winning time
to be finite. Trace a first-arriving causal path from $p_i$ to the
vertical over a singleton witness, backwards in spatial projection.
Every point on the path is reached by $i$. If anyone else could reach
that point by then, they could follow the rest of the path and tie or
win at the witness. Thus the projection stays in $C_i$. For a pair
witness follow both paths. No outside label can reach either path by
the time of passage, so their projections join the sites in $U_{ij}$.
The disjointness and contraction argument above draws the successful
graph. It works on a circle as well, where every minor has degree at
most two.

**From a drawing to reads.** Use a piecewise smooth drawing $z$ and
the fixed auxiliary distance $d_0$ of $h_0$. Such drawings suffice
for the triangulation graphs and the higher-dimensional examples.
Give each abstract edge length one as above. On a small compact slab
about zero,
$$
 \tfrac14 h_0\le h_t\le 4h_0 .
$$
Take a fine $a$-net on the drawing, including its vertices. Use
vertical writers and registers at those sites, with write times
$|t_i|<a$ so close to zero that each site wins at itself. Every
drawing point is reached by time $3a$, by walking a shortest $h_0$
route at speed $1/2$. Every first arrival started within $8a$ in
$d_0$, since its speed is at most two. Take $a$ small enough that
this implies the same $1/20$ localization in the abstract graph as
above. All these paths are in the slab. By compactness we can take $a$
so small that each winning path lies in a causally convex normal
neighborhood of its reception event.

Offsets can again avoid all triple ties **for first** along the
drawing. A tie at $(T,z(u))$ with three labels gives three short
null segments to that event. No segment is constant since a site
wins strictly at itself. For each source vertical, the emission
time for a short null segment is a smooth function of the receiving
event locally, by the implicit function theorem on the signed squared
interval. Its derivative in emission time is a nonzero null covector
evaluated on a timelike tangent. Hence the three offsets at such a
tie lie in the image of a locally smooth map of only two variables
$(T,u)$, on each smooth piece. Countably many such charts suffice.
These images have three-dimensional measure zero, so the forbidden
offsets in the full box have measure zero too.

The first-place ties now give a successful graph. Perform each
reader's reads on a vertical in its strict gap. The connectivity and
minor construction above still applies, since the sets of winners
along a trace are closed. The Euler characteristic and equality
arguments then distinguish the surfaces. Any space of dimension at
least three can supply drawings excluded by the given surface, and
the surface can supply a vertex of degree three, excluded on a circle.
This proves the theorem.

## Checks

For a concrete example choose the distance **after** subdividing.
Give every triangle of the subdivision the Euclidean equilateral metric
of side $8n$, where $n$ is the number of vertices. Glue the triangles
along their edges and take the induced length distance. The graph of
the subdivision itself succeeds, with no extra sites.

Put writers and bits at the vertices and issue all writes at time zero.
Use the vertex for each singleton and the edge midpoint for each pair.
Requested bits are within $0$ or $4n$ respectively. Every other vertex
is at least one altitude $4\sqrt3\,n>6n$ away, even across face interiors.
Indeed its barycentric coordinate is zero at the reader, one at the
vertex, and has slope at most the reciprocal altitude on every face
(take it zero on nonincident faces). Sum along piecewise straight paths
and take the infimum. A simple edge path from a nearest endpoint gives
the crude upper bound $8n^2$. Issue the $n$ reads one unit apart,
starting at $1$ or $4n+1$ respectively.

`./check.sh rough` verifies the face and edge counts and replays the
readers for the whole range of distances just proved.

| Starting triangulation | Euler characteristic | Orientable | Sites after subdivision | Operations |
|---|---:|---|---:|---:|
| Tetrahedral sphere | 2 | yes | 14 | 714 |
| Torus | 0 | yes | 96 | 36,960 |
| Klein bottle | 0 | no | 96 | 36,960 |

The check orients the flags by increasing simplex dimension. Since
adjacent flags then induce the same orientation on their common edge,
a coherent orientation exists exactly when the dual graph is bipartite.
The last two examples have identical counts but opposite answers to
this test. By the equality argument each program fails on the other's
surface for **every** compatible length distance. The counts are upper
bounds. The geometric arguments are written proofs, unrefereed and
not checked in Lean.
