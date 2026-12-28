# Every finite experiment in every open set

Fix a connected closed smooth manifold $M$ of dimension at least three.
Consider **all length distances inducing its topology**, with the
uniform distance between distance functions. A length distance is the
infimum of lengths of paths between the endpoints. On a compact space
this is equivalent to existence of shortest paths.

**Theorem.** For a residual set of these distances, every nonempty open
set contains arbitrarily accurate copies, up to scale, of every finite
metric. Consequently all these spaces agree on every program, separately
[at rest and with free motion](ONEPOINT.md#what-the-programs-observe).
They can be on manifolds of different topology or dimension.

Here residual means containing a countable intersection of dense open
sets. The ambient space matters. Among **smooth Riemannian** distances
on a closed manifold there is [no such example](CLOSED.md#the-pattern-of-a-closed-space).
[ONEPOINT](ONEPOINT.md) gives a different construction, retaining
smoothness except at one point. No approximation theorem for smooth
metrics is needed for the residual statement.

## Changing an arbitrary length distance locally

Let $d$ be a compatible length distance. In the requested open set choose
a coordinate box $U$ of $d$-diameter below a given tolerance. We will
copy a finite metric $D$ to prescribed error $\eta$ there. Assume at
least two labels. The idea is to charge less for travel in $U$, while
charging at least for changes in a vector of distances.

### Drawing paths with room for a change of value

Draw a complete graph inside $U$ as in [the ball construction](ONEPOINT.md#copying-a-table-inside-a-ball).
The drawn edges could have infinite $d$-length. Approximate each by
finitely many $d$-shortest segments, joining successive points of a
fine partition that includes the third points. Keep the endpoints
$v_i$ fixed. By compactness and uniform continuity we may ensure that

- the first and last thirds of each path are disjoint,
- each middle third misses every other path, and
- intersections between different paths are confined to the outer
  thirds at a common endpoint.

Indeed every pair of compact portions required to be disjoint in this
list was already disjoint before approximation. Self-intersections
inside a portion are harmless.

For each edge we need one subsegment where we can interpolate without
touching any of the rest of the path. Form the finite intersection
graph of its first third, the individual shortest segments of its middle
third and its last third, all regarded as compact sets. Take a shortest
chain in this graph from the first third to the last. Nonconsecutive
sets of the chain are disjoint. Choose any internal member, necessarily
a shortest segment. The union of the preceding members and the union
of the following members are disjoint. Orient the chosen segment so
it meets the former before some meeting with the latter. Trim it from
its last meeting with the former before that latter meeting, to its
first subsequent meeting with the latter. Its interior misses both.
Join its ends to $v_i,v_j$ inside the respective unions by rectifiable
paths, possible since each member is a finite path and consecutive
members intersect. Use this new path for the edge.

On the resulting compact union $K$ define a vector $F$. At $v_i$ put
the column $D_i=(D_{ai})_a$. On each edge keep this value up to the
trimmed segment, interpolate linearly from $D_i$ to $D_j$ over its
middle half by arclength, and use $D_j$ thereafter. Intersections
between paths have the same constant value on both. This is Lipschitz
for the **ambient** $d$ on $K$. Near the changing part it is Lipschitz
on an isolated isometric segment, and elsewhere locally constant
away from the closed changing parts. Compactness gives a uniform local
bound and boundedness handles distant pairs.

### Charging for paths

Extend each coordinate to $M$ with a common Lipschitz constant $L>0$,
for instance by $\inf_{y\in K}(F_a(y)+Ld(x,y))$. Choose $0<s<1/L$.
Allow finite concatenations of rectifiable paths, paying ordinary
$d$-length anywhere. For a piece $\gamma$ contained in $U$ one may
instead pay

$$
 \tau\,\mathrm{length}_d(\gamma)
 +s\,\mathrm{length}_\infty(F\circ\gamma),
$$

where $0<\tau<1$ and the second length uses the maximum norm. Take
the infimum of total costs to obtain $d'$. Reversing and concatenating
paths and the two cost bounds give a metric with
$\tau d\le d'\le d$. It is a length distance. On every subpath of a
paid piece its $d'$-distance is bounded by the corresponding cost,
so the $d'$-length of every itinerary is at most its price. From
the first discounted piece to the end of the last one we could have
traveled at the original price for at most $\mathrm{diam}_d(U)$.
Hence $0\le d-d'\le\mathrm{diam}_d(U)$ everywhere.

Every piece costs at least $s$ times the change of $F$ in maximum norm.
On our chosen edge the vector travels once along a straight segment
of length $\|D_i-D_j\|_\infty=D_{ij}$. Thus

$$
 sD_{ij}\le d'(v_i,v_j)\le sD_{ij}+\tau\,\mathrm{length}_d(ij).
$$

Choose $\tau$ so small that the last summand is less than $s\eta$
on every edge. This proves density for each requested copy.

## Taking all requests together

Continuous pseudometrics on $M$ with midpoints form a closed subset
of the complete uniform space of continuous functions on $M\times M$.
For each pair of endpoints, pass to a convergent subsequence of its
midpoints to check closedness. Fix any background distance $d_0$
inducing the topology. Being a metric is the countable intersection
of the open requirements of a strictly positive minimum on each
nonempty compact set $\{d_0(x,y)\ge1/n\}$. Such a metric induces
the given topology by compactness, and midpoints give shortest paths
by bisection. The space of interest is therefore a $G_\delta$ in a
complete metric space, hence Baire.

Request each integer table to each error $1/m$ inside each member of a
countable open basis. Each condition is open since witnesses and scale
can stay fixed under a small perturbation. Each is dense by the local
construction. Intersect and use the rounding argument of
[ONEPOINT](ONEPOINT.md#one-exceptional-point). This proves the theorem.
For free motion, the interpolating paths can even be kept inside a
prescribed open set by requesting the sites in a ball whose concentric
triple lies there.

This is a written proof, unrefereed. The finite checks in
[ONEPOINT](ONEPOINT.md#checks) concern the passage to programs.
