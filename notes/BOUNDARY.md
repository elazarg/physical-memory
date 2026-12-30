# Prescribing the edge and protecting all its travel times

Proof of [the extension theorem in HOLOGRAPHY](HOLOGRAPHY.md#more-dimensions-order-alone-excludes-nothing).
The edge is a connected closed Riemannian space $(Y,h)$ with ordinary
time. It bounds a connected compact smooth spatial manifold $X$ of
dimension at least three. Write $d$ for distance on the edge.

Take distinct labelled edge events $(t_i,y_i)$ with no light contacts.
Their strict order is $i<j$ exactly when $t_j-t_i>d(y_i,y_j)$.
Choose any finite partial order containing them as an **induced**
suborder. We will realize it in a smooth $-dt^2+h_t$ over $X$, with
the given edge events, keeping every other event in the interior.
Comparable events are timelike. Incomparable ones are spacelike.
First arrival between **all** edge sites is always given by $d$.

In particular, one may choose a ball and its round boundary. We work
in the metric with the boundary included. This establishes a statement
about signal order, with no claim that the geometry solves a specified
matter model or satisfies any energy condition.

## A static strip and a finite set of routes

Extend the times to hidden events with $t_i<t_j$ for every $i<j$.
Indeed, when assigning one more time, every already timed predecessor
is earlier than every already timed successor. Choose a time between
the two sets. Give each hidden event a distinct interior place.

Choose a background metric $H$ on $X$ equal to $dr^2+h$ in a collar
of the edge, with $r=0$ on the edge. A smooth extension follows by
convex interpolation. Choose $b>0$ small enough that the strip
$0\le r\le b$ misses the hidden places and lies well inside the
collar. Require

$$
 4b < t_j-t_i\quad(i<j), \qquad
 4b < |t_j-t_i-d(y_i,y_j)| \quad(i\ne j\text{ both on the edge}).
$$

The second condition concerns **ordered** pairs. It uses the strictness
of every prescribed comparison.

At the inner rim of the strip put a port $(b,y)$ for each marked edge
place $y$, one per distinct place. For each comparable pair $i<j$
with at least one hidden end, draw a spatial arc in the core beyond
the strip. For a hidden end use its own place and time. For an edge
end use its port and the following time.

| Route | Time at the port |
|---|---|
| leaving edge event $i$ | $t_i+2b$ |
| approaching edge event $j$ | $t_j-2b$ |

The endpoint times increase along every route. The radial trip of
length $b$ fits strictly within the allowance $2b$. Arcs have simple,
pairwise disjoint interiors, missing all marked places and ports and
lying strictly beyond the strip. This uses dimension at least three.
One can draw the finite graph one arc at a time, leaving each port
in a separate inward direction and perturbing the rest of the arc in
the connected interior to avoid finitely many points, earlier arcs
and self-intersections. Equivalently, draw the graph in a coordinate
ball as in [FIXED-LABS](FIXED-LABS.md#one-finite-experiment), extending
the edges to the prescribed ports by disjoint paths.

Parametrize these spatial arcs by time between the indicated ends. Use
piecewise smooth paths of bounded $H$-speed, moving slower than one
near any port. Take $\eta>0$ so small that $r\le b+2\eta$ is still
within the product collar and the paths there have speed less than
one. This is possible by compactness away from their ends. Write $P$
for the union of these **spacetime** paths.

## Smooth metrics

For large integers $n$ use the following positive smooth functions.

1. $B_n(x)$ is one throughout the strip, is $n$ beyond $r=b+1/n$,
   and stays between one and $n$.
2. $m(x)$ is one up to $r=b+\eta$ and a small positive constant $m_0$
   beyond $r=b+2\eta$, staying between $m_0$ and one. Choose $m_0$
   so small that $m_0$ times the greatest route speed is less than one.
3. $0\le\chi_n(t,x)\le1$ equals one on $P$ and vanishes outside its
   $1/n$-neighborhood for $dt^2+H$.

Use
$$
 g_n=-dt^2+\big((1-\chi_n)B_n+\chi_n m\big)^2 H .
$$
All paths in $P$ are timelike. So are the required radial trips, and
the edge has its original metric. This proves every required reach.
A signal in $r\le b+\eta$ projects onto the edge at speed at most one.
We show that all sufficiently large $n$ also exclude every forbidden
reach and every edge shortcut.

## What a path can do in the limit

Suppose there are offending causal paths for arbitrarily large $n$.
Pass to a sequence, either with a fixed pair of marked endpoints in
the forbidden direction, or with edge endpoints and travel times
strictly below their edge distances.

In the second case each offending path reaches depth $b+\eta$, by the
projection speed bound. Its duration is bounded by the edge diameter.
It must meet the support of $\chi_n$ for large $n$, as crossing from
$b+1/n$ to $b+\eta$ otherwise takes at least $n(\eta-1/n)$. Thus its
times are in a common bounded interval too. If $P$ is empty such a
shortcut is already impossible for large $n$.

Pass to converging endpoints. Extend the spatial paths constantly to
a common time interval and take a uniformly converging subsequence.
They all have $H$-speed at most $1/m_0$. Restrict the limit to the
limiting endpoint times. In the shortcut case the limiting duration is
**at most** the edge distance, and the limit still reaches $b+\eta$.
Where the limit stays in the closed strip its projection onto $Y$
has speed at most one, by the same bound in the slightly wider collar.

**Every excursion through the core between ports or hidden places
uses a whole scheduled route in the forward direction.** Indeed, at
a time strictly beyond the strip and off $P$ the limit is locally
constant in space. Nearby approximating paths there have speed at
most $1/n$. Consider a connected open interval on which the limit is
beyond the strip and avoids the hidden places, maximal with this
property. Each end is in the strip or at a hidden place. If it ever
leaves $P$ in that interval it is spatially constant on that component
of the complement of $P$. This constant interior point cannot be an
endpoint of the maximal interval. Nor can it be on $P$ at two different
times, since every spatial arc interior is visited only once and the
interiors are disjoint. Thus the whole interval follows $P$. The path
cannot switch arcs in their interiors. It enters and leaves at their
ends, as claimed. There are finitely many routes and each is used at
most once. Between them the path waits at a hidden place or travels
in the strip.

## Why no shortcut survives

An excursion from the strip back to the strip therefore follows a
chain $i<\cdots<j$ through hidden places, from the port of $i$ to the
port of $j$. Its duration is
$$
 t_j-t_i-4b > d(y_i,y_j).
$$
The inequality holds because the edge order is induced, with the
chosen slack. Replace every such excursion by an edge path between
its projections. In the shortcut case at least one excursion was
necessary, so we obtain an edge path of length **strictly less** than
the limiting duration, a contradiction.

For marked endpoints, a portion in the strip from the edge or port
of $i$ to the edge or port of $j$ gives
$$
 d(y_i,y_j)\le t_j-t_i+4b .
$$
Consequently either $i=j$ or $i<j$, by the excluded gaps for the
opposite sign. Each core route respects the prescribed order, and
waiting at a hidden place leaves its label unchanged. Composing these
relations contradicts the forbidden comparison. This proves the claim.

The finite slack at the ports is important. Simply taking a limit
of faster paths could give an edge path of exactly the same duration.
Here a limiting path that goes deep enough has a strict loss.

This is an unrefereed written argument. The [finite examples](HOLOGRAPHY.md#checks)
in the earlier note concern particular interiors and do not prove this
extension result.
