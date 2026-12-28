# A four-point reduction with one fixed distance

A smallest counterexample to [planar replay](MINIMAL.md#the-lower-bound)
has to use four sites connected like a tetrahedron, possibly with intermediate
sites along the edges. What if these six paths are the whole graph?
In that case it must **repeat thread-register pairs on at least two
different paths**. We can prove this before choosing the landing orders.

## The statement

With free placement, symmetric metric delays and all parts at rest, draw the graph of used
thread-register pairs, omitting threads with one operation. Give each operation an arrow, from thread to
register for a write and the reverse for a read. A channel (one edge of the graph) can carry both
arrows.

**Theorem.** Suppose the graph is a subdivision of $K_4$. The four vertices of degree three are its
branch vertices. The six paths between them with only degree-two vertices inside are its branch paths.
Mark a branch path if a channel on it has both arrows, or if the path has just two edges, their arrows
disagree along the path, and the middle vertex participates in more than two operations of nonsingleton
threads. If at most one branch path is marked, every execution possible in any metric space is possible
in the Euclidean plane, including the landing orders.

In particular, with eight channels, every separating execution must use **at least two different branch
paths with extra operations**. Ignoring isolated sites, the only eight-edge bipartite graph with a $K_4$
minor is the subdivision with two opposite edges each subdivided once. Indeed at most four
edges between branch vertices can join opposite colours. Equality requires a two-two split.
A marked path uses an extra
operation on a long thread. On a two-edge path with a register in the middle, singleton helpers at that
register do not count as extra operations for this conclusion. They cannot make the middle traversable
both ways.

Fix a feasible execution, including the sources of reads and the landing order of every register. In the
[loop description](COMPLETE.md#statements) each simple loop requires a strictly negative sum of signed
distances. The comparisons at one site are fixed. A loop crossing between sites contains a strict thread
comparison. Thus one can first perturb the metric by adding a sufficiently small positive constant
to all distances between distinct labels, even if two sites coincided. This gives positive distances and
strict triangle inequalities.

## Changing the origins of the clocks

If for every arrow $U\to V$ the change of its distance equals $g(V)-g(U)$, shift each issue and
effective time at a site $P$ by $g(P)$. This preserves all local comparisons. Equivalently, in a loop,
traversing a channel with its arrow contributes $+d$ and against it contributes $-d$. The changes
telescope. We may even decrease a path's total contribution if loops can only traverse it in one
direction.

**Four-point lemma.** Fix a strict metric on four labels $A,B,X,Y$. Fix $AB$ and orient the other five
edges arbitrarily. There are planar positions and numbers $g$ with $g(A)=g(B)=0$ satisfying the change
rule on all five arrows.

*Proof.* Scale to $AB=2$, with foci $A=(-1,0),B=(1,0)$. Write
$$
 AP=l+t,\qquad BP=l-t.
$$
For the given metric $l>1$ and $-1<t<1$. In the plane every $l\ge1, |t|\le1$ is possible, at
$$
 P=(lt,\ \pm\sqrt{(l^2-1)(1-t^2)}).
$$
Here $P$ is either $X$ or $Y$. If the arrows go $A\to P\to B$ or in reverse, fix $l$ and vary $t$ on the
ellipse. If both arrows enter $P$ or both leave it, fix $t$ and vary $l$ on the hyperbola. In either
case the change rule holds with $g(P)$ equal, up to a fixed sign, to the change of the varying
coordinate $h_P$. Each locus is path connected.

Orient the last edge $X\to Y$, changing names if necessary. We have to preserve one number
$$
 F=D+e h_X+f h_Y,\qquad D=XY,\quad e,f\in\{-1,1\}.
$$
Indeed choose $e$ as the sign in the formula for $g(X)$ and $f$ as the negative of that for $g(Y)$. Put
$(l,t)$ for the coordinates of $X$, $(m,u)$ for those of $Y$. In the original strict metric,
$$
 |l-m|+|t-u|<D<l+m-|t+u|.
$$
These are the triangle inequalities through the two foci. We give planar positions with $F$ below and
above its original value. Continuity on the product of the loci then gives equality.

* Two ellipses. The bounds for $F$ are
  $|l-m|-|e+f|$ and $l+m+|e-f|$. For the lower take $t=u=\pm1$, choosing the better sign. For the upper
  take $t=-u=\pm1$.
* An ellipse and a hyperbola, with $X$ on the ellipse. We may interchange $X,Y$ and their coefficients
  in the formula for $F$. The lower bound is $fl+eu$. Indeed $|l-m|+fm\ge fl$ and $|t-u|+et\ge eu$. If
  $f=1$, choose $m=1,t=-e$. If $f=-1$, take $m>l$ and place $X$ on the segment from $A$ to $Y$ for
  $e=1$, or from $B$ to $Y$ for $e=-1$. The focus lies inside the ellipse and $Y$ outside. In each case
  the lower bound is attained. For the upper, $F$ is unbounded if $f=1$. If $f=-1$ the bound is $l-eu$,
  attained at $m=1,t=e$.
* Two hyperbolas. Unless $e=f=-1$, the lower bound $|t-u|+e+f$ is attained at $l=m=1$ and $F$ is
  unbounded above by increasing a coordinate with positive coefficient. If $e=f=-1$, let $l=m$ tend to
  infinity with both points above the axis. Their limiting unit directions both have positive vertical
  component, so $D/l$ has limit less than two and $F$ tends to minus infinity. The upper bound is
  $-|t+u|$. When $t+u>0$ choose $-u<s<t$. On a ray from $B$ with horizontal direction cosine $s$, the
  half difference of distances to the foci starts at $1$ and tends to $s$, so it takes the value $t$.
  The opposite ray gives $u$. Now $B$ lies between the points, giving the upper bound. If $t+u<0$
  exchange foci. If $t+u=0$, take $Y=-X$ and let $l=m$ tend to infinity. Then $F=2\sqrt{l^2+t^2-1}-2l$
  tends to zero.

This proves the lemma.

## Suppressing paths

Pin the ends of the marked path, or any pair of branch vertices if none is marked. After applying the
lemma, realize all original lengths of this path exactly, with zero shifts on its internal vertices.
Such a chain exists by gluing triangles using the distances from the first vertex to all the others.

Consider another path, directed for reference from $U$ to $V$, with endpoints at distance $D$. Give an
edge sign $+$ if its arrow follows the path and $-$ otherwise. Its contribution in this direction is the
signed sum $S$ of its edge lengths. We want the new sum to be $S+g(V)-g(U)$, after which the internal
shifts are found successively. A single edge simply keeps its arrow. For longer paths the following
rules choose the arrow on the virtual edge $UV$ before applying the lemma.

* All signs positive. The possible planar sums at endpoint distance $D$ fill $[D,\infty)$. Use $U\to V$.
* At least two positive signs and exactly one negative. The range is $[-D,\infty)$. Use $V\to U$.
* At least two signs of each kind. The range is all of $\mathbb R$. Either arrow works.
* Reversing the reference direction handles the sign reversals of these cases.

For the finite lower endpoints use the triangle inequality and put the entire length on one edge of the
appropriate sign. To increase the sum without bound move the consecutive block of vertices between two
positive edges far away together. Continuity fills the range. In the first two cases the chosen arrow
ensures the finite bound changes by $g(V)-g(U)$, just what is needed.

The only remaining case has two edges of opposite signs. By hypothesis the middle has just two
operations on long threads. A thread can only pass from the first to the second. At a register we can
fix the order of the two effective times in the original execution. Only one direction of strict
comparison is possible and a tie between two reads can be broken either way. This last argument still
applies with singleton helpers since they cannot leave the register. Take that direction as reference.
The lower bound $-D$ is enough. Use $V\to U$ and realize the new lower endpoint. Each traversal changes
the signed sum by at most $g(V)-g(U)$.

To see why the path argument applies, follow the loop as a closed walk in the graph of sites, combining
successive comparisons at the same site. On each unpinned path, every traversal of a channel and return
along it cancel in the signed sum, since all operations there have the same arrow. Only complete path
traversals remain. On the pinned path all contributions are unchanged even when arrows differ. The
shifts telescope, so all loop sums stay strictly negative. The strict inequalities therefore still admit
issue times, possibly different from the simple clock shifts. Singleton threads can be placed at their
register with their effective times as issue times.

## How much this removes

The optional `--four-point` switch in [minimal_search.cpp](../checks/minimal_search.cpp) uses a
conservative version. Mark every branch path with a repeated pair, even two writes or two reads. An
unmarked path in this sense cannot have either exception from the theorem. This counts only operations
of threads of length at least two. The filter applies after renaming and dividing the layouts among
jobs, before computing any register histories. The original search remains the default.

| Operations | Canonical layouts | Subdivisions of $K_4$ | Skipped | Layouts left |
|---:|---:|---:|---:|---:|
| 8 | 21 | 21 | 21 | 0 |
| 9 | 398 | 388 | 388 | 10 |
| 10 | 5,091 | 4,487 | 2,711 | 2,380 |
| 11 | 56,222 | 40,444 | 15,202 | 41,020 |
| 12 | 589,866 | 311,035 | 73,084 | 516,782 |
| 13 | 6,074,852 | 2,136,765 | 319,933 | 5,754,919 |

The subdivision check requires all the vertices to be on the six paths.
The last two rows count layouts only. Through size 11 both searches were
run on the histories as well. Both found no obstruction. At 11 the
number of executions examined fell from 33,255,725 to 31,561,543.
This is a modest saving. It gives a necessary condition on the graph
of a counterexample and leaves size 14 open.

Run `./check.sh minimal` for the comparison through ten. To reproduce
the layout counts without the execution search, use

    g++ -O3 -std=c++20 -march=native checks/minimal_search.cpp -o /tmp/minimal_search
    for n in 8 9 10 11 12 13
    do
        /tmp/minimal_search "$n" --four-point --layouts-only
    done

Omit `--layouts-only` to run the search with the reduction.
