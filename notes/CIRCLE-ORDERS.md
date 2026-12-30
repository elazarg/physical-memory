# Which finite orders occur over a spatial circle?

Arrange the **names** of the events around a circle. Whenever $a$ is
before $b$ and $z$ is unrelated to both, require the clockwise order

$$
                         a,\quad b,\quad z .
$$

The same arrangement must work for every such triple. There are no
conditions on the other triples. **This is necessary and sufficient.**

The arrangement is a certificate, generally different from the spatial
order of the events. Imagine drawing one family of light rays through
them and following the rays back or forward to time zero. It is the
order of their intersections there.

[Brightwell, Henson and Surya, p. 12](https://arxiv.org/pdf/0706.0375#page=12)
discussed the problem in 2008. There is an answer in another language.
The orders are precisely the **Shi posets of affine permutations**
after forgetting the labels. The cyclic rule above is the unlabelled
form of [Athanasiadis's three forbidden labelled triples](https://doi.org/10.1006/jcta.1997.2793)
from 1997. Below we give the translation and a proof, including a
different test in which the list must be a linear extension. No claim
of priority is intended.

One consequence is a [sharp threshold at three moving bodies](THREE-CHAINS.md).
They can produce every read outcome of any three lines in the arrival
model, even when the source has horizons.

## Statement

Use ordinary time over a circle of circumference one. Its distance
$d(x,y)$ is the length of a shortest arc. Signals always arrive.
All positions and times can be chosen anew, with no prescribed paths
or deadlines. For a finite strict partial order $P$, write $a<b$ for
a comparison and $a\parallel b$ for two **distinct** unrelated events.
Require
$$
 a<b\ \Longrightarrow\ t_b-t_a>d(x_a,x_b),\qquad
 a\parallel b\ \Longrightarrow\ |t_b-t_a|<d(x_a,x_b).
$$
This is the [event order](PATTERNS.md#statements) used with freely
moving threads and registers. The same event question makes sense
without naming any apparatus. It differs from asking that each part
stay at rest through several operations. A “circle order” in the
literature on geometric containment usually concerns *disks in the
plane*, a different question.

**Theorem.** For a finite order with $n>0$ elements the following
conditions are equivalent.

1. It occurs over the circle.
2. There is a cyclic list satisfying the triple rule above.
3. There is a **linear extension** in which, for every four entries
   $a,b,c,d$ in this order,
   $$
    a\parallel b,\quad b\parallel c,\quad c\parallel d,\quad d\parallel a
    \quad\Longrightarrow\quad a\parallel c,\quad b\parallel d.
   $$
   The four entries need not be consecutive.
4. Number the events from $1$ to $n$ in some order. There are integers
   $w_1,\ldots,w_n$ with distinct residues modulo $n$ such that
   $$
     i<_P j\quad\Longleftrightarrow\quad
      (i>j\ \text{and}\ w_i<w_j)\quad\text{or}\quad w_i+n<w_j .
   $$
5. It occurs with times and positions in ticks of $1/(2n)$, and with
   every required comparison clear by at least $1/n$.

The margin in 5 is the best uniform guarantee for every $n\ge2$.
In an antichain some two places are at most $1/n$ apart.

For 4 extend the window by $w_{i+n}=w_i+n$. This is a bijection of
the integers, an extended affine permutation. The comparison in 4 is
[Chmutov, Pylyavskyy and Yudovina, Definition 2.2](https://dmtcs.episciences.org/articles/6396/download#page=4).
Adding a constant to all $w_i$ has no effect. If desired it makes
their sum $1+\cdots+n$, since the residues are distinct.

## The cut

Take representatives
$$
       u_i=(t_i+x_i)\bmod 1\in[0,1),\qquad v_i=2t_i-u_i .
$$
Conversely $t_i=(u_i+v_i)/2$ and $x_i=(u_i-v_i)/2\bmod 1$.
Lifting an event one turn adds one to $u$ and subtracts one from $v$.
A signal arrives early exactly when some lift increases both
coordinates. Thus
$$
 \begin{aligned}
 a<b &\quad\Longleftrightarrow\quad
 v_a<v_b\quad\text{and}\quad(u_a<u_b\ \text{or}\ v_a+1<v_b),\\
 a\parallel b,\ v_a\le v_b &\quad\Longleftrightarrow\quad
 v_a<v_b<v_a+1,\quad u_b<u_a .
 \end{aligned} \tag{1}
$$
In the first line it suffices to try adding zero or one to $u_b$.
The second excludes contact in both directions. In particular the $v$
are distinct.

This already gives **1 to 3**. Sort by $v$. Four entries as in 3
have total span less than one by the outside pair. Their $u$ decrease
at every step by the other three pairs. Now (1) excludes both diagonals.

It also gives **1 to 2**. Sort by $u$, breaking ties arbitrarily.
For a required triple, $v_a<v_b$. If $v_z$ is outside that interval,
the span of all three is less than one, hence $u_a<u_b$. Both are
on the same side of $u_z$. If $v_a<v_z<v_b$ then $u_b<u_z<u_a$.
In all three cases the cyclic order is $a,b,z$.

**2 to 3.** Cut the cyclic list anywhere. Order comparable pairs by
$P$ and unrelated pairs backwards in this list. There can be no
directed triangle. With at least two comparisons of $P$ this follows
by transitivity, and with none by the list. With just $a<b$ the cycle
would require $a,z,b$ in the cut list, violating the cyclic rule.
So we have a linear extension. In any four entries as in 3 the cut
list reads $d,c,b,a$. A comparison $a<c$ violates the cyclic rule
with $z=d$, and $b<d$ violates it with $z=a$.

### The older labelled theorem

For a fixed cut and fixed increasing order of the $u_i$, each pair
$i<j$ has three possibilities in (1).

| Comparison | Condition |
|---|---|
| $i<_P j$ | $v_i<v_j$ |
| $i\parallel j$ | $0<v_i-v_j<1$ |
| $j<_P i$ | $1<v_i-v_j$ |

These are exactly the regions of the Shi arrangement, one region
for each consistent choice of comparisons. Each choice is an
intersection of open half-spaces. [Athanasiadis, Theorems 1.1 and 2.1](https://doi.org/10.1006/jcta.1997.2793)
identifies the consistent choices by three forbidden ordered triples
and counts them. The three are the rotations of $a,z,b$ when $a<b$
is the sole comparison. This gives a short proof of **2 to 1**.
Any distinct $u_i$ in that order will work with the resulting $v$.

Consequently the number of possible labelled orders for one
**prescribed cyclic order of the light rays** is $(n+1)^{n-1}$.
An unlabelled order can have many certificates. A rotation of the cut
gives the same conditions.

## Constructing the coordinates from a linear extension

Here is a direct proof of **3 to 1**. Denote list order by indices.
Call $i<j$ in the list *near* if some $p\le i<j\le q$ has
$p\parallel q$. Every subinterval of a near interval is near.
Every remaining pair is comparable in $P$.

**Inside a near interval the rule for a line holds.** If $i,j,k$
occur in that order, the pair $i,k$ is near and
$i\parallel j\parallel k$, then $i\parallel k$.

Indeed suppose $i<_P k$ and take $p,q$ as above enclosing $i,k$.
Then $p<_P k$. Otherwise $p$ precedes $i$ strictly, $p\parallel i$
by transitivity and the four entries $p,i,j,k$ violate 3.
Similarly $i<_P q$. Since $p\parallel q$ we now have
$p\parallel i$ and $k\parallel q$ and all five entries are distinct.
The four entries $p,j,k,q$ force $p<_P j$, and $p,i,j,q$ force
$j<_P q$. This contradicts $p\parallel q$.

Insert the events in list order. Keep the earlier coordinates unchanged.

* Choose $v_j$ larger than every preceding $v_i$, larger than $v_i+1$
  for each earlier **far** pair with $j$, and smaller than $v_i+1$ for
  each near pair. The near predecessors are a suffix. For a near
  predecessor $i$, all earlier entries between $i$ and $j$ are
  already below $v_i+1$. Hence every lower bound is strictly below
  every upper bound.
* Choose $0<u_j<1$ above each $u_i$ for a near pair with $i<_P j$,
  and below each $u_k$ for $k\parallel j$. To see that $u_i<u_k$
  for every such pair of bounds, first suppose $i$ precedes $k$.
  The rule just proved forces $i<_P k$ and the pair is near.
  If $k$ precedes $i$, then $k\parallel i$ by transitivity.
  Either way the earlier choices give the desired strict inequality.

These choices give (1). The distinction between near and far is
made from the entire list before insertion starts.

**To get 4**, replace the $u$ by distinct ranks $U_i$ starting at
zero, and set
$$
                 w_i=n\lfloor v_i\rfloor+
                   \operatorname{rank}(\{v_i\}),
$$
where the braces denote fractional part and ranks again start at
zero. Break ties arbitrarily. This preserves every strict comparison
between $v_i$ and $v_j$ plus an integer. The construction made each
near span strictly less than one and each far span strictly greater.
Number the events by $i=n-U_i$ to obtain 4.

**4 to 5.** Take $u_i=(n-i)/n$ and $v_i=w_i/n$. Every difference
in either null coordinate, even after changing a lift, is a nonzero
multiple of $1/n$. The early arrivals are exactly those of 4 by (1).
Using the shortest spatial lift, both $t_j-t_i+d$ and $t_j-t_i-d$
are multiples of $1/n$, never zero for distinct events. This proves
the claimed margin. The implication **5 to 1** is immediate.

A bounded alternative for the construction uses integer difference
constraints. Multiply the bounds on $v$ by $n$ and replace each
strict inequality $V_j>V_i+k n$ by $V_j\ge V_i+k n+1$. The weights
around any simple directed cycle originally summed to a negative
multiple of $n$ and the cycle has at most $n$ edges. After increasing
each weight by one the sum is still nonpositive. Longest path labels
from a new source, with zero-weight edges to all vertices, therefore
work and lie between $0$ and $(n-1)(n+1)$. The $U$ constraints only
need edges of weight one and give labels from $0$ to $n-1$. This
gives a realization with $O(\log n)$ bits per coordinate.

## One unrelated event and infinitely many obstructions

**An order $P$ fits on a line exactly when $P$ plus one unrelated
event $z$ fits on a circle.** In one direction put a small copy on a
short arc and $z$ opposite. In the other, cut a successful cyclic
list just after $z$. The resulting list on $P$ extends the order.
The second list from the proof of 2 to 3 agrees on comparable pairs
and reverses every unrelated pair. These two lists give a
[line realization](LINE.md#why-the-line-passes).

There is a geometric version that keeps the actual events. Put
$z=(0,0)$ and lift every other event with $0<x<1$. Then
$|t|<\min(x,1-x)$, so $0<t+x<1$ and $-1<t-x<0$. The two null
coordinates each span less than one. A change of lift cannot supply
a missing comparison.

For $m\ge3$ take a crown on $2m$ events. Each of $m$ upper events
is above exactly a consecutive pair in a ring of $m$ lower events.
Add a single unrelated event. **Every one of these orders is a
minimal obstruction to the circle.**

* The crown fails on a line. Sort the lower antichain by one null
  coordinate. Every listener sees an interval, so only $m-1$ different
  pairs can be heard alone. The crown needs $m$.
* Delete the extra event. The crown fits on a circle of length $2m$,
  with the lower events at the even positions at time zero and the
  upper events at the odd positions at time two. This is the crown
  example of [Brightwell, Henson and Surya](https://arxiv.org/pdf/0706.0375#page=12).
* Delete any crown vertex. The remaining comparability graph is
  a path plus the isolated event. Put the path in order at spacing
  two on a line, at alternating times zero and three, and the isolated
  event far away. A small copy fits on the circle.

Thus no finite list of forbidden **induced suborders** suffices. With
an existentially chosen cyclic order, a rule on triples suffices.
The triple size is optimal in this formulation since every ordered
pair of distinct events is possible.

## A circle changing with time

The test even works for a smooth metric
$-dt^2+a(t,x)^2 dx^2$ with $x$ of period one and $0<a\le C$ on the
whole cylinder. Lift to the line. Trace the two families of light
rays $dx/dt=\pm1/a$ to the slice $t=0$ and keep their two intersection
coordinates, negating the one from the right-moving family. They
are global null coordinates. Indeed each flow is defined on every
finite time interval and is strictly increasing in its starting
position. Each pair of opposite rays crosses exactly once since
their relative speed is at least $2/C$. The crossing varies smoothly
by transversality.

These coordinates increase along future timelike curves. Translating
by a turn adds one to the first and subtracts one from the second.
Their half-sum and half-difference thus give a time-oriented conformal
map onto the ordinary cylinder. This keeps the entire causal order
and allows free motion. The map can move vertical laboratories.
Compare the [changing histories](CHANGING.md) in higher dimension.

## Evidence and remaining questions

[CircleOrders.lean](../PhysicalMemory/CircleOrders.lean) proves the
five-way equivalence, with [audited statements](../Notes.lean)
`circle_orders`, `circle_triples`, `circle_shi` and `circle_grid`.
The historical identification, counting, optimality, bounded
coordinates and obstruction family above are written arguments.

Run `./check.sh circle_orders`. The [checker](../checks/circle_orders_check.py)
enumerates isomorphism types by adjoining a maximal event over each
downset. It compares both list rules with a separate real arithmetic
solver using the original circle distances, checks integer witnesses,
and counts labellings after dividing by automorphisms.

| Events | Fit on a line | Fit on a circle | All orders | Pass with fixed cyclic labels |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 3 |
| 3 | 5 | 5 | 5 | 16 |
| 4 | 16 | 16 | 16 | 125 |
| 5 | 63 | 63 | 63 | 1,296 |
| 6 | 315 | 318 | 318 | 16,807 |
| 7 | 1,956 | 2,038 | 2,045 | 262,144 |

The first three counts on each row are up to isomorphism. The last
is a count of relations on a fixed list of names. The checker prints
the seven exceptions at size seven. The crown plus one unrelated
event is only one of them.

Checking a proposed cyclic list takes cubic time. Can one **find**
a working list or rule it out in polynomial time? What are the
asymptotics of the number of isomorphism types? With only some
comparisons given, or just program read values, the decision problem
is [NP-complete](HARDNESS.md#on-a-spatial-circle).
