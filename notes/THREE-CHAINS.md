# Three moving bodies on a circle

**Three is the exact threshold.** Take any three lines from any world
of [HORIZONS](HORIZONS.md). Give each thread and each register one of
these lines, allowing several to share. Every possible finite read
outcome is possible on three moving bodies on a spatial circle.
Four lines can do something impossible over a circle even with
arbitrarily many moving bodies.

There is a second answer if we look at the arrival maps themselves.
When every map is an increasing bijection and the three lines have
no common meeting, **one triple of curves on the circle gives the
entire table of arrivals**, up to changes of clocks. Even equality
of an arrival with an event is preserved. Each direction around
the circle supplies one clock.

These answer variants of the [three-line question](TRIPLES.md#not-settled).
The spatial circle is a closed one-dimensional universe in its own
right. A light ray follows an arc. In a Euclidean plane a signal
could cut across. The question for ordinary flat space remains.

## Exactly reproducing the six arrival maps

Give the three lines $A,B,C$ real clocks. Write $\alpha_{ij}(s)$ for
the arrival on $j$ of a signal sent at $s$ on $i$. Each map is an
increasing bijection and
$$
 \alpha_{ii}(s)=s,\qquad
 \alpha_{ik}(s)\le\alpha_{jk}(\alpha_{ij}(s)).
$$
In this section there are no horizons. Speeds along the target curves
are required to be strictly subluminal in the sense of
[Curves.lean](../PhysicalMemory/Curves.lean). Between distinct times
the distance travelled from one endpoint to the other is strictly less
than elapsed time. No eventual rest is required.

**Theorem 1.** Suppose the two loops from $A$ visiting the other lines
and returning to $A$ both return strictly later at every launch.
There are three curves on the unit circle and increasing bijections
$T_i:\mathbb R\to\mathbb R$ such that sending from curve $i$ at
time $T_i(s)$ gives first arrival on curve $j$ at
$T_j(\alpha_{ij}(s))$ for all $i,j,s$.

A loop cannot return early, by the relay inequality. If it returns at
the launch instant then sending directly between any two of its three
events gives exactly those events. A strictly earlier arrival would
allow the loop to finish early. Thus the excluded case is precisely
a triple meeting. Pairwise meetings are allowed.

**Proof.** Write the lines repeatedly in the order
$$
 \ldots,A,B,C,A,B,C,\ldots
$$
and number their copies by integers $k$, starting with $A$ at zero.
Write $R_k$ for arrival on the next line, $L_k$ on the preceding
line, repeating the maps every three indices. We want two null
coordinates $u_k,v_k$, increasing bijections of the line, satisfying
$$
 \begin{array}{ll}
 v_{k+1}R_k=v_k, & v_{k+3}=v_k-1,\\
 u_{k-1}L_k=u_k, & u_{k+3}=u_k+1 .
 \end{array} \tag{1}
$$
Composition is read right to left. The first row says that light
travelling to the right keeps $v=t-x$. The second says that light to
the left keeps $u=t+x$. Copies of one event have the same time and
differ in place by a full turn.

For the right circuit $G=R_2R_1R_0$ choose $v_0$ so that
$v_0(Gs)=v_0(s)+1$. To do this send $[0,G(0)]$ linearly onto $[0,1]$
and extend by the iterates of $G$ and $G^{-1}$. They go to the two
ends of the line since $G$ has no fixed point. The first row of (1)
now gives all $v_k$ consistently. Do the same independently for the
left circuit and $u_0$. A single new clock for both circuits would
in general be too much to ask.

Put
$$
 T_k(s)=(u_k(s)+v_k(s))/2,\qquad X_k(s)=(u_k(s)-v_k(s))/2 .
$$
$T_k$ is an increasing bijection. Both null coordinates strictly
increase, so $|\Delta X_k|<\Delta T_k$ along each curve. Project
$X$ modulo one.

**Why the chosen light ray is shortest.** For a launch to the right,
$v$ is unchanged and
$$
 u_k(s)\ \le\ u_{k+1}(R_k s)\ \le\ u_k(s)+1 .
$$
The first inequality says the return via $L_{k+1}$ cannot be early.
For the second, the direct signal arrives no later than the relay
taking two steps to the left. That relay has the same $u$ it started
with, at copy $k-2$ of the receiver. Copy $k+1$ adds one. Thus elapsed
time and distance to the right agree and are at most half a turn.
By strict slowness this is the first arrival. The same proof works
to the left. $\square$

For example, let each clockwise leg take one time unit and each
counterclockwise leg two. Use $v_0(s)=s/3$ and $u_0(s)=s/6$. This
gives three equally spaced bodies circling at speed $1/3$ against
the faster circuit, after adjusting the origins of the clocks.
The two circuits need not even commute for the construction to work.

### Why a triple meeting matters

Here is a world with six bijections that cannot be reproduced exactly
by three continuous slow curves on a circle. For $s\le0$ let all maps
be the identity. For $s>0$ let the three clockwise arrivals be $2s$
and the reverse ones $4s$, keeping self-arrivals the identity. This
satisfies the relay inequalities.

For every $s>0$ mark all three lines at $s$ and $3s$. Each late
event has heard itself and its preceding neighbor only. This is
the six-event crown. It cannot fit on a [line](CIRCLE-ORDERS.md#one-unrelated-event-and-infinitely-many-obstructions).
In an exact representation the six images approach the common
meeting at zero as $s$ decreases to zero. A sufficiently short arc
containing them has ordinary line distance between all its points.
This is impossible. The distinction disappears for individual finite
patterns.

## Every finite order on three chains

**Theorem 2.** Every finite partial order partitioned into at most
three chains occurs over the unit circle. All comparable events are
strictly timelike and all incomparable ones spacelike. Positions,
dates and paths may be chosen freely. Each chain can be followed by
one body that rests outside a bounded time interval. The bodies can
even be kept distinct.

Here are two proofs. The first explains the physical paths. The second
uses just the cyclic list of [CIRCLE-ORDERS](CIRCLE-ORDERS.md) and is
the basis of the Lean proof.

### Filling in the clocks

Give the marks times $1,\ldots,n$ in any linear extension. On the
line of each mark $e$ take the short window $[t_e-1/4,t_e]$. For each
ordered pair of different lines $i,j$ make a continuous strictly
increasing piecewise linear bijection $\beta_{ij}$ as follows.

* Send the window of each $e$ on $i$ strictly inside the window of
  the **first** mark on $j$ above $e$. If there is none, send it
  above $n+1$.
* These requests are in order because the marks on $i$ form a chain.
  For repeated destinations take disjoint subintervals in order.
  Join the specified ends linearly and use translations on the tails.
  If a line is empty the same rule applies, using a positive
  translation if there is no constraint.

All maps so obtained advance time strictly. Let $\alpha_{ij}$ be
the earliest arrival by any finite route from $i$ to $j$, allowing
the empty route on one line. A repeated line can only delay a signal.
There are finitely many simple routes, so their minimum is an
increasing bijection. The relay inequalities hold by construction.
Every nonempty loop advances.

Along any route a mark is carried into the window of a mark above it
or past the whole list, by induction. In particular no missed mark
can be reached. The direct map gives every required reach. Apply
Theorem 1. No two lines meet since every nonempty trip advances in
the original clocks. In fact the bodies keep cyclic order $A,B,C$.
At the same target time the next lifted body has smaller $v$ since
a signal arriving there with the sender's $v$ arrives strictly later.
Its lifted $X$ is therefore larger. One turn gives the next copy.

For the finite experiment extend the paths constantly outside its
time span. This preserves strict slowness, and changes no required
comparison. The resulting paths are piecewise linear on the lifted
line with finitely many pieces on each compact interval. The clock
construction uses only finitely many iterates on each such interval.
$\square$

### A finite construction using three columns

Colour the marks $0,1,2$ by chain. We want numbers $p_i$, reading
the cyclic list by $p_i+c_i$ modulo three, where $c_i$ is the
colour. Think of copies of mark $i$ in columns $c_i+3k$ with labels
$p_i+c_i+3k$. A step $i\to j$ of weight $d$ asks that
$$
               p_i < p_j + d .
$$
Use the following steps.

* $d\in\{-1,0,1,2\}$ and $c_i+d=c_j\bmod 3$.
* $j$ is not below $i$. For $d\le0$ require $i<_P j$.

**Shortcut.** Two consecutive weights of opposite weak signs can
be combined into a single step with their sum. The sum is still in
the range. At least one of the original steps is a strict comparison.
Transitivity excludes the two outer marks coinciding or being in
reverse order. If the sum is negative both steps were comparisons.
If zero, the outer marks lie on one chain, so they too are comparable.

Every cycle has positive weight. Otherwise take a shortest nonpositive
cycle. It has some positive step since strict comparisons alone cannot
cycle. Somewhere a positive step is followed by a nonpositive one,
so the shortcut gives a shorter such cycle, a contradiction.
The strict difference constraints therefore have a solution.
For instance replace $p_i<p_j+d$ by $P_i\le P_j+nd-1$ and take
shortest path distances from a new source, reversing the arrows in
the constraints. Every simple cycle has length at most $n$ and
original weight at least one. Put $p_i=P_i/n$.

Fix $a<_P b$ and $z$ unrelated to both. Look at the copies of $a,b$
in the two columns just after $z$'s column. Both labels lie strictly
between the labels of $z$ and its next copy by the positive steps
in both directions. The column of $b$ differs from that of $a$ by
$-1,0$ or $1$, so the labels of $a,b$ come in the right order too.
This gives the required cyclic triple $a,b,z$. Ties elsewhere can be
broken arbitrarily. The [circle theorem](CIRCLE-ORDERS.md#statement)
finishes the proof. $\square$

The formal proof uses the same shortcut without a shortest path
algorithm. For the weak bounds take $H_i$ equal to the largest
total gain (negative weight) of a path ending at $i$ using only
nonpositive steps. Such a path is a chain. Appending a positive step
and applying the shortcut backwards proves every weak inequality.
For tight steps $H_i=H_j+d$, order the vertices inductively, removing
a vertex of minimum $H$ first. A tight step into it has nonnegative
weight and one out of it nonpositive weight. The shortcut is tight,
so the removed vertex can be put between all its predecessors and
successors when it is reinserted. Small distinct fractions in that
order break the ties.

## What a program can test

**Corollary 3.** One may copy all the read values of an execution on
at most three lines of an arbitrary world onto as many moving bodies
on the circle. The schedule can change, keeping each thread's order.
Threads and registers that shared a line can keep sharing a line.

Indeed, put the strict pattern from [HORIZONS, Lemmas 5–6](HORIZONS.md#proofs)
on the source lines, marking the boundaries between successive
landings and views. Take the transitive closure of the required
strict reaches and the strict order along each physical line. Exact
coincidences of marks on one line can first be identified. The relay
inequality shows that this is a strict partial order and that no
required miss is a forward comparison. Theorem 2 copies it, so the
pattern reproduces the execution. If all signals arrive, one can
keep the source of every read and **all** landing orders, hence
final values. If a signal never arrived it can now land after the
last relevant observation. There is no promise to copy that
nonarrival or the final value it would affect.

This works for [knowledge experiments](KNOWLEDGE.md#one-apparatus-for-all-plays)
too. Copy the pattern for the whole fixed schedule with its fresh
registers. One new schedule reproduces exactly which plays each
player distinguishes at every checkpoint, for all permitted choices
of values together. This allows moving the players and changing the
dates. There is no provision for changing the schedule during play.

**Why four is different.** Take three unrelated lower events. Put an
upper event over each of the three pairs, with no other comparisons.
This is the crown. Add a seventh event unrelated to all six. Use
one chain from each lower event to a different upper event above
it, and the singleton as fourth chain. The window construction
above, which works with any number of chains up to the application
of Theorem 1, gives an abstract four-line world with all arrivals.
The [unrelated event](CIRCLE-ORDERS.md#one-unrelated-event-and-infinitely-many-obstructions)
makes a realization over the circle impossible. Require both misses
on each incomparable pair. The [pattern program](HORIZONS.md#statements)
turns this into a read outcome. All its bits and helpers can use the
four source lines. Even an unlimited supply of moving parts on a
circle cannot produce that outcome.

## Can the paths be fixed once and for all?

**Theorem 4.** One fixed triple of smooth disjoint paths on the
circle realizes every finite strict history on three labelled lines.
The experimenter may choose the dates. No triple at rest outside a
bounded time interval and no triple with a common positive period
has this property, even for read outcomes.

**Making one triple.** There are countably many finite orders with
three named chains. Use Theorem 2, first proof, once for each, with
the same cyclic order of the three bodies. On each finite piece the
lifted paths $x_i(t)$ have a common speed bound strictly below one.
Make them constant before and after it. Smooth the lifts by averaging
with the same smooth nonnegative kernel of small compact support and
integral one. This keeps the speed bound and the inequalities
$$
                   x_A<x_B<x_C<x_A+1 .
$$
For small enough support every required strict comparison survives.

Place the pieces in order, with gaps of at least one time unit. Join
the constant ends across each gap by a convex interpolation of the
three lifts using one smooth cutoff constant near both ends. Make
the gap long enough to keep all speeds below one. The inequalities
are convex, so no bodies meet. This produces three smooth paths
on the whole time axis. The speed bounds can depend on the piece.
All signals arrive since the diameter is $1/2$. By
[CLOSURE, Theorem 1](CLOSURE.md#comparing-worlds) one fixed triple
therefore suffices for approximation of every three-line arrival
array, even with horizons, after separate clock changes. Exact
reproduction of *one* array in Theorem 1 is a different statement.

The triple can rest in the entire past before its first piece.
Reversing time gives a universal triple at rest for all sufficiently
late times, since the dual of a three-chain order is a three-chain
order. A single finite piece can also be joined back to its starting
positions to make a periodic triple. The obstruction below is to
one common period for the whole family of experiments.

**A lower bound on the time needed by a crown.** Its six comparisons
make an undirected hexagon. If the time span is at most $1/6$, the
sum of the lengths of six shortest spatial arcs along this hexagon
is less than one. Its winding number is then zero. Lift those arcs
successively to the line. They close up, preserve all six strict
reaches and can only increase distances on the unrelated pairs.
This would put a crown on the line, which is impossible.

On three stationary paths a crown cannot occur at any scale. Both
the three lower and the three upper marks must use all three lines.
An upper mark must hear its own lower mark, since reversing their
order or identifying the events is forbidden. Its second lower mark
comes from the next line in one cyclic order. The remaining lower
mark is missed. Summing the three strict arrival inequalities for
the chosen neighbors and comparing with the three misses would
make one directed tour shorter than its reverse. Stationary distances
are symmetric. Hence if the paths rest outside a bounded time
interval, every crown must meet that interval in its time span.
Use as many consecutive crowns as desired, all of each before all
of the next. Apart from at most two straddling the ends, each
costs more than $1/6$ inside the interval. This rules out eventual
rest at both ends.

### Why repeating the motion cannot work

Suppose all three paths repeat with common period $T>0$. Let
$G,H$ be the return times on $A$ after a signal goes respectively
$A,B,C,A$ and $A,C,B,A$, forwarding immediately. Both commute
with translation by $T$. For any positive power $F$ of either map,
$$
             |(F(s)-s)-(F(t)-t)|\le T.                 \tag{2}
$$
Translate $t$ into $[s,s+T]$ and use monotonicity.

For every positive integer $n$ a finite strict pattern on the
*same three chains* can force, at two different launches $s,t$ on
$A$,
$$
        G^{9n}(s)<H^{6n}(s),\qquad H^{9n}(t)<G^{6n}(t).
                                                        \tag{3}
$$
It can also force $n$ consecutive crowns strictly between
$G^{6n}(s)$ and $G^{9n}(s)$. In particular the chains must use
distinct paths. To require that a route ends before a mark, put
fresh intermediate marks along the route with a strict reach on
every leg. To require that it ends later, use a miss on every leg.
Monotonicity gives the required inequality. Conversely, given the
strict endpoint inequality, the intermediate marks can be chosen
just after or just before the true arrivals. Compare two routes by
bracketing one fresh mark between their ends. To include the crowns
use marks $p,q$ on $A$ with
$$
 G^{6n}(s)<p<\text{all the crowns}<q<G^{9n}(s).
$$
Here the inner signs require strict reaches. Record the local order
of all the marks in a witnessing experiment. Small perturbations
can remove any accidental ties.

For such an experiment, place the bodies at equal spacings and
rotate at speed $1/3$, first against the direction of $G$ and then
against that of $H$. Each stretch can be as long as needed. During
the first the legs of $G$ take $d=1/4$, those of $H$ take $2d$.
In units of $d$ from $s$, put
$$
 p=18n+1/4,\quad q=27n-1/4,\quad
 \text{comparison mark}=30n .
$$
The last mark lies between $27n$ and $36n$. For $0\le k<n$ put
three lower marks at $18n+3+5k$ and three upper ones $3/2$ later.
Each upper hears its own and one other lower. The gaps between
crowns and at either end exceed two units. Reverse the motion for
the second inequality. This gives a source with all signals arriving.

Add (3), subtract $G^{6n}(s)+H^{6n}(t)$ and apply (2). Then
$$
 (G^{9n}(s)-G^{6n}(s))+(H^{9n}(t)-H^{6n}(t))<2T .
$$
Neither term is negative. The first is greater than $n/6$ by the
crowns. Choose $n>12T$. This proves the impossibility, including
for read outcomes by the pattern program. $\square$

## What remains open

Can all three-chain orders be realized using ordinary Euclidean
distances, allowing the dimension to depend on the order? Equivalently,
are they all sphere orders? The [question of whether two spatial
dimensions suffice](https://trotter.math.gatech.edu/papers/143-Trees_and_circle_orders.pdf#page=9)
is stronger. Width three bounds the size of an antichain. The known
counterexamples at order dimension three need not have width three.
The argument here uses travel around a closed spatial dimension.

## Verification

[CircleChains.lean](../PhysicalMemory/CircleChains.lean) and
[CircleClocks.lean](../PhysicalMemory/CircleClocks.lean) prove the
results stated as `circle_three_chains`, `circle_three_reads` and
`circle_three_arrivals` in [Notes.lean](../Notes.lean). The
four-line obstruction, smooth fixed paths, counterexample at a
meeting and nonperiodicity arguments above are written proofs.

Run `./check.sh three_chains`. Its [integer check](../checks/three_chains_check.py)
builds coordinates for every partition into at most three chains,
up to chain names on a representative of each order through seven
marks. It verifies every pair using circle distance, and checks the
two speed and timing bounds in the repeating-path argument through
$n=100$. With `.venv/bin/python -B checks/three_chains_check.py --ten`
it also tests one partition of each order of width at most three
on eight, nine and ten marks. These are finite checks.
