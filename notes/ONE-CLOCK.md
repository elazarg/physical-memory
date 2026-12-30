# One short clock is enough

Give just one thread a clock. On each run it performs one operation
at each interior tick of an evenly divided time interval. The interval
can be as short as we like, **fixed once for all runs**. We can ask
for arbitrarily fine subdivisions in different programs. No other
thread has a clock. The only data are possible lists of read values.

* With ordinary time over a smooth connected closed space of dimension
  at least two, let the clock stay at rest **anywhere**. Its place
  and start date can change in each run. The results determine the
  space **including its size**, in the unit of the clock. Even
  inclusion of results between spaces of equal dimension forces an
  isometry. This includes the round sphere. With equality of
  answers, even [four equally spaced instructions](FOUR-TICKS.md)
  at a single fixed spacing suffice for this static case.
* On a spatial circle the conclusion fails. If a signal takes longer
  than the clock interval to go around the circle, the results give
  no further information about the circumference.
* For a smooth closed universe whose distances can change with time,
  mark a short timelike arc for the clock in each history. Use that
  same arc every time. In equal spatial dimensions from two up,
  inclusion of results forces a conformal diffeomorphism carrying
  the first arc to the second with every tick in place. There is
  **no curvature test** and the changes need never repeat. In a
  sufficiently small chart, even [four disjoint time windows](FOUR-TICKS.md#four-instructions-when-the-geometry-changes)
  on that arc suffice for the unmarked conformal geometry.

All other parts may move freely. All signals arrive. All statements
compare the sets of possible answers to all finite questions. The
other parts of a trial may range over the full history, long before
or after the clock runs. This is a written research proof.

The reason is local. A nearby event has two readings on the clock,
the last time news could leave for it and the first time news could
return from it. In every small open region near the clock we can
find two events whose intervals of readings are strictly nested.
No limit of copies can put those two events in causal order.
This prevents a whole region from shrinking to a point or a light
ray. A separate argument propagates that conclusion.

## The changing case

Take the histories of [CHANGING](CHANGING.md#what-counts-as-the-same-experiment).
Thus $g=-dt^2+h_t$ on $\mathbb R\times X$, where $X$ is smooth,
connected and closed and $0<h_t\le H$ for a fixed Riemannian
metric $H$. Use the corresponding notation for the target $k$ on
$\mathbb R\times Y$. No equality of their bounds is assumed.
The spatial dimensions are the same $d\ge2$.

Choose smooth future timelike arcs $\gamma,\eta$ in the two histories,
each parametrized by $[0,L]$ with $L>0$. They can be parametrized by
proper time, but the proof only uses the parameters. The special
thread issues its $2^n-1$ operations at the points with parameters
$jL/2^n$, $0<j<2^n$, for some positive integer $n$ specified by the
program. Every other issue is free subject to program order. Use
ordinary [read and write semantics](README.md#the-experiment).

**Theorem 1.** The following are equivalent.

1. Every such program outcome possible with $\gamma$ is possible
   with $\eta$.
2. The same inclusion holds just for bits written once and read
   at most twice.
3. There is a time-orientation-preserving conformal diffeomorphism
   $F$ of the whole histories with $F(\gamma(u))=\eta(u)$ for
   every $0\le u\le L$.

Consequently one inclusion gives equality. Condition 3 gives 1 by
moving the entire experiment by $F$. The first landing on a line,
visibility, forwarding and all per-register orders are preserved.
If paths are required to be vertical outside bounded intervals,
extend the finite pieces that contain the issues and landings.
Condition 1 gives 2. We prove the remaining implication.

### Putting the clock into a program

Take a finite list of events with no null pairs, including some
interior dyadic marks on $\gamma$. Ask for every timelike precedence
and both misses for each spacelike pair. Use one thread for all marks
on the clock and one free thread per other event.

Use [the helper construction](HORIZONS.md#statements). For a strict
reach write 1 just after the first mark and read 1 just before the
second. For a miss a helper writes a fresh 1. Read it just before
the first mark and read zero just after the second. In the given
placement a register for a reach can sit with the writer, and a
helper bit can land just before its first read. All required signs
are strict, so the operations can be assigned distinct times on
each thread in the indicated gaps.

On the clock use a fine enough dyadic subdivision to put all such
operations strictly on the indicated sides of their marks. Fill
each unused tick with a write to its own unused bit. A successful
copy puts the clock marks on $\eta$ at the **same parameters**.
On a free thread take the mark between the two groups of operations.
A confirmed reach gives a strict precedence between the marks. News
already seen before one mark and still missing after another rules
out even a causal path from the first to the second. Comparisons
within the clock are automatic. This proves finite copying with
the stated bits. No equality between a signal arrival and a tick
is tested.

### Taking a limit

Take a countable dense set of source events containing the interior
dyadic marks with no null pairs. Start with all those marks and
choose the other samples successively in a countable basis, avoiding
countably many closed cone boundaries of empty interior. Copy growing
finite prefixes. Each sample stays within a bounded target time
interval. Connect it to a fixed tick by finitely many spacelike
steps among the samples. This is possible since nearby events have
a common spacelike neighbor and the source is connected. Each step
costs at most the diameter of the target background metric in time.
Use compactness of space and take a diagonal limit $f$ on the samples.

Write $\ll$ for timelike precedence and $\le$ for its closure
including equality. If $p\ll q$ then $f(p)\le f(q)$. If $p,q$ are
spacelike their images cannot be timelike related. These weak
statements are all that compactness alone gives.

Say an open set is **regular** if $p\ll q$ for samples in it implies
$f(p)\ll f(q)$. Here is a useful criterion.

> If a timelike sample pair loses strictness, some nonempty open
> diamond between the samples has its samples mapped to a point or
> a single null segment. Thus in a causally convex open set it suffices
> for regularity to exclude both kinds of collapse on every open
> subregion. In particular it suffices to find two samples with
> causally incomparable images in every open subregion.

Indeed if a timelike pair lost strictness, insert many successive
timelike samples between it. No intervening pair can have strictly
ordered images, by push-up. Two successive images are as close in
target time as desired. A uniform speed bound on this compact slab
puts the whole target diamond between them in one convex normal
chart. There it is a point or a single null segment. Every sample
in the open source diamond between this pair has image in that
totally ordered set. This proves the assertion and its two sufficient
conditions for regularity.

### Two readings give a regular open set

Work near an interior point of the clock in a small causally convex
normal neighborhood. For a point $p$ close to the clock and off it,
let $r(p)$ and $a(p)$ be the parameters of the two nearby light
contacts, with
$$
                     \gamma(r(p))\le p\le\gamma(a(p)).
$$
These are the two readings in the
[radar method of Perlick](https://arxiv.org/abs/0708.0170).
For clarity, choose an open patch between two nearby ticks and off
the clock. Each cone boundary crosses the arc just once there by
timelikeness. The readings are smooth. Differentiate the squared
interval at each crossing. Its derivative along the clock is nonzero,
and the covectors at $p$ are nonzero multiples of the two null
directions, lowered with the metric. They are independent. If the
directions agreed, the arc endpoints of this light trip would be
connected by a single null geodesic inside the normal neighborhood,
although they are timelike related.

By the submersion theorem and density, in any smaller open set take
samples $p,q$ with
$$
                  r(p)<r(q)<a(q)<a(p).
$$
Choose two ticks in the first gap and two in the last. The first
pair is before $q$, the last pair after it. All four are spacelike
to $p$. Their images stay strictly ordered on $\eta$. Thus $f(q)$
is **strictly** after the first tick and strictly before the last,
using the intervening ticks. Neither holds for $f(p)$. Either causal
ordering of $f(p),f(q)$ would contradict one of these facts. This
gives the criterion.

### How regularity travels

This step needs no clock. It works for any limit $f$ satisfying the
two weak implications above. Suppose a point $y$ has a regular
neighborhood and a point $z$ is just before it on a short light ray.
Work in a causally convex normal source chart containing that ray.
Choose a small regular open set $B$ around $y$ and a neighborhood
$V$ of $z$ so that each future light cone from $V$ crosses $B$ in a
smooth patch away from the vertex.

In any nonempty open subset of $V$ take a point $w$. Choose two
points $b_1,b_2$ in $B$ on different generators of its future cone.
They exist since $d\ge2$. The two null covectors at $w$ are
independent. Perturb $w$ slightly to get samples $p,q$ in the
given open subset with the following relations, also perturbing
$b_1,b_2$ to samples inside $B$.

| | $b_1$ | $b_2$ |
|---|---|---|
| $p$ | strictly before | spacelike |
| $q$ | spacelike | strictly before |

Indeed the two signed squared intervals have independent differentials
at $w$, so both indicated open sign regions occur arbitrarily close.
For the first precedence insert another sample in $B$ between $p$
and $b_1$. Its image is strictly before $f(b_1)$ by regularity of
$B$, so $f(p)\ll f(b_1)$. Similarly $f(q)\ll f(b_2)$. The misses
therefore force $f(p),f(q)$ to be causally incomparable. The
criterion gives regularity near $z$. Reverse time for the other
direction.

Broken short light paths reach every point. In a chart flow along
$d+1$ independent smooth null geodesic fields, obtained from local
initial data on a spacelike slice. Their successive flows have
invertible differential in the time parameters at zero. Thus each
accessibility class is open, and connectedness suffices. We have
regularity locally everywhere.

Subdivide a timelike path and use dense samples to preserve every
strict precedence strictly. If spacelike samples had causally
ordered images, moving the earlier one a little into its past
would contradict preservation of the miss. We now have one strict
placement of the countable set. The [extension argument](CHANGING.md#keeping-the-same-events-between-tests)
gives a conformal diffeomorphism. Continuity preserves the entire
marked arc including the two ends. This proves Theorem 1.

In particular the two analytic histories of [CHANGING](CHANGING.md)
can be told apart with one short clock, on any chosen arcs. In
changing universes the clock need not determine the conformal factor
away from the arc. For example, start from ordinary time and make
the change $t\mapsto s(t)$ with $s'(t)>0$ equal to one on the arc
and outside a larger interval. Use $-ds^2+s'(t(s))^2 h$ in the
second history. The map preserves the clock, with a nonconstant
conformal factor if $s'$ varies.

### An unmarked clock in a periodic target

Suppose the target spatial metric repeats with some fixed period.
In each history the clock can run at any fixed spatial coordinate
for time $L$, choosing the place and date afresh for each program.
Every source answer is possible in the target exactly when **for
each source clock interval** there is a conformal diffeomorphism
of the histories taking that parametrized interval to some allowed
target interval. No repetition is required of the source.

Indeed, fix the source interval. In each copy shift the target
date into one period by an isometry. Pass to a subsequence for
which the dates and sites converge. The limiting clock is still
vertical with all its ticks in place, so the proof of Theorem 1
applies without change. The converse transports the entire run
by the corresponding map. This removes the curvature test in
[REPETITION](REPETITION.md) when such a clock is available.

## Ordinary time and fixed shape

**Theorem 2.** Over smooth connected closed Riemannian spaces of
the same dimension $d\ge2$, let the clock run at rest for $L$ units
of ordinary time. For **any** fixed $L>0$, inclusion of its possible
read outcomes is equivalent to isometry of the spaces. This holds
both with a given site in each space, in which case the isometry
must carry one site to the other, and with sites chosen freely in
each experiment. Start dates can be free in both versions.

With prescribed sites translate the start dates to zero and apply
Theorem 1. For free choice fix any source site. In the diagonal
limit for the target pass first to a convergent subsequence of the
clock sites, using compactness. The limiting clock is still vertical
with all its ticks in place. Thus in either case we have a conformal
diffeomorphism $F$ carrying $(t,x_0)$ to $(t,y_0)$ for $0\le t\le L$.

For any event $(t,x)$ with $0<t-d(x,x_0)$ and $t+d(x,x_0)<L$
the two light contacts on the clock occur at $t\pm d(x,x_0)$.
The image has the same two readings. Their midpoint gives its time,
so $F$ preserves the time coordinate on this open diamond. Its
differential therefore sends spatial vectors to spatial vectors.
The time direction, perpendicular to them, goes to the time direction
with coefficient one. This also makes the conformal factor one in
the diamond.

For small $u$ let $\tau_u$ denote time translation by $u$ in either
space. The two maps $F\tau_u$ and $\tau_u F$ agree on a nonempty
open part of the diamond by the differential just computed.
They agree everywhere by the following observation.

**Observation.** A chronological automorphism fixing a nonempty
open set pointwise is the identity in spacetime dimension at least
three. Here the spacetimes are connected and globally hyperbolic.
At a point in the closure of the open fixed region the map fixes
the point by continuity. Take a causally convex normal neighborhood
of it and a smaller chart mapped inside that neighborhood. A fixed
open patch in the smaller chart propagates along short light rays.
Indeed a nearby point joined by light to the patch lies on two
different light rays each with a segment in the patch, by variation
of the direction. Both rays must be preserved, since the map sends
null segments to null segments and fixes those subsegments. They
intersect in just that point in the normal neighborhood. The same
works for every sufficiently close point. Broken short light paths
fill the smaller connected chart as above. The open fixed region is
therefore closed. Apply this to $(\tau_u F)^{-1} F\tau_u$.

Small translations generate all translations. Consequently
$F(t,x)=(t+c(x),\phi(x))$. The time direction has unit length in
both, so the conformal factor is one everywhere. Orthogonality to
the time direction gives $dc=0$ and the clock gives $c=0$.
Thus $\phi$ is the required isometry. Its converse is immediate.

The same conclusion about absolute size holds for **equality**
without prior knowledge of the dimensions, both at least two.
A dyadic clock mark gives the [one-event dimension test](CHANGING.md#a-single-reference-event-brings-back-dimension).
With free sites and dates in a static product the relevant bounded
slab is still compact after translating the mark to time zero.

## Why the circle is different

With a clock at rest for time $L$ on a circle of circumference $C$,
the answers determine precisely $\min(C,L)$. If $C<L$,
two marks a time $s$ apart admit an event spacelike to both
exactly when $s<C$. Necessity follows from the diameter $C/2$.
Sufficiency uses the opposite point at the middle time. Dyadic
gaps and the program construction recover the threshold.

For any two circumferences $C,C'\ge L$ take a finite run. Choose a
strictly increasing smooth bijection $f$ of the real line with
$f(u+C)=f(u)+C'$ and $f(u)=u$ on a closed subinterval of $(0,L)$
containing all the ticks of the run. For instance choose a positive
smooth $C$-periodic derivative equal to one on that subinterval
with integral $C'$ over a period, then adjust the integration constant.
Its construction is possible since the interval is shorter than both
circumferences. Center the clock at place zero. In null coordinates
$t+x,t-x$ apply $f$ to both. The rule descends to the cylinders since
the two lifts change by opposite periods. It gives a conformal
diffeomorphism preserving all ticks of the run, so all read outcomes
copy both ways. The map may depend on the run if one circumference
is exactly $L$.

## Scope and next questions

The distinction is between arbitrarily fine subdivisions of **one**
fixed interval and a single subdivision. The proof also works when
each scheduled tick may move within a window of less than a quarter
of a tick spacing. Use enough extra ticks next to each comparison
mark for all scheduled operations to remain on the intended sides.
The windows shrink with the spacing. This asserts nothing about
fixed absolute timing error.

[The finite check](../checks/one_clock_check.py) exercises the clock
program, nested readings, the two-probe argument and the sharp
circle cutoff. Run `./check.sh one_clock`. The compactness and
geometric arguments are on paper. For related reconstruction from
countable orders see [PRIOR](PRIOR.md#finite-patterns).

For fixed shape [FOUR-TICKS](FOUR-TICKS.md) gives a sharp count
of timed instructions. For changing geometry, four fixed nearby
events suffice for the full causal order. Would three suffice?
Can finite timing resolution yield a quantitative version with
controlled geometry?
