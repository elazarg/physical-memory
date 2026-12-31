# Which directions would change the theory?

**I would start with what one clock buys.** For a smooth closed space
of fixed shape in at least two dimensions, time just four instructions
on one stationary thread. Other instructions are unrestricted.
The set of all possible read answers now gives the **absolute size**
as well as the shape. Three timed instructions can fail. Within a
short enough interval, even four disjoint time windows suffice.

In a changing universe, even fixing every laboratory in advance can
leave every finite order possible. Keep just one event fixed across
experiments and the spatial dimension can be recovered. Keep four
short windows on one observer's life and the whole causal geometry
comes back under the bounds below.

For knowledge, start with [two readers comparing notes](POOLING.md).
They can force as many dates as there are intended readers, even
for one bit in the Euclidean plane. The same problem leads to
[sharp bounds for covers of a sphere](SPHERE-COVERS.md).
Even without pooling, [the cost in bits](BIT-COST.md) detects
the shape of that sphere.

For the quantum question, put [seven labs on a circle](CIRCULAR-STATES.md).
Keeping all messages possible and keeping the probabilities
identical give different answers. Whether the tested five must
be consecutive matters too. The causal order is the same for
bits and qubits. Allow storage to grow and the question becomes
which sets of labs can see [maximally mixed states](MARGINALS.md).
The construction gives an [exact capacity formula](MATROID-ERASURES.md)
for recovering a quantum state after specified losses.

Two other directions are the cost of measuring one shape parameter
and what three observers can do in flat space.
For a memory-model experiment I would start with the unread register
below.

This guide follows the questions in the [papers](../papers/README.md),
the [overview](THEORY.md) and the earlier notes through the later
arguments. [The index](README.md) gives the results topic by topic.
Here the point is to choose between the remaining questions.

**Conventions.** Unless specified, the data are which finite lists of
read values are *possible*, with locations, timelike paths and dates
chosen afresh. Signals arrive in the static products and changing
examples below. For a finite order all comparisons are strictly
timelike and unrelated pairs spacelike. [The translation](HORIZONS.md)
between orders and reads also handles horizons. One event can take
many operations to test. An oracle for impossibility is much stronger
than a finite sample of runs.

## 1. Keeping a place, an event or a clock fixed

Under ordinary time over a [smooth closed space](RECONSTRUCTION.md),
all finite answers determine the space up to scale. In spatial
dimension at least two the following adds just enough timing to
recover that scale.

**[Four ticks](FOUR-TICKS.md).** Choose any $s>0$ once and for all.
One thread, at rest anywhere, issues at $0,s,2s,3s$ on its clock.
A write lets us put a free event after a tick. A read lets us put
one before it. Off the round sphere two ticks suffice. On round
spheres, conformal changes of coordinates can match any three
ticks within one great circle trip. A fourth gives a cross ratio
that depends on the radius. Alternating the four instructions and
then reversing those choices in a different program bounds it from
both sides. The proof also handles many trips between ticks.
Within a sufficiently short interval, even the single sequence
**write, read, write, read** with the same four disjoint closed
time windows in both worlds suffices. The clock has to stay at
rest. One needs all possible answers as the other operations vary.
The **number of untimed operations** is unbounded. This leads
to the measurement question below.

When distances change, even recovery up to scale can fail in
two different ways.

* **Recurrence.** Let a circle grow and shrink in two rhythms next to
  a fixed sphere. At an irrational frequency ratio, waiting can bring
  either history arbitrarily close to the other on any bounded time
  interval. A finite list of strict inequalities survives the error.
  [Two analytic examples](CHANGING.md) agree on every finite answer
  although the Weyl tensor vanishes somewhere in only one of them.
  Even their entire causal orders differ. Both satisfy the dominant
  energy condition for the effective stress tensor. One consistent
  countable record, or [probabilities of finite orders](CHANGING.md#what-sampling-would-add)
  under independent full-support sampling with positive continuous
  density, can distinguish them.
* **Experiments escaping to later dates.** In dimension three and up
  any connected closed smooth space admits one history realizing all
  finite orders. In [one construction](FIXED-LABS.md) the labs can be
  at any prescribed distinct sites, one per chain. Even a proposed list
  of relative times respecting the order works after a common shift
  and rescaling. This works even with [analytic metrics](FIXED-LABS.md#an-analytic-universal-history)
  on spheres of different dimensions. It uses no energy restriction.
  Yet requiring events
  to be spacelike to the **same reference event** in every trial
  confines them to a compact time interval. [Enough consecutive
  copies](CHANGING.md#a-single-reference-event-brings-back-dimension)
  then force a local test and recover dimension. A fixed site alone
  supplies no such interval. [Surfaces](SURFACES.md#when-the-surface-changes-with-time)
  already retain their topology with unmarked tests.

**A clock in a changing universe.** Schedule just one thread at
uniform ticks in the same short interval. Let the number
of ticks grow across tests. Other parts can move and can run outside
that interval. [ONE-CLOCK](ONE-CLOCK.md) gives a written proof for
the bounded closed histories above in equal spatial dimension at
least two. Inclusion of the possible read values now gives a global
conformal diffeomorphism matching the marked clock arcs pointwise.
Near the clock, two events with strictly nested send and return
intervals cannot be copied onto a single light ray. Two independent
light directions carry that conclusion to the rest of spacetime.

To recover the causal geometry alone, [four windows](FOUR-TICKS.md#four-instructions-when-the-geometry-changes)
on each fixed arc suffice. Use the same write, read, write, read
sequence, with the outer diamond inside a causally convex normal
chart in each history. The two outer instructions confine a
region to the chart. The inner two ensure that a pair of events
there remains strictly timelike in the limit. Could three suffice?
If the target repeats, a sufficiently short clock can stay at rest
at a different site and date in each run. In one spatial dimension
a static circle of circumference $C$ shows exactly $\min(C,L)$ to
a clock at rest with arbitrarily fine ticks for time $L$.

**The next experiment.** In the two-rhythm family compare phases
$0$ and $\pi/\sqrt2$. [The argument for repeating histories](REPETITION.md)
says that the two sets of answers agree exactly at *irrational*
ratios. The frequency ratio itself is recoverable. No fixed budget
suffices to separate the rational cases on any open interval.
Exhibit one explicit distinguishing order at ratio 2, then ask how
its size must grow with the denominator. The present existence proof
goes through a dense sample and compactness. It gives no size.

**The structural question.** Does inclusion of finite orders into a
periodic target of equal dimension imply conformal equivalence? There
is a proof for the bounded closed histories of [REPETITION](REPETITION.md)
when at one source event the Cotton tensor is nonzero in two spatial
dimensions, or $W_{abcd}W^{abcd}\ne0$ in higher dimensions. The
remaining cases include waves for which the latter scalar vanishes.
For an arbitrary changing target there is no such implication.
One can separately ask how much universality survives a specified
energy condition. The two analytic examples alone do not give
universality.

## 2. How much does a bit of geometry cost?

In every fixed dimension $d\ge2$, **one negative answer** identifies
the round sphere among smooth connected closed spaces with ordinary
time. [A construction](ROUND-DIMENSIONS.md) takes 41 events on a
surface and 34 in three dimensions. The corresponding programs take
606 and 432 operations using read values alone. These are upper
bounds. Lean checks the [original 35-event proof](ROUND.md)
and the [34-event restriction](../PhysicalMemory/RoundTest/Shorter.lean).
A second order suffices to pick out the [Minkowski outcomes](STATIC.md)
among complete connected spaces in each such dimension.

**[A one-question penalty for measuring a radius](TICK-COST.md).**
Fix four ticks a second apart. Take a round sphere of known
dimension $d\ge2$ with radius between one and two light seconds.
Finding any interval of width $2^{-b}$ containing the radius
takes **exactly $b+1$** adaptive yes-or-no possibility questions
for $b\ge1$. Finite programs give a dense set of thresholds, but
no program can put a boundary exactly at $3/2$. The constraints are
algebraic in the tangent of the half-angle traversed between ticks.
At any algebraic radius that tangent is transcendental. The total
operation cost is at least $(1/(4d)-o(1))b^2/\log_2 b$ in the
worst case. The present algorithm searches for tests by enumeration.
Let the spacing change between tests and **one fixed program**
suffices for all accuracies. Dyadic settings with $b+O(1)$ bits
of precision reduce the operation cost to $\Theta(b)$, still with
$b+1$ questions. Exact real settings permit exact bisection in
$b$ questions. The precision of the control is a resource here.

**Measuring a shape parameter without a clock.** Take a flat torus
with side lengths $1,r,r$ for $1\le r\le2$. Write $W(2^{-b})$ for
the worst size of a smallest order separating a given pair at least
$2^{-b}$ apart. [The bounds](RESOLUTION.md) leave an exponential gap.

$$
  (1/3-o(1))\,b/\log_2 b \ \le W(2^{-b})\le O(2^b).
$$

Locating an unknown $r$ to that accuracy takes between $b$ and $b+3$
adaptive yes/no questions, but at least
$(1/6-o(1))b^2/\log_2 b$ **events in total** in the worst case.

**Best quantitative target.** Can a rational threshold with
denominator $q$ for the ratio of injectivity radius to diameter
be tested in $O(\log q)$ events? That would give $O(b^2)$ total
cost. The current construction counts successive trips. The
[hardness results](HARDNESS.md) suggest looking for arithmetic
encoded by incidences. The obstacle is to keep the intended lengths
in *every* realization, with strict comparisons, unknown scale and
possible shortcuts around a loop. A lower bound for a particular
way of comparing trips would leave this question open.

Two wider questions are worth keeping distinct. Which other shapes
can a single negative answer isolate? And with fixed dimension,
bounded curvature, a lower bound on injectivity radius and normalized
diameter, can one bound the size of a test separating shapes at a
given distance? Without regularity bounds [agreement through any
budget](ONEPOINT.md) can conceal topology and dimension.

**A sharp distinction for dimension.** With freely chosen events,
a bound on the Lipschitz constant of the first derivatives suffices
for dimension recovery. In dimension at least three all smaller
Hölder exponents at once still allow every finite order. The
[construction](REGULARITY.md) can be arbitrarily close to any given
smooth metric in a prescribed $C^{1,\alpha}$ norm with $\alpha<1$.
It is smooth away from one point and even twice differentiable
there. Does full recovery up to scale extend to $C^{1,1}$ metrics?

## 3. What three observers can do

On a spatial circle the [criterion](CIRCLE-ORDERS.md) fits in a line.
Arrange the names of the events clockwise so that whenever $a<b$ and
$z$ is unrelated to both, the three occur as $a,b,z$. One list has to
work for *all* the triples. It records where light rays cross time
zero. The connection is to [Athanasiadis's labelled orders](https://doi.org/10.1006/jcta.1997.2793)
and Shi posets, answering a question raised in the
[causal-set literature](https://arxiv.org/pdf/0706.0375#page=12).

Every order covered by three chains passes. [Three moving bodies on
one circle](THREE-CHAINS.md) can copy every finite read outcome on
any three physical lines, even with horizons in the source. Four can
fail. With bijective arrivals and no triple meeting even the six
arrival maps can be copied at once, after changing each clock.
The criterion and three positive statements are [in Lean](../papers/LEAN.md).
One smooth triple of paths suffices for all finite tests with free
dates, but no periodic triple does. This last distinction has a
written proof.

**The outstanding flat-space problem.** Can Euclidean space of some
dimension do the same for finite orders on three chains? Signals on
a spatial circle follow arcs. Embedding the circle in a plane allows
shortcuts. A promising test is to look at three-chain orders requiring
many changes in which direction wins around the circle. The stronger
[plane question](https://trotter.math.gatech.edu/papers/143-Trees_and_circle_orders.pdf#page=9)
and the question for arbitrary dimension should be kept separate.
Width three and order dimension three are different hypotheses.

**The algorithmic problem.** Checking a proposed list is cubic. Can
one find one in polynomial time for a *complete* order? The
[NP-completeness proof](HARDNESS.md#on-a-spatial-circle) for a partial
pattern or a read outcome does not settle it. Only seven of 2,045
orders on seven events fail, up to isomorphism. [Even crowns with
one extra isolated event](CIRCLE-ORDERS.md) give infinitely many
minimal failures.

## 4. Where a memory-model experiment can help

All registers start at zero. Each write waits for its acknowledgment.
Reads use what is already in view.

| First thread | Second thread |
|---|---|
| write 1 to $x$ | write 1 to $y$ |
| write 1 to $z$ | write 1 to $z$ |
| read $y$ | read $x$ |

Delete the middle row. With separate register sites both reads can
return zero, since each writer can sit at its own register. Restore
the row. Now whichever write to $z$ lands second relays news of the
other thread's first write back before the final read. **Nobody reads
$z$, yet both zeros are impossible.**

[REPLIES](REPLIES.md) specifies the fence and atomic-update convention,
gives a graph test with free choice of a network, and recovers the
FIFO store-buffer model at one bank. The extra instructions change
program behaviour while preserving the comparison of worlds by
completed tests. Does this still hold when the next issue must occur
*immediately* on receipt? Equality then matters. On actual hardware
one first needs a reason to identify a fence with this particular
acknowledgment rule. [The hardware observations](LIMITS.md) do not
establish it.

**The main question about laws** remains the one in [AXIOMS](AXIOMS.md).
For free motion in $d\ge2$, can the [six laws](LAWS.md), Regroup and
Share events be supplemented by finitely many forbidden patterns and
rules adding boundedly many events, with no auxiliary labels, to force
exactly the Minkowski outcomes? [At rest](SHARE.md) and [on a line](LINE.md)
there are finite descriptions. A rule quantifying over [all events](ALL-EVENTS.md)
has much more power. So does the geometric prior in the two-order
result above. To disprove the short-rule conjecture one needs
countermodels passing the extension requirements too.

## 5. Knowledge with a fixed apparatus

The [replay theorem](KNOWLEDGE.md) compares worlds as finely as read
values do. Within one apparatus the schedule is fixed across all
assignments to the write slots, and *exactly* the same distinctions
must be available to each player at each cut. On transfer to another
world, lines, register sites and dates can all change. Skipping a
write or changing a path is a different game.

This suggests fixing the apparatus and charging for resources.

* With all combinations of choices possible, iterated knowledge
  collapses to common knowledge once the nesting has visited all the
  relevant players. For two players, $K_AK_B$ suffices. Merely having
  both know a fact need not suffice. Excluding combinations can give
  arbitrarily long finite hierarchies at the same sites with longer
  words. For two players the exact condition for collapse on all facts
  is commutation of their indistinguishability relations.
* The [minimum number of release dates](RELEASES.md) detects the
  existence of shortest paths. Among proper metric spaces the greedy
  rule is always optimal for deterministic transmission of one bit
  exactly on geodesic spaces. For private coins without pooling the
  metric criterion changes. With a fixed pool bound, either every
  finite request works at zero or the minimum number of dates is
  [unbounded](POOLING.md#one-date-or-arbitrarily-many). On the
  [line](POOLING.md#the-exact-tradeoff-on-a-line) the exact price of
  saving a date is known for independent words. What happens for
  arbitrary partitions of one input?
* For a real Banach space and $k\ge2$, universal one-date delivery to
  pools of size at most $k$ is equivalent to $T_k=2$. One separable
  space gives the [least possible radii](SPHERE-COVERS.md) for all
  larger finite numbers of balls. Can one equivalent norm on $\ell_1$
  realize all these radii for a fixed $k$?
* With one informed sender, private coins and one bit intended for
  each reader, the [worst minimum site count](PRIVATE-BITS.md) in
  three dimensions with different deadlines is $\lfloor n^2/4\rfloor$
  for $n\ge7$ feasible readers. In the Euclidean plane it lies
  between [$2n-2$ and $O(n^{4/3})$](BIT-COST.md#sites-in-the-euclidean-plane).
  Can all the open lenses of $n$ pairwise crossing parabolas
  with distinct leading coefficients be pierced by $O(n)$ points?
* With a fixed launch at zero the [worst minimum in bits](BIT-COST.md)
  in the Euclidean plane is $\binom n2+1$. With one date per reader
  it is $n$. What is the exact price of a date limit? On the line,
  [contiguous pools](POOLING.md#interval-audiences) cost nothing
  extra. Pairs with a gap can force private channels.
* With $n\ge3$ senders and [one reader for each omission](KNOWLEDGE-COST.md#one-reader-of-everything-and-one-for-each-omission),
  the cost of disclosing the parity of half an even input sum
  drops from $2n-1$ classical bits with shared randomness to $n$
  with one common quantum source. [Arbitrarily many entangled
  pairs](SOURCE-SIZE.md) leave the classical cost unchanged.
  On five senders a network of two triples takes eight bits,
  whereas a triple followed by two pairs in a chain takes nine.
  [Trees of sources](SOURCE-SIZE.md#counting-the-bits) have an exact
  formula. [Four labels at a two-bit sender](FOUR-LABELS.md)
  give the cost for one large source and arbitrary pair attachments.
  With senders on the edges of a simple graph and sources at its
  vertices, a [connected vertex cover](FOUR-LABELS.md#senders-on-edges)
  gives the optimum. Are connected covers always optimal, even
  with larger overlaps? Must the separating senders alone pay
  an extra bit for each
  [group cut off from the source](SOURCE-SIZE.md#separating-several-groups-at-once)
  if some groups contain only senders using at least three bits?
  For three senders, removing the requirement
  that each pair of messages keep the reader ignorant removes
  the advantage.
* A family of [remote switches](SWITCHES.md) can select the basis
  for a measurement on an unknown input. On a tree of independent
  quantum sources all rates follow from one linear program. What
  are the simultaneous prices on networks with cycles? For at
  most one switch on, [the source prices alone](LINKING.md)
  are exactly the cut bounds on any network. On a cycle both
  prices are known with one Bell pair per edge and two input
  qubits, even when any nonempty set can switch. With free
  hidden coins, [hiding the setting](PRIVATE-SWITCHES.md)
  while revealing nothing after any omission costs half a bit
  extra above one per input qubit on triangles at half-qubit
  budgets. Can extra storage eliminate this penalty? With two
  independent groups, which controllers can realize their
  individual savings simultaneously?
* If the same helper measurements must serve many possible
  divisions into teams, [count the crossings](LINKING.md).
  For pure stabilizer states the largest number of pairwise
  crossing splits gives the exact worst-case copy threshold.
  With one helper holding $m$ qudits, $2m$ copies suffice
  without even knowing the state. With several helpers holding
  $M$ qudits in total [at least $2M$ copies](LINKING.md#several-helpers-with-unknown-state)
  are necessary. This is sharp for three qubits however divided.
  Is it always sharp? Are
  fewer copies enough for independent Bell pairs on a graph?
* [Linear records](WIDTHS.md) can have prescribed dependencies
  using binary matrices even when every extension field fails.
  Dimension five is the least possible over every finite field.
  What is the minimum width of the four-plane example in odd
  characteristic? For the non-Pappus $q$-matroid the limits
  are now 9 and 40. For a direct sum, can the first successful
  matrix width grow faster than the ground dimension when all
  summands have scalar width two?
* For [promised subgroup sums](SUBGROUP-SUMS.md), minimum alphabets
  force a common GHZ state of dimension determined by which quotient
  maps extend. Even classically it can help to report multiple sums
  jointly. Three senders pay nine bits for two copies instead of ten.
  Is there an exact length region for every finite abelian group?
* [Small error](ROBUST-SUMS.md) on a uniform subgroup sum forces
  high overlap with the exact resource. The constant depends only on
  the subgroup size, even for arbitrary decoders. Is there a direct
  formula for the best constant? For [one bit](BINARY-SUMS.md) with
  an even sum modulo four it is known. Four laboratories are exceptional.
  What happens for a sum divisible by four modulo eight?
* If each independent source misses one laboratory, there is no exact
  common GHZ state. [Coherent voting](MAJORITY.md) on $n$ sources
  each missing a different laboratory loses only $\sqrt{2/(\pi n)}$
  to first order. This is optimal for arbitrary stabilizer states
  and generalized GHZ states on proper subsets even with extra
  qubit Dicke states on all laboratories. Can unrestricted sources on $n-1$
  laboratories approach the general $1/n$ loss bound? The question
  is open even for the order of the loss.
* With [several senders](SENDERS.md), even a sender ignorant of the
  inputs can be indispensable. In a [promised equality test](KNOWLEDGE-COST.md)
  with two fixed appointments, the classical cost is three fixed bits
  per sender with shared randomness. Prior entanglement reduces it to
  two. Paths and arrival times are identical. This is an operational
  reason to study quantum resources alongside the classical problem
  **once a communication budget is fixed**.

* For two quantum inputs and one simultaneous exchange of messages,
  [exact nonlocal computation](ALGEBRAIC.md) with finite resources
  reaches exactly the unitaries with algebraic entries in some local
  bases. For a projective measurement, both laboratories can just send
  classical records to an external reader under the corresponding
  condition on its effects. For two qubits the worst-case logarithm
  of Schmidt rank with classical messages is $\Theta(\log(d+h))$
  at degree $d$ and coefficient bit length $h$. What determines
  the cost of an individual phase? Is there a corresponding
  characterization for three or more laboratories?
* At [diamond error $\epsilon$](PRECISION.md) the number of shared
  qubits is of order $\log\log(1/\epsilon)$ for almost every fixed
  two-qubit gate, even with free classical messages. Exact protocols
  with bounded entropy and bounded expected message lengths exist
  for every two-qubit gate at infinite rank. Do the upper bounds
  extend to every fixed local dimension? Can one determine the
  leading constants or the cost of classical messages alone?
* With one sender, let the carriers be quantum. Test all groups
  of a given size. The [positive-rate threshold](LOCAL-STATES.md)
  for exact equality of all local probabilities runs from one
  half for bits to three quarters for qubits. Even a very small
  allowed relative error can change the rate discontinuously.
  A random subset gives a criterion for families described by
  budgets on overlapping groups. The unrestricted converse fails.
  What is the largest rate below the threshold?
* A single deadline in fixed Euclidean dimension brings the exact
  count of message bits within $O(\log n)$ of the rank bound.
  [Consecutive groups on a circle](CIRCULAR-STATES.md) give the
  sharp count for all lengths. The same construction recovers a
  quantum state after the loss of any specified consecutive block.
  For [two missing bits](OMITTED-PAIRS.md), the graph of allowed
  omissions gives both message counts. What happens with two
  longer separated arcs or with mixed carriers?

* With growing storage the [uniform reductions](MARGINALS.md)
  of a pure state obey just three rules. What is the smallest
  dimension realizing a given pattern? For the balanced cuts
  the exponential rate of the worst required block length is
  known within the qubit stabilizer class. Can general states
  use much less storage?
* Suppose the receiver knows which sites were lost. One can
  correct [any chosen list of $b$-site losses](MARGINALS.md#any-selection-of-erasures-at-the-boundary)
  and every smaller loss, with all other losses failing,
  at rate $n-2b$ when $2b<n$. Requiring only the successes,
  the [capacity](MATROID-ERASURES.md) is known for matroid
  bases, even with a second guarantee of every loss up to
  any smaller size. The [seven Fano lines](MATROID-ERASURES.md#the-seven-fano-lines)
  lie outside this class and give a sharp rate of $5/3$. What
  replaces the formula for arbitrary families?

## Other questions worth retaining

| Direction | What the later work changes | Next question |
|---|---|---|
| Free flight | [From a single event](FRAGMENT-SCALE.md), $d+3$ distinct velocities determine relative speeds almost everywhere for $d\ge2$. At $d+2$ an open set admits two speed tables. Five noncollinear velocities in the plane always suffice | Remove the exceptional configurations in higher dimensions, or find one. For [skew trajectories](PASSES.md) even the starting invariant needs work |
| A fixed table of delays | [Two threads and two registers](TWOBYTWO.md) can hide an interval of ratios even if every read source and landing order is known | Does symmetry of the delays restore identification? |
| Comparing closed spaces | [Inclusion](CUTPOINTS.md) in equal dimension forces similarity except possibly for the round source. [One great circle](EQUATOR.md) can carry all its finite tests in an arbitrarily small neighborhood | Which metrics can copy the sphere? Can [the test against all flat tori](LIFTS.md) also handle rotational holonomy? |
| A hidden interior | Without an energy condition a [changing interior](BOUNDARY.md) in spatial dimension at least three can realize every finite induced extension, preserving every travel time along the edge | How restrictive is the [energy hypothesis](HOLOGRAPHY.md) for other boundary shapes? |
| Small programs | With everything at rest, the [sphere against the plane](TABLE.md) takes 14–15 operations with last values, 14–17 with reads alone. [One read per thread](RECALL.md) radically changes what can be recovered | Settle 14 while keeping the observation convention explicit |
| What the detector measures | [Summed forces](NOTES.md), [visibility at a deadline](VISIBILITY.md) and [infinite runs](DIAMOND.md) change different parts of the experiment. For [diamond counts](DIAMOND-COUNTS.md) in three spatial dimensions, allowing mixed endpoints cuts the required order from three to two | How stable is recovery with finite timing resolution and a finite sample? |

The [companion manuscripts](../papers/FOLLOWUPS.md) develop the results
on knowledge, sphere covers, clocks, regularity, changing spaces and the cylinder.
The linked proofs are research drafts. [Lean coverage](../papers/LEAN.md)
identifies the exact formal statements. In particular the changing
histories, the clock results, extension of the sphere test to all
dimensions, fragment threshold and reply model rely on written
arguments. Their finite and symbolic checks
test parts of those arguments. [Earlier work](PRIOR.md) is relevant
to assessing priority.
