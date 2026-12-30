# The theory in one place

**The question.** Threads and registers are parts in a world where news takes time to arrive.
Programs read and write, and at the end we know only which values came back. What can programs
then find out about the world, and which behaviours are possible in it?

**The answer in short.** A program sees finite patterns of *who had heard of what*, and
nothing else. For parts at rest the patterns amount to the shape of space without its size.
For parts that move freely, they amount to the finite orders of events.
It matters whether the experiment must fit in a small neighborhood or can happen
anywhere. Two spacetimes with identical local geometry can have the least and the
greatest sets of global outcomes. For ordinary time over a smooth closed space
the finite outcomes recover the entire spatial metric up to scale, even
with free motion. Let the shape change with time and even dimension can
disappear. Six laws characterize which histories come from a world.

This page states the main results, says which are known, and lists what is left. Proofs are in
the notes linked. They were written and checked by programs and by AI models. No person has
read them all.

## What belongs to the theory

A weak memory model of the kind studied here has three parts.

| Part | Says | Settled by |
|---|---|---|
| World | which finite patterns of "has heard of" occur | the six [laws](LAWS.md#the-laws) |
| Memory | a read sees the latest landing in view, with forwarding of the thread's own pending writes | the [rules](README.md#the-experiment), the same everywhere |
| Architecture | where threads and registers may be | with free motion, one shared place gives [TSO](LADDER.md), and registers that travel with their only writers give [release-acquire](FORWARD.md) |

The theory is about the first part: patterns, the worlds they come from, and how programs
reach them. Sizes of the shortest tests, holography and hardware are applications.
Under a [round-trip rule for fences and atomic updates](REPLIES.md)
the comparison of worlds is unchanged for completed experiments.
The outcomes of a particular program can change even when the new
operations write only to a register that nobody reads.

## Eight statements

**1. Patterns are all there is.** For every finite pattern one program has a specified outcome
exactly in the worlds where the pattern occurs. Every possible outcome comes from finitely
many patterns. So two worlds allow the same outcomes exactly when they have the same patterns,
whether or not signals can fail to arrive. [PATTERNS](PATTERNS.md#statements),
[HORIZONS](HORIZONS.md#statements). Bits that are written once and read at most twice
[suffice](CLOSURE.md#comparing-worlds).

**2. Six laws describe all worlds.** A nonempty family of complete histories comes from some
world exactly when it obeys Order, Forget, Together, Company, In between and No last word.
None of the six can be left out. Sequential consistency is the least world, and the greatest
allows every partial order. [LAWS](LAWS.md#statements).

**3. At rest, programs see shape without size.** For symmetric metric delays, every outcome of
$X$ is possible in $Y$ exactly when every finite set of points of $X$ can be copied into $Y$
as closely as we like, up to scale. Two connected closed Riemannian manifolds with the same
outcomes are [rescalings of each other](COMPLETE.md#closed-spaces).
[COMPLETE](COMPLETE.md#statements).

**4. In motion, programs see arrivals without clocks.** The same holds with arrays of arrival
maps in place of distances, and changes of clocks in place of scale.
[CLOSURE](CLOSURE.md#comparing-worlds). When a spacetime is given and the parts move freely in
it, only its finite orders of events are left. [PATTERNS](PATTERNS.md#statements).

**5. Local and global experiments answer different questions.** In $d\ge2$ spatial dimensions
Minkowski space allows the [least](MOTION.md#size-and-extent) among smooth strongly causal
spacetimes. [TIDES](TIDES.md) tests for failure of conformal flatness in arbitrarily small
regions. In three spatial dimensions its 43-event order also occurs globally on a
[flat cylinder](CYLINDER.md). More strongly, [two locally isometric spacetimes](UNIVERSAL.md)
allow respectively just the Minkowski orders and every finite order. So over infinite spaces
even the complete set of global outcomes cannot decide whether the spacetime is locally
conformally flat. With ordinary time over a smooth closed space [it does](CLOSED.md). An order fits in arbitrarily small
regions exactly when any number of copies of it, one after another, can happen beside a single
unrelated event. More is true. **Two smooth connected closed spaces with ordinary time and the same finite
outcomes have [the same shape](COLLAPSE.md#only-regions-of-constant-curvature-can-be-shrunk), up to scale.** A dense enough experiment in a region of
variable curvature cannot be copied at arbitrarily small size. Magnification along a light ray
gives a plane wave. Time reflection in the static source forces that wave to be conformally
flat. If the curvature is constant
the experiments [recover the loops](SPACEFORMS.md) instead. On flat and hyperbolic quotients the key is to identify [all loops and their lengths
together](WINDINGS.md). On a spherical quotient even those lengths can lose information.
There one recovers the dimensions of the sets where rotations move points the least.

In each spatial dimension $d\ge2$ [one missing order](ROUND-DIMENSIONS.md)
already identifies the round sphere among smooth connected closed
spaces of that dimension. The bounds are 41 events for surfaces and
34 in three dimensions. Lean checks both the [original 35](ROUND.md)
and the [shorter 34](../PhysicalMemory/RoundTest/Shorter.lean).
In a [family of flat tori](RESOLUTION.md#one-complete-order-for-a-threshold)
one complete order compares the ratio of injectivity radius to diameter
with any given rational threshold.

The direction of comparison matters. In equal dimensions, if every outcome of a
variable-curvature space occurs in a second closed space, their shapes already agree.
But the [round sphere](EQUATOR.md) admits strictly fewer outcomes than some metrics
of variable curvature. Every one of its finite experiments fits arbitrarily close
to a single great circle.

**How much of this needs smoothness?** With any compatible length distance,
programs still [recover the topology of a closed surface](SURFACES.md).
From dimension three up, even the dimension can be hidden. Any prescribed
closed manifolds admit [smooth metrics agreeing through any given finite
budget](ONEPOINT.md). Allow one exceptional point on each and they can
agree on all programs. Among compatible length distances, copying every
finite metric up to scale and limits is [generic](GENERIC.md). These
assertions work both at rest and with free motion.

**How much does this need the shape to stay fixed?** With free motion
[two analytic histories](CHANGING.md) on the same closed space agree
on every finite program even though only one has a point where the
Weyl tensor vanishes. A suitable smooth history on any closed space
from three dimensions up admits every finite order. A single reference
event kept fixed between tests restores dimension in these examples.
Keep a [short clock interval](ONE-CLOCK.md) fixed on one observer,
allowing arbitrarily fine ticks. In equal spatial dimension at least
two, inclusion then forces conformal equivalence under the bounds
of CHANGING. With fixed shape, equality of read answers with
[four timed instructions](FOUR-TICKS.md) at any fixed spacing on
one thread at rest anywhere recovers the absolute scale too.
Three can fail on round spheres. The rest of the program can be
arbitrarily large. For both fixed and changing shapes,
[four disjoint windows](FOUR-TICKS.md#four-instructions-when-the-geometry-changes)
in a sufficiently short interval already suffice for the global
causal order. The special thread can always write, read, write,
read, in that order.

With four ticks a second apart and a round sphere of known
dimension at least two, [narrowing a radius](TICK-COST.md) between
one and two light seconds to width $2^{-b}$ costs exactly $b+1$
adaptive possibility questions for positive integer $b$. With
adjustable exact real spacing one can reuse one program for all
$b$ and bisect exactly in $b$ questions.

The [topology of a closed surface](SURFACES.md#when-the-surface-changes-with-time)
survives even with horizons and no such reference.
[REPETITION](REPETITION.md) gives a partial converse for periodic
histories. In one example the ratio of two frequencies is determined
but their relative phase disappears exactly for irrational ratios,
up to a choice of time origin.

**6. Space comes from saying who stands still.** With free motion, flat spacetime and
ordinary hyperbolic space with time have the same outcomes. In Minkowski space with
$d\ge2$, assume continuous timelike paths dense in an open region, unlimited clock
readings and finite constant delays. If signals take equal times both ways after
clock offsets, these observers find Euclidean or hyperbolic space
and nothing else. If the two directions may differ, there are four kinds. [STILL](STILL.md),
[FLOW](FLOW.md), [WIND](WIND.md).

**7. Flat space has laws, but no short list of prohibitions.** No finite list of forbidden
patterns gives flat space, at rest or in motion. [FLAT](FLAT.md). Laws that ask for more parts
or more events do: at rest by [sharing places](SHARE.md) and
[listening at any time](SPREAD.md), in motion by [counting events](COUNT.md). One sentence
about "before" [suffices](AXIOMS.md) if it may speak about all events at once.

**8. Specifying all comparisons can make the decision easier.** On a line, a fully specified
finite order with free motion is recognizable in polynomial time. Deciding partial patterns
and program outcomes is [NP-complete](HARDNESS.md#two-readers-per-triple) at rest or with free
motion, even with one write per bit in the program. This hardness
persists [on a circle](HARDNESS.md#on-a-spatial-circle). A fully specified
order over a circle has a [short certificate](CIRCLE-ORDERS.md).
Find one cyclic list of the events in which $a,b,z$ appear in that
direction whenever $a<b$ and $z$ is unrelated to both. In a Euclidean plane and higher
dimensions, deciding program outcomes is complete for the existential theory of the reals.
Even recognizing a two-level order with free motion is that hard. [HARDNESS](HARDNESS.md).

## What no program sees

| Hidden | It shows only if |
|---|---|
| how the clocks are set and how fast they run | we know that the parts are at rest. Then their pace is steady, and only the setting is hidden |
| the size of the whole arrangement | something of known size takes part |
| that two bodies move relative to each other | a [third one](CLOSURE.md#how-many-flashes-show-motion) takes part |
| that flat spacetime goes on for ever | an [infinite experiment](DIAMOND.md) is allowed |
| that a missing signal will never arrive | never, in a [finite outcome](TRIPLES.md#statements) |
| failure of conformal flatness, in general | the tests can be localized, or space is [closed with fixed shape](CLOSED.md) and all results are known |

## Who can know what by a deadline?

[Replaying exact knowledge](KNOWLEDGE.md) with freely chosen lines,
dates and fresh slots distinguishes worlds as finely as read outcomes.
Fix the sites of a sender and its readers instead. The ability to
[pool the records](POOLING.md) now matters. In the Euclidean plane,
with private coins, individual readers can always get exactly their
causally consistent views from parallel launches at time zero. Let
two compare their records and even one bit can take arbitrarily
many dates. In a normed space the threshold for this change is a
[covering number of the sphere](SPHERE-COVERS.md).

Even for individual readers, the [minimum number of bits](BIT-COST.md)
depends on the sphere. With a launch at zero, one private bit per
reader and free relay positions, the worst feasible cost for eight
readers in the Euclidean plane is 29 bits. Replace the unit circle
by a regular octagon and the cost falls to 23. With a square it is 14.
All counts allow different deadlines.

With [separate senders](SENDERS.md) the available shared sources
matter too. The [quantum comparison](KNOWLEDGE-COST.md) keeps the
arrival rules fixed. It separates what is attainable with unrestricted
finite words from the number of bits needed at a given deadline.

With one informed sender and one [bit or qubit](LOCAL-STATES.md)
per lab, require an error-free joint read. Let $t/n\to\tau$ and let
the fraction of qubits tend to $\gamma$. If every $t$ labs must get
identical states across all inputs, the number of message bits can
grow at a positive rate exactly for $\tau<1/2+\gamma/4$. Change
which sets can be tested and the answer can change. If only
[consecutive labs on a circle](CIRCULAR-STATES.md) can be tested,
$n-t$ bits or $\min(n,2(n-t))$ bits of classical information can
be sent with bits or qubits respectively. The qubit count drops
from two to one if $t=n-1$ and $n\ge3$ is odd.

When storage per lab may grow, any family of [uniform
reductions of a pure state](MARGINALS.md) allowed by partial
trace and equality of complementary nonzero spectra can occur.
For [storage under known erasures](MATROID-ERASURES.md), one
can allow every loss of at most $a$ sites together with the
bases of any rank-$b$ matroid, $b>a$. The exact rate follows
from a two-dimensional convex hull. The same bound holds
for vanishing recovery error on blocks with one fixed lost set.

## What is known and what is new

Known: causal order fixes a spacetime up to a local factor (Zeeman, Malament, Hawking, King
and McCarthy), light signals as the basis of geometry (Robb, Walker, Schutz), finite
configurations as invariants of a space (Gromov), sphere orders (Brightwell and Winkler),
spacetimes tested by finitely many light signals (Nenashev and Baranovskii), and hardness of
the underlying problems of geometry (Peters, Cardinal, and others). See [PRIOR](PRIOR.md).

New as far as searches show: that memory operations reach exactly these invariants, the six
laws and that they suffice, the laws of flat space, strict finite tests in place of exact
coincidences, and the four kinds of still people. Not finding a statement does not make it
new.

## What is left

**Questions that belong to the core.**

1. *Do short rules describe free motion in flat space for $d\ge2$?* A short rule forbids a
   pattern or asks for a bounded number of further events. On a line they [suffice](LINE.md).
   Once rest is assumed they suffice [in every dimension](SHARE.md#statements). For free
   motion with $d\ge2$ all known laws count without bound, use a new word, or speak of all
   events at once. Among complete static products the [restricted
   question](STATIC.md#why-only-a-few-orders-are-required) has a positive answer.
   [Two forbidden orders](ROUND-DIMENSIONS.md) suffice in each such dimension.
2. *When do two spacetimes have the same global outcomes?* For ordinary time over a
   [complete connected Riemannian space](STATIC.md) in $d\ge2$, the Minkowski outcomes occur
   with no extras exactly for Euclidean space and simply connected hyperbolic space.
   [UNIVERSAL](UNIVERSAL.md) shows how far the global and local questions can diverge over
   infinite spaces. With ordinary time over [closed spaces](CLOSED.md) the global
   outcomes determine the local ones and [the whole shape](COLLAPSE.md).
   [Changing shapes](CHANGING.md) can defeat reconstruction. Can one
   remove the curvature hypothesis in the
   [periodic case](REPETITION.md)?
3. *Do three moving bodies in flat spacetime do everything that three bodies do in any world?*
   Two do. For bodies on a line three do as well. This asks whether every finite order covered
   by three chains is [a sphere order](TRIPLES.md#not-settled).
   Over a [spatial circle](THREE-CHAINS.md) the answer is yes, even
   for one fixed triple of paths if the dates are free. Four lines
   can already do more than any number of moving bodies on a circle.

**Details.** The [exact sizes](TABLE.md) of the shortest programs, some borderline cases for
three accelerating bodies, and which shapes a hidden interior rules out. They can be settled
one at a time and would not change the statements above.

The representation theorems give a complete invariant for finite programs and
characterize its possible values in the arrival-map model. Finding geometric
criteria for equality of those invariants remains a separate problem.
