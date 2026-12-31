# What does weak memory measure?

Two observers each write a bit and then read the other's bit. Both
read zero. A single sequential register history cannot explain that
outcome. An ordinary spacetime history can, since each write may still
be in flight. Now turn the question around. **Given all the outcomes
that could occur, what can one reconstruct about the world?**

The basic observation is a comparison between **an arrival and an
event**. With enough fresh bits every strict finite pattern of those
comparisons can be tested, even if the experimenter cannot prescribe
where the bits are stored. This gives the same language to the forward
question about allowed executions and the inverse question about
reconstructing physics.

**[The theory in one place](THEORY.md)** states the main results on one page, with what is known,
what is new and what is left.
**[Research directions](DIRECTIONS.md)** puts the open questions
beside the later arguments and tests that bear on them.

Start with the [illustrated introduction](../explainer/index.html) or the
[summary for physicists](FOR-PHYSICISTS.md). For the main mathematical
argument read [patterns](PATTERNS.md#statements), the
[helper for a missing signal](HORIZONS.md#statements), then
[what changes of clocks and limits preserve](CLOSURE.md).

## The experiment

| Specified | Chosen to realize the outcome | Observed |
|---|---|---|
| A finite sequence of operations per thread, with no cross-thread timing | A permitted trajectory for each thread and register, and strictly ordered issue times on each thread | Usually just the returned values |

A write lands at the first event it can reach on the register.
A read takes the last landing that can reach it, with one extra rule.
If the thread's latest earlier write to that register is ahead of the
read's view, the thread reads its own write. A horizon can leave a write
permanently in flight. The [original force experiment](NOTES.md) instead
gives each detector its own threshold and each switch a single writer.

Three changes of question matter throughout the notes.

* **Outcome or execution.** A full execution records which write each
  read got and the landing order. The nine-write obstruction uses final
  values. With read values alone a write-only program reports nothing.
* **Fixed apparatus or free placement.** Reusing the same named
  thread-to-register table across tests can recover ratios. If the
  parts can be placed anew, the observable is a collection of finite
  configurations. Sharing a line is allowed unless stated otherwise.
* **Stationary, moving, or watched for a while.** A stationary table
  uses translations of time. A moving observer uses increasing arrival
  functions. A finite interval can cut off a signal. Curvature tests
  fix the observers relative to one another, while several dimension
  obstructions allow the observers and storage to move independently.

## One comparison, in three forms

Write $X\preceq Y$ if every finite read outcome possible in $X$
is possible in $Y$. Equality means both directions. This is about
possibility, so counts of occurrences on hardware answer another question.

| Description of a world | Exact test for $X\preceq Y$ |
|---|---|
| Stationary, any directed delays satisfying the triangle inequality | Every finite delay table of $X$ can be approximated in $Y$ up to scale and clock offsets. [COMPLETE](COMPLETE.md#statements) |
| Moving, including horizons | Every finite strict pattern on lines of $X$ occurs on lines of $Y$. [PATTERNS](PATTERNS.md#statements) and [HORIZONS](HORIZONS.md#statements) |
| Same moving worlds, in coordinates | Every finite array of arrival maps of $X$ is a limit of arrays from $Y$ after changing the clocks. [CLOSURE](CLOSURE.md#comparing-worlds) |

There is also a [knowledge test](KNOWLEDGE.md#one-apparatus-for-all-plays).
Give each free choice a new register. At every decision record exactly
which plays the player can tell apart. A copy can choose the players'
lines, register lines and times anew, keeping each player's local order.
One such choice must reproduce every partition across all assignments
of bits. This gives the same comparison of worlds. Allowing extra
information would make even a single line sufficient for every test.

Two operations can require a signal to arrive before an event. Three
can require that it has yet to arrive. **Bits written once and read
at most twice suffice to distinguish any two worlds that finite
register programs distinguish.** This does not bound the number of
bits needed, or the cost of deciding a particular program.

Why does approximation enter? A successful finite test has a schedule
with strictly positive gaps in all its comparisons. A small change
in the arrivals preserves those gaps. Conversely, a test can bracket
the arrivals on a finite mesh as closely as desired. The mesh can
change from test to test. That is why matching every outcome can
fall short of recovering the actual maps by any one change of clocks.

When all arrivals are bijective, synchronize the other clocks using
flashes from one observer. The remaining measurements are orders of
echoes on that observer's clock. Four consequences are worth keeping
separate.

1. [How many flashes show motion?](CLOSURE.md#how-many-flashes-show-motion)
   For finitely many observers, if any finite outcome rules out constant
   directed delays, one or two flashes suffice. One suffices precisely
   when swapping two echoes changes the return time. Otherwise two
   routes must reverse order between launches. Each launch uses
   finitely many routes. [Try both cases](../explainer/index.html#echoes).
2. [Telling two motions apart](ECHOES.md#two-flashes-see-more-than-one)
   can require more information. In each of two triples, one flash
   proves motion. Every single-flash order agrees between the triples.
   A 76-operation program compares two launches to distinguish them.
3. [One table for all sizes](CLOSURE.md#one-moving-line-that-needs-an-infinitesimal)
   requires one more condition. An oscillating observer can behave like
   a stationary one farther away by a positive amount smaller than every
   tested fraction of a reference distance. Each finite test budget
   has an exact stationary explanation. No stationary space of any
   size gives the same answers at all program sizes.
4. [How many delay scales?](CLOSURE.md#how-many-delay-scales)
   One table works if delays can have successive coordinates that
   break ties. The minimum number is the number of Archimedean classes
   of the echo group. This can be arbitrarily large even for motion
   on a spatial line, where two null coordinates describe all causality.

## Guide to the results

**[TABLE](TABLE.md) lists every known size**, which of them are minimal, what the exhaustive searches
covered, and what is still open.

| Question | Read | Main restriction or evidence |
|---|---|---|
| Could an instantaneous force look delayed? | [NOTES](NOTES.md) | Specific detector laws. One threshold loses a scale, another can distinguish the models |
| Which assumptions give SC, TSO or release-acquire? | [LADDER](LADDER.md) then [FORWARD](FORWARD.md) | Read/write fragment. The equivalences with TSO and single-writer RA allow motion |
| What changes if a thread waits for a reply? | [REPLIES](REPLIES.md) | At one bank a fence drains the FIFO queue. At separate sites even fully acknowledged stores allow two initial reads, but two more stores at an unread register can prevent them |
| What do all worlds have in common? | [LAWS](LAWS.md) | Six laws characterize the finite histories of a world. The two clauses of In between are independent. The laws admit time reversal even when a particular world has a detectable direction |
| What singles out flat space? | [FLAT](FLAT.md) | No finite list of forbidden histories in any positive finite dimension. At rest with finite delays, the midpoint law and agreement on $d+2$ chains suffice, sharply. With motion, even all ordinary causal orders and Zoom leave a choice |
| Can flat space be described without mentioning it? | [SHARE](SHARE.md) | With constant finite delays, Share, Halve and two tests of nearly equidistant sites recognize flat $d$-space. In three dimensions take a factor of $5/4$ |
| Can the laws themselves capture rest? | [ANYTIME](ANYTIME.md), [SPREAD](SPREAD.md) | Any time can hide a difference between the two orders of two round trips. Adding Spread lets the recognition theorem work without assuming rest |
| What singles out free motion on a line? | [LINE](LINE.md) | The six laws, Share events, Regroup and three tests. Listeners can hear the pairs of a path, while a triangle and a three-way branch are impossible |
| Which orders occur over a circle? | [CIRCLE-ORDERS](CIRCLE-ORDERS.md) | One cyclic list of the events must satisfy a rule on triples. These are exactly the Shi posets up to relabelling. With $n$ events one can keep a margin of $1/n$ of a turn |
| What can three moving bodies on a circle do? | [THREE-CHAINS](THREE-CHAINS.md) | Copy the reads of any three lines. Four can fail. With bijective arrivals and no triple meeting they can reproduce the entire table of arrivals after changes of clocks |
| Can we recognize free motion without naming anyone as still? | [COUNT](COUNT.md) | In every dimension, count events in larger finite orders. One earlier chain checks the geometry. Repeated subdivision makes room for every flat experiment |
| What may a law say? | [AXIOMS](AXIOMS.md) | One sentence about "before" fixes the experiments of flat space, if it may speak about all events at once. With unlimited counting or new words almost every world has a law, so these need a meaning of their own. Whether finitely many short rules suffice is open |
| What changes when we name the still observers? | [STILL](STILL.md) | People who fly apart, or accelerate, find hyperbolic space in flat spacetime. No program with free motion separates the two |
| Which observers can find flat space? | [DENSE](DENSE.md), [FLOW](FLOW.md) | Continuous paths dense in an open region suffice. With unlimited clock time and constant symmetric delays, the distances are Euclidean or hyperbolic. Euclidean delays force parallel straight motion |
| And if loops may be faster one way? | [WIND](WIND.md) | Four kinds of still people: flat space that turns, hyperbolic space with a wind, and two special motions |
| What do local experiments see? | [TIDES](TIDES.md), [CYLINDER](CYLINDER.md) | Failure of local conformal flatness admits a 43-event order in three spatial dimensions, or a 54-event order in two. A flat cylinder admits the 43 globally |
| Can one order rule out every flat torus of a given dimension? | [LIFTS](LIFTS.md) | Yes. In three spatial dimensions 4,554 events suffice wherever there are tides. The argument uses differences between the windings of paths with the same endpoints |
| Can a single negative answer determine a shape? | [ROUND](ROUND.md), [ROUND-DIMENSIONS](ROUND-DIMENSIONS.md) | One absent order identifies the round sphere among smooth connected closed spaces of each fixed dimension $d\ge2$. 41 events suffice on surfaces and 34 in three dimensions. Both the 35- and 34-event proofs are in Lean |
| Do all global outcomes determine local geometry? | [UNIVERSAL](UNIVERSAL.md) | No. Locally isometric spacetimes can have the least and greatest sets of orders. Conversely the greatest set occurs with and without local conformal curvature |
| And if space is closed and its shape stays fixed? | [CLOSED](CLOSED.md) | With ordinary time the global outcomes determine which orders fit in arbitrarily small regions, and in the smooth case whether light cones are bent. No smooth closed space of fixed shape allows every order |
| What if a closed space changes shape? | [CHANGING](CHANGING.md) | Two analytic histories can agree on every finite program while only one has a zero of the Weyl tensor. From dimension three up any closed manifold has a smooth history admitting every finite order. All signals arrive in these examples. [Surface topology survives](SURFACES.md#when-the-surface-changes-with-time), even with horizons |
| How many diamond counts recover a conformal density? | [DIAMOND-COUNTS](DIAMOND-COUNTS.md) | With stationary simplex sites in $d$ spatial dimensions, the sharp order drops from $d$ to $\lceil(d+1)/2\rceil$ when the endpoints may differ in location. Counts use one Poisson process |
| What if the changes repeat? | [REPETITION](REPETITION.md) | A partial rigidity theorem using [shrinking experiments](CHANGING-CONES.md). For a circle growing and shrinking beside a fixed sphere, the ratio of two frequencies is determined. An irrational ratio hides the relative phase |
| What if even the laboratories are fixed? | [FIXED-LABS](FIXED-LABS.md) | One changing history on any such manifold of dimension at least three realizes every finite order at any prescribed distinct sites. For the order only a common shift and scale of the times are free. In particular every table of readers and visible replies is possible |
| What if one thread has a clock? | [ONE-CLOCK](ONE-CLOCK.md) | Arbitrarily fine ticks on one short fixed arc recover the conformal geometry under the bounds of CHANGING in equal spatial dimension from two up. With fixed shape and the clock at rest they recover absolute size too. A circle shows just the lesser of its circumference and the clock duration |
| How many timed instructions recover size? | [FOUR-TICKS](FOUR-TICKS.md) | With ordinary time over smooth connected closed spaces of dimension at least two, four at any fixed spacing on one stationary thread suffice. Three can fail on round spheres. Excluding those, two suffice. The rest of the program is unrestricted. Even with changing shape [four nearby windows](FOUR-TICKS.md#four-instructions-when-the-geometry-changes) can recover causal order |
| How many questions measure a radius? | [TICK-COST](TICK-COST.md) | Four ticks a second apart, round sphere of known dimension at least two, radius between one and two light seconds. Locating it in an interval of length $2^{-b}$ takes exactly $b+1$ adaptive possibility questions for integer $b\ge1$. No single program can bisect exactly |
| Do finite outcomes determine a smooth closed space? | [RECONSTRUCTION](RECONSTRUCTION.md), [COLLAPSE](COLLAPSE.md) | With ordinary time and free motion, yes, up to scale. One countable dense experiment would suffice, and its finite parts determine it since no region of variable curvature can be shrunk to a point or a light ray |
| Do they determine a Calabi–Yau complex structure? | [CALABI](CALABI.md) | Up to conjugation for full $\mathrm{SU}(n)$ holonomy with $n\ge3$. On K3 surfaces even projectivity can be invisible |
| How smooth must a metric be for dimension to show? | [REGULARITY](REGULARITY.md) | Lipschitz first derivatives suffice. In dimension at least three a metric smooth off one point, with all smaller Hölder exponents for its first derivatives, can realize every finite order |
| Can a fixed budget determine topology or dimension? | [ONEPOINT](ONEPOINT.md) | From dimension three up, any prescribed closed manifolds admit smooth metrics agreeing on every program within budget. Allow one exceptional point per manifold and they can agree on all programs |
| How large must a distinguishing experiment be? | [RESOLUTION](RESOLUTION.md) | For flat three-tori $S^1\times$ (square of side $r$), $1\le r\le2$, at parameters $\delta$ apart: at least about $\frac13\log(1/\delta)/\log\log(1/\delta)$ events for some pair, and $O(1/\delta)$ always suffice. The gap is open |
| What if we can ask questions adaptively? | [RESOLUTION](RESOLUTION.md#the-cost-of-asking-several-questions) | On the same tori, one complete order tests each rational threshold. For $b$ bits of precision, $b+3$ yes or no questions suffice. Every method needs at least order $b^2/\log b$ total events in the worst case |
| What survives for arbitrary compatible length distances? | [SURFACES](SURFACES.md), [GENERIC](GENERIC.md) | On closed surfaces, one-write bits recover the topology. In dimension three and up a residual set of distances admits every finite metric approximately at some scale in every open set |
| Does free motion recover closed spaces of constant curvature? | [WINDINGS](WINDINGS.md), [SPACEFORMS](SPACEFORMS.md) | Yes, up to scale. For flat and hyperbolic spaces the finite outcomes identify loops and their lengths together. On spherical quotients they recover the rotation angles with multiplicity. [CUTPOINTS](CUTPOINTS.md) proves more. For closed spaces of the same dimension at least two, inclusion of the finite orders implies similarity unless the source is a round sphere. [Lean checks the theorem](../papers/LEAN.md) as `thm_inclusion` |
| Can a closed space admit strictly more outcomes than another of the same dimension? | [EQUATOR](EQUATOR.md) | Every finite experiment on the round sphere fits around a single great circle. In every dimension at least two, every closed connected smooth manifold admits a metric with strictly more outcomes |
| Which complete spaces give the Minkowski outcomes with free motion? | [STATIC](STATIC.md) | For ordinary time over a connected complete Riemannian manifold in two or more spatial dimensions, exactly Euclidean space and simply connected hyperbolic space |
| How hard is it to decide what is possible? | [HARDNESS](HARDNESS.md) | Program outcomes are NP-complete on a line or a circle and complete for the existential theory of the reals in the plane and beyond, both at rest and with free motion |
| What does a fixed table reveal? | [INVERSE](INVERSE.md), [TWOBYTWO](TWOBYTWO.md) | With positive round trips, tagged reads recover delays up to scale and clock offsets from $2\times3$ or $3\times2$ on. With three of each, two positive round trips anywhere suffice. At $2\times2$ even full executions can hide a whole interval of ratios |
| How many operations count places? | [PLACES](PLACES.md) | Three different places take 7 operations and four take 10. One test for $n$ places in every space takes between $n(n+1)/2-2$ and $n(n+1)/2$, since each pair of equidistant places needs an operation of its own. For $n$ points in a row $3n-2$ are enough |
| How many operations compare two distances? | [COMPLETE](COMPLETE.md#the-price-of-a-comparison) | With three given positions and freely placed registers, testing $q AC>p AB$ for coprime positive $p,q$ takes exactly $4(p+q)$ operations with last values. For $p=q=1$ it takes exactly [ten with reads alone](PLACES.md#is-c-farther-from-a-than-b-is) |
| How much timing slack is there? | [NETWORKS](NETWORKS.md) | Cycle ratios for a specified execution. Ambiguous sources can give mean-payoff games. With free placement the [cutoff for a single wait](SPACES.md#one-local-wait-measures-four-point-hyperbolicity) measures twice the four-point hyperbolicity |
| What separates a line, a plane and a network? | [DIMENSION](DIMENSION.md), [GEOMETRY](GEOMETRY.md) and [COMPACT](COMPACT.md) | Leaving a line takes nine operations with final values and eleven with reads alone. [Repeated writes](REVERSE.md) give a third dimension with 34 / 29 operations and exclude the sphere too with 39 / 37. The larger subset tests take 90 for 3-space and 217 for all Euclidean dimensions |
| Can the apparatus detect rotation? | [MOTION](MOTION.md#the-loop-test) and [LOOP](LOOP.md) | Eight operations can witness directed delays. Detecting every failure of symmetry up to offsets takes nine with reads, eight with complete orders. A minimum local wait measures a quarter of the largest triangle loop difference |
| Can it detect curvature? | [BEND](BEND.md), [ACCELERATION](ACCELERATION.md), [POSITIVE](POSITIVE.md), [OPTICAL](OPTICAL.md), [COMPACT](COMPACT.md) | Stationary optical distances. A test of 55 operations for negative curvature and one of [17 for positive curvature](MINIMAL.md) both fail in Euclidean space and on a circle, and in [no other complete space](SPACES.md#every-complete-space) |
| Does an infinite history see more? | [DIAMOND](DIAMOND.md) | One countable history needs unbounded extent. A common causal past event permits compression |
| What do passes, relative speeds and horizons reveal? | [TRIPLES](TRIPLES.md), [ECHOES](ECHOES.md) and [PASSES](PASSES.md) | Watch intervals matter. Five events show who is between whom, so three bodies show their passes in order. Free flight on a line is recovered for all time, except through one event |
| What do bodies show that fly apart from one event? | [FRAGMENTS](FRAGMENTS.md), [FRAGMENT-SCALE](FRAGMENT-SCALE.md) | In $d\ge2$ dimensions, $d+3$ is the least number determining all relative speeds almost everywhere. Any five velocities in the plane off a common line suffice. If a right angle and equal speeds are known, 24 operations test a speed threshold |
| How many operations rule out a circle? | [RING](RING.md) | Exactly 11 with final values, 12 with read values alone. Among geodesic spaces the 11-operation test excludes exactly intervals and circles. One 12-operation test, [with a single writer](RING.md#twelve-operations-with-one-writer), does the same. Another excludes exactly real trees and circles |
| What does the longest wait show? | [SPACES](SPACES.md#the-longest-wait-and-curvature) | Zero on trees, at most $1.39$ curvature radii in hyperbolic space, $0.586$ of the size in flat space. At known sizes it tests every upper bound $k\le0$ on the curvature |
| Can a tree imitate a circle? | [SPACES](SPACES.md#why-eleven-operations-cannot-separate-a-circle-from-all-trees) | Through eleven operations, every geodesic space other than an interval reproduces every possible read outcome. At twelve, six writes and six reads test the tree four-point condition |
| Which of these spaces can short programs tell apart? | [SPACES](SPACES.md) | Three binary questions suffice and are necessary to separate a line, a branching tree, a circle, Euclidean space, a sphere and hyperbolic space at rest. Four minimal tests of 9, 9, 11 and 12 operations fail exactly on lines, on trees, on lines and circles, and on trees and circles. The first asks for three points with none between the others. If the nine-write outcome is impossible, every finite execution fits a tree |
| What are the shortest tests of curvature and of loops? | [MINIMAL](MINIMAL.md) | With everything at rest, 17 operations show positive curvature and 19 a closed loop. Up to 13 operations show nothing beyond the plane |
| How short can the programs be? | [SHORT](SHORT.md), [COMPACT](COMPACT.md) and [BEND](BEND.md) | [Fifteen operations](FIFTEEN.md) with last values separate a circle or sphere from every Euclidean space. Fourteen is the only smaller possibility. After distinct passes, 8 or 11 operations are necessary and sufficient to rule out stationary directed distances. Seven distinguish the accelerated pair from an unrestricted pair. Fourteen test a speed threshold |
| Does it help to see the order in which writes land? | [ORDERS](ORDERS.md) and [MIDDLE](MIDDLE.md) | Last values bring the hyperbolic plane down from 29 operations to 23. With three given thread positions, one question needs eight operations with reads alone, seven with last values and six with complete orders |
| How much must a thread remember? | [RECALL](RECALL.md) | With one read per thread and read values alone, a line allows every outcome that any world allows. Writes alone, seen by their last values, show nothing beyond the plane. One read together with last values shows everything, and so do two reads |
| Could a material with a hidden interior be recognized? | [HOLOGRAPHY](HOLOGRAPHY.md) | Orders of echoes and flashes that no interior allows. Needs a ring, or a round sample and the null energy condition |
| What was known before? | [PRIOR](PRIOR.md) | A search, claim by claim. Not finding a statement does not make it new |
| Which conclusions depend on physics outside the model? | [LIMITS](LIMITS.md) | No-signalling with specified input slots and deadlines. Relay frequencies need conditioning |
| When does a register become public? | [KNOWLEDGE](KNOWLEDGE.md) | One apparatus for all plays. With fixed labs on a line, four checkpoints witness impossible demands on one free bit. Placement with a table of allowed plays is NP-complete at three checkpoints |
| How many levels of "everyone knows" suffice? | [KNOWLEDGE](KNOWLEDGE.md#how-deep-can-knowledge-go) | With two readers and $b\ge 1$ bits each, the worst case is $2^{b+1}-2$. A [single alternating sequence](KNOWLEDGE.md#one-order-of-nesting) can require one more level |
| Which exact views can an informed sender arrange? | [DISCLOSURE](DISCLOSURE.md) | Common information determines deterministic messages. Private coins change the criterion. Choosing the order of readers on a line can be NP-complete |
| How many release dates are needed? | [RELEASES](RELEASES.md) | Greedy scheduling is exact on geodesic spaces. Universal optimality for deterministic one-bit tests characterizes geodesic spaces among proper metrics. Finite metrics encode set cover |
| What changes when readers can compare records? | [POOLING](POOLING.md) | At a fixed sender any uniform date bound collapses to one. In the plane two readers can force arbitrarily many dates for a single bit. On the line there is an exact tradeoff between bits and dates |
| How many balls cover a sphere? | [SPHERE-COVERS](SPHERE-COVERS.md) | In a real Banach space, if $k\ge2$ balls centred on the sphere require radius two, then $m>k$ need at least $1+\max(2k-m,\lfloor k/2\rfloor)/m$. One space per $k$ attains all these bounds |
| Does the order of knowledge recover causal order? | [VISIBILITY](VISIBILITY.md) | From one release exactly under a ball containment condition. With later launches an informed sender can realize all causally consistent views even with horizons |
| How much space does one private bit per reader take? | [PRIVATE-BITS](PRIVATE-BITS.md) | With private coins and a common deadline, $2n-2$ bits suffice for $n\ge2$ distinct reachable sites in Euclidean space. With varying deadlines and $n\ge7$, the worst feasible minimum site count in three dimensions is $\lfloor n^2/4\rfloor$ |
| How many bits must one launch carry? | [BIT-COST](BIT-COST.md) | One private bit per reader can require exactly $\binom n2+1$ bits in Euclidean dimension at least two. In any fixed finite-dimensional norm the worst cost is linear or $n^2/(2r)+O(n)$ for an integer $1\le r\le\lfloor\dim X/2\rfloor$ |
| What can several senders make known in one round? | [SENDERS](SENDERS.md) | Delete the unheard senders and check the connected components of the remaining shared sources. Exact classical criterion including prior reader data |
| Does the incidence pattern of quantum sources matter? | [SOURCE-SIZE](SOURCE-SIZE.md) | Exact costs on incidence trees and through five senders. The [four-label argument](FOUR-LABELS.md#private-parity) handles one large source with arbitrary pair attachments for any number of outsiders |
| How much can a source network save? | [FOUR-LABELS](FOUR-LABELS.md#senders-on-edges) | With a source at every vertex of a connected simple graph and a sender on every edge, a connected vertex cover gives the optimum. On a cone the saving from two bits per sender is the independence number of the base |
| Can a helper measure before learning the teams? | [LINKING](LINKING.md) | For any list of splits of fixed terminals, count the largest number that cross pairwise. For qubits the exact worst-case number of copies of a pure stabilizer state is the least positive $r$ with $2^r$ at least this count |
| Can matrices mix records in ways no field extension can? | [WIDTHS](WIDTHS.md) | Five records are the first possible dimension. Over the binary field six bits per record are necessary and sufficient in the example. |
| Which switches pay extra for privacy? | [PRIVATE-SWITCHES](PRIVATE-SWITCHES.md) | When every allowed pair has two half-qubit budgets, vertices in triangles pay an extra half bit each. With two independent source groups one bit saved at a controller can cost two at the input |
| Who can change the measurement? | [SWITCHES](SWITCHES.md) | On a tree, give every link a weight. Cutting off all members of a switching set must cost at least one. Each lab pays its incident weight, plus one at the input |
| How many labels select a qubit measurement? | [FOUR-LABELS](FOUR-LABELS.md) | For two noncommuting ordered bases, three selector labels work exactly at overlap $1/3$. Four force qubit blocks at a right angle and are impossible for an acute angle |
| Do entangled senders change what the reader can know? | [KNOWLEDGE-COST](KNOWLEDGE-COST.md) | Same input partitions with unrestricted words. Private parity costs $2n-1$ classical bits or $n$ with a common state. On a restricted range one bit at one sender forces $M+1$ symbols at another for equal supports, $M+2$ for equal laws |
| Which shared states attain minimum message sizes? | [SUBGROUP-SUMS](SUBGROUP-SUMS.md) | The smallest kernel of an extendible quotient determines the GHZ dimension. Pair sources can be removed at the minimum. Classical lengths for cyclic sums and simultaneous parity sums, with nine bits for two copies at three labs |
| How much does near-perfect decoding certify? | [ROBUST-SUMS](ROBUST-SUMS.md) | The loss in overlap with the required state is at most a constant times average error. The constant depends only on the answer alphabet. The exact network criterion survives arbitrarily small errors at fixed size |
| One bit per lab and an even sum modulo four | [BINARY-SUMS](BINARY-SUMS.md) | The sharp guaranteed GHZ overlap as a function of accuracy. Four labs are the unique exception to the curve for three labs |
| What if every source misses a lab? | [MAJORITY](MAJORITY.md) | A coherent vote on $n$ overlapping GHZ states loses $\sqrt{2/(\pi n)}$ in overlap to first order. This is optimal even with arbitrary stabilizer states on proper subsets and W states on all laboratories. The least decoding error there is asymptotically half the loss |
| Which joint gates can two laboratories implement in a single exchange? | [ALGEBRAIC](ALGEBRAIC.md) | With finite resources, exactly the gates whose entries are algebraic after local changes of bases. Classical messages suffice. The same test applies to projective measurements of any ranks |
| How many shared qubits give a prescribed precision? | [PRECISION](PRECISION.md) | Double logarithmic in inverse error for almost every two-qubit gate. With countably many levels, bounded initial entropy and expected message length suffice at zero error |
| What changes if the carriers themselves are quantum? | [LOCAL-STATES](LOCAL-STATES.md) | Seven labs with one bit each allow three messages if every five must keep all messages possible, two if probabilities must agree. With qubits the answers are sixteen and eight. There is a positive-rate criterion for tests given by budgets |
| Which pairs of bits can be missing? | [OMITTED-PAIRS](OMITTED-PAIRS.md) | Three-colorability decides the exact message counts. For two messages with equal visible probabilities the minimum number of fair coins is the vertex cover number minus one |
| Which labs can pool before a deadline? | [CIRCULAR-STATES](CIRCULAR-STATES.md) | For a missing arc of length $b$ the exact number of classical message bits with equal visible states is $b$ with bits and $\min(n,2b)$ with qubits, except that odd $n\ge3$ and $b=1$ give one with either carrier |
| Which reductions of one pure state can be maximally mixed? | [MARGINALS](MARGINALS.md) | With storage allowed to grow, exactly the families closed under subsets, containing the empty set, stopping at half and agreeing on both sides of a balanced cut. An extra linear test decides which parts split off as uniform factors |
| How much quantum information survives a known loss? | [MATROID-ERASURES](MATROID-ERASURES.md) | Allow all losses through size $a$ and the bases of a rank-$b$ matroid. A planar convex hull gives the exact capacity. Zero error on a finite block attains it, even for matroids without a field representation |

## Evidence and open ends

Proofs in the notes are research drafts. Named separations give upper
bounds unless a lower bound is supplied. The minima of eight for
directed versus symmetric delays, nine and twelve with registers at their writers, nine or eleven for leaving the line,
and eleven or twelve for leaving the circle use
a reduction and finite exhaustive search. A numerical replay gives a
witness, while impossibility in all geometries needs an argument.
Lean checks the two main theorems of the papers and a growing list of
results from the notes. [The coverage list](../papers/LEAN.md) gives
the statements and the scope of the proofs. These include the
[graph lemma](NETWORKS.md#the-correspondence), the
[theorem on other spacetimes](ALL-EVENTS.md#6-other-spacetimes) and
several classical knowledge criteria, including the finite pool
bound, its amplification and the metric test. Lean also checks the
finite bounds from the Fourier and shadow inequalities on mixed
states and the joint estimate for mixed moments. The constructions,
rate conclusions, multiple-sender quantum comparison and complexity
reductions for knowledge have written proofs.

The outstanding questions include whether [Share events](SHARE.md#in-motion-share-two-events)
and a few fixed orders suffice with the six laws and Regroup in two or more spatial dimensions, which
[two-by-two tables](TWOBYTWO.md) can be told apart, which orders
on three chains fit in flat spacetime in [TRIPLES](TRIPLES.md#not-settled),
and free flight in space, where no body is between two others, in
[PASSES](PASSES.md#not-settled). Bodies in free flight on a line are
recovered through their passes in [PASSES](PASSES.md#statements), and
bodies that leave one event in space in [FRAGMENTS](FRAGMENTS.md). The older notes keep the experiments
that led to later theorems. Follow the linked results for current scope.

Each note names its checker. From the repository root the central
example and the two-flash program can be reproduced with

    .venv/bin/python -B checks/closure_check.py --show

[The check script](../check.sh) runs the
standard finite checks. Its slow mode expands the line and forward
enumerations and runs the ladder search and the C++20 post-pass search. The optional rotation search
and the hardware benchmark are separate.
