# Lean formalization

`Paper.lean` lists the statements of the memory paper that are proved, and `PaperGeometry.lean` those of the geometry
paper, under their manuscript labels. [Notes.lean](../Notes.lean) collects statements from the research notes and slides.
`Audit.lean` has its own lists of their names. The build fails if one of them is
missing, is not a theorem, or uses an axiom besides `propext`, `Classical.choice` and `Quot.sound`, or if one of the
three files declares anything else, in whatever namespace. Each statement has to be declared in its file and not in a
library module. The axioms of all declarations of the library are checked too, whether or not a statement uses them.
A successful build shows that the proofs fit the Lean statements. Whether these say what the
papers and notes say is for a reader to judge, starting with the definitions in `World.lean`, `Program.lean` and
`Pattern.lean`.

[FiniteCausalOrders/Statements.lean](../FiniteCausalOrders/Statements.lean) is the shortest way to read the main theorems of the geometry paper. It states Theorems 1.1
and 1.2 and the first part of Theorem 1.3 with short definitions that need only Mathlib, and [Proofs.lean](../FiniteCausalOrders/Proofs.lean)
derives them from `PaperGeometry.lean`. `lake comparator --config comparator.json` checks that both files state the same
and that the proofs use only the three axioms. These files and `formalization.yaml` follow the rules of the registry
[Palomar](https://palomar-registry.org/how-to-submit), which also asks that every Lean file is a module.

```sh
lake exe cache get   # prebuilt Mathlib; skip this if Mathlib is already built
lake build
```

The toolchain is Lean 4.37.1 with Mathlib v4.37.1, and Mathlib is the only direct dependency.

## Design

- **Clocks** are open intervals of real numbers, as in the paper. After `World.lean` the proofs use only the order:
  signals keep their order, never have all arrived, and conditions with `<` survive small changes of the times.
- **Threads and chains** are given together by one finite linearly ordered type with a map to threads or chains.
  This avoids arithmetic with positions in lists. The types of threads, registers and chains are finite too, but may
  have elements that are not used.
- **A read** is specified by a relation, `ReadsValue`, that follows the wording of the paper. It takes the known writes
  and their order as arguments, so executions (`Execution.Returns`) and schedules share it. In an execution it gives
  exactly one value (`Execution.existsUnique_returns`).
- **The pattern of an outcome** (Lemma 3.4) has as events the operations and finitely many moments on the lines of the
  registers. The manuscript now follows this proof. In Lean the pattern records all comparisons with these moments, and in
  the manuscript only those that are used.
- **A history** is a finite set with a map to chains and one relation, the `<` of the paper. A chain without events has no
  meaning, and histories with the same events up to renaming are identified by law II.
- **The world of the laws** (Theorem 5.1). The countable history $U$ is the union of an ideal in the finite histories with
  numbers as names, which meets countably many cofinal sets (`Frame.lean`). The arrival time at $s$ is the infimum of the
  $t$ such that some $e$ after $s$ reaches some $f$ before $t$ (`Laws.lean`). This replaces the extension of a map between
  dense sets, and the arrival map from a line to itself needs no separate definition.
- **TSO** (Theorem 6.1). Between the machine and the worlds there is a third description, `Schedule`, that gives every
  operation a time and every write a time at which it is moved to the memory (`Machine.lean`). A thread has to be at given
  distances from the registers only when it writes, so its motion is a Lipschitz extension (`Moving.lean`).
- **Spaces** (Section 7) are metric spaces, with a hypothesis on shortest paths where it is needed. Complete
  connected Riemannian manifolds satisfy it (`shortestPaths_of_complete`). This is the metric part of the theorem of
  Hopf and Rinow, that closed balls are compact, proved in `Geometry/Length.lean` for all complete and locally compact
  spaces in which the distance is the infimum of the lengths of paths. That geodesics can be extended for ever is not
  needed and not formalized. The round sphere has angles as distances, and the plane is the Euclidean space of Mathlib.
- **Limits of the finite placements** are taken along an ultrafilter on the finite subsets, in place of a diagonal
  sequence. The two limits of a map at an event are cluster values from the past and from the future.
- **The geometry paper** enters the memory paper only through its Theorems 1.1 and 1.2, which are proved in
  `Geometry/Main.lean`, and Theorem 1.3 for the remark on the round sphere.

## Coverage of the notes and slides

[Notes.lean](../Notes.lean) uses the memory paper's `Program` and read rule.
A read can forward an earlier write of its own thread before the signal returns. Otherwise the latest known
landing determines its value. With final values observed, every write to the observed register must land.
An unwritten register has final value zero. Two writes cannot land together on the same register.

Most tests below use [time-independent delays](../PhysicalMemory/Examples.lean) with the triangle
inequality. Every signal arrives and clocks range over the real line. A gap $h$ is a lower bound on
the time between operations of one thread. A zero gap still requires strictly increasing issue times.
See [Delays.lean](../PhysicalMemory/Delays.lean) for `Final`, `Gap` and the read lemmas. The speed tests
use moving lines and positive clock times after the last pass. The theorems replaying final
values alone can start in arbitrary worlds. The equivalences for limited reads assume
every signal arrives. The fixed-table model is described below the table.

| Statement | What Lean checks |
|---|---|
| `nine_writes` | [Nine writes](../notes/SPACES.md#nine-writes-on-a-tree) with free positions at rest give the specified three final values exactly when one pairing sum of four points is strictly largest. |
| `nine_moving` | The same criterion holds for independently moving threads and cells in `World.moving`. Freeze the three starts and the winning landings to obtain the necessary inequalities. |
| `line_plane` | The nine writes fail on a line even with moving parts and work at rest in the Euclidean plane. [NineWrites.lean](../PhysicalMemory/NineWrites.lean) gives the schedule. |
| `four_point_reads` | [Twelve operations and six reads](../notes/SPACES.md#twelve-operations-for-the-four-point-condition) test the same property at rest using read values alone. |
| `four_point_wait` | A single wait longer than $h\ge0$ works exactly when the largest sum beats both alternatives by more than $h$. [FourPoint.lean](../PhysicalMemory/FourPoint.lean) also proves the exact conditions at fixed positions. |
| `seven_reads` | The [other twelve operations](../notes/RING.md#twelve-operations-with-reads-alone) have seven reads. [Ring.lean](../PhysicalMemory/Ring.lean) proves the three inequalities at fixed positions and reduces free placement to five sites. |
| `tree_circle_plane` | This seven-read outcome violates the tree four-point condition, fails on every positive-circumference circle with arc length distance and works in the Euclidean plane. |
| `seven_sites` | Every [successful placement](../PhysicalMemory/Ring.lean) puts the three threads and registers $y,z$ at five distinct sites. The same read values remain possible after moving $x$ to C. |
| `tree_four_point` | In a space with shortest paths the four-point condition is equivalent to [unique segments and tripod triangles](../PhysicalMemory/ProfileTree.lean). |
| `distance_profiles` | A geodesic space is a real tree or an intrinsic circle exactly when every distance along a segment follows one of the [two endpoint bounds](../PhysicalMemory/DistanceProfile.lean) throughout. |
| `seven_classification` | The [seven reads](../PhysicalMemory/RingClassification.lean) are impossible exactly on real trees and intrinsic circles among geodesic spaces. No compactness or completeness is assumed. |
| `seven_strict` | In a geodesic space the seven reads are possible exactly when some distance along a shortest path is [strictly between both bounds](../PhysicalMemory/RingProfile.lean) at one point. |
| `clock_changes` | [ClockShift.lean](../PhysicalMemory/ClockShift.lean) transports every program under a common positive change of time units and local offsets. The mapped execution preserves knowledge, all read values, all landing orders and final values. |
| `steady` | [Steady.lean](../PhysicalMemory/Steady.lean) verifies the [unit-speed travel equation](../notes/MOTION.md#steady-motion) and equality of all possible read outcomes for a rigid apparatus in uniform wind and at rest. Positions are free. The forward map stretches positions along the wind. |
| `eight` | [Turning.lean](../PhysicalMemory/Turning.lean) proves the two exact route comparisons for the [eight-operation test](../notes/MOTION.md#the-loop-test) at fixed sites, including a minimum local gap $h\ge0$. |
| `eight_finals` | The four reads force both final values. Symmetric delays rule out the read outcome at every placement. |
| `rotating_square` | [RotatingSquare.lean](../PhysicalMemory/RotatingSquare.lean) checks straight signal travel between moving stations on a unit circle. For angles $p-\omega t$ with $\lvert\omega\rvert<1$, the indicated order of the four stations works exactly for $\omega>0$. It also proves the strict one-sixth bound on the gap. |
| `nine_loop` | [Loop.lean](../PhysicalMemory/Loop.lean) proves that [nine operations](../notes/LOOP.md) with free placement detect a closed trip with unequal times in the two directions. This is equivalent to the impossibility of making all delays symmetric with clock offsets. The five reads force the final values. |
| `nine_loop_wait` | For the same program, a local gap of at least $h\ge0$ works exactly when some triangle has a difference greater than $4h$. |
| `eight_orders` | [LoopOrders.lean](../PhysicalMemory/LoopOrders.lean) detects [unequal loops](../notes/LOOP.md) with eight operations if the observer sees the reads and the full landing orders. Positions are free. |
| `eight_orders_wait` | With a minimum local gap $h\ge0$, the same triangle difference must exceed $4h$. |
| `orders_vs_finals` | On a line the eight operations can produce the reads and final values. They cannot produce the reads with the required landing orders. |
| `finals_only` | When [only final values](../notes/RECALL.md#only-writes) are observed, [OnlyWrites.lean](../PhysicalMemory/OnlyWrites.lean) replays any execution with those finals on a Euclidean plane or any circle of positive circumference. Positions are free. |
| `strict_triangle` | [TriangleTest.lean](../PhysicalMemory/TriangleTest.lean) tests for [three points with all triangle inequalities strict](../notes/SPACES.md#nine-operations-for-a-triangle). Nine operations suffice with reads and final values. Eleven suffice with reads alone. |
| `ten_distances` | With the three threads fixed and the four cells free, the [ten operations](../notes/PLACES.md#is-c-farther-from-a-than-b-is) give the four read values exactly when $AB<AC$. The competing pairs write $n$ and $n+1$, covering the slides ($n=0$) and the notes ($n=1$). |
| `ten_round_trips` | [CompareDistances.lean](../PhysicalMemory/CompareDistances.lean) proves the directed version. With a minimum local gap $h\ge0$, the round trip to C must exceed that to B by more than $4h$. |
| `longest_wait` | [BoundedWait.lean](../PhysicalMemory/BoundedWait.lean) bounds the [wait](../notes/SPACES.md#the-longest-wait-and-curvature) in the six-read test when $AB,Cx\le D$. Waiting longer than $h\ge0$ requires $h<D$. Under the quadrilateral inequality it requires $h<(2-\sqrt 2)D$. This last condition suffices in the Euclidean plane. |
| `quadrilateral_tests` | [Quadrilateral.lean](../PhysicalMemory/Quadrilateral.lean) derives the four-point squared-distance inequality from the CAT(0) comparison in `CATZeroComparison`. Both the 17- and 19-operation read outcomes contradict that inequality. |
| `flat_exclusions` | [Seventeen.lean](../PhysicalMemory/Seventeen.lean), [Nineteen.lean](../PhysicalMemory/Nineteen.lean) and [TwentyNine.lean](../PhysicalMemory/TwentyNine.lean) rule out the respective reads for **all** placements at rest in any real inner product space. |
| `seventeen` | The [17 operations](../notes/MINIMAL.md#seventeen-operations-for-positive-curvature) work on a [round two-sphere of every radius](../PhysicalMemory/SeventeenWitness.lean). |
| `nineteen` | The [19 operations](../notes/MINIMAL.md#nineteen-operations-for-a-closed-loop) work on any [intrinsic circle or isometric copy](../PhysicalMemory/NineteenWitness.lean) and on [every round two-sphere](../PhysicalMemory/NineteenSphere.lean). |
| `twenty_nine` | The [29 operations](../notes/ORDERS.md#hyperbolic-space-with-29-or-23-operations) work in the hyperbolic plane. [TwentyNineWitness.lean](../PhysicalMemory/TwentyNineWitness.lean) bounds the distances in Mathlib's upper half-plane model. |
| `three_branches` | The same 29 operations work in any metric space containing the centre and endpoints of a tripod of lengths $3s,4s,6s$ for some $s>0$. |
| `fixed_table` | [Reconstruction.lean](../PhysicalMemory/Reconstruction.lean) proves the [positive round-trip theorem](../notes/INVERSE.md). Inclusion of tagged read outcomes for every finite program is equivalent to a common positive scale and one clock offset per thread and register. |
| `fixed_landings` | That one-way inclusion is equivalent to matching in **both** directions with all write landing orders on each register preserved, even with repeated values. |
| `symmetric_table` | When both tables have equal outward and return delays, tagged reads recover every entry up to a common positive scale. |
| `one_read` | With [at most one read per thread](../notes/RECALL.md#one-read), [OneReadThread.lean](../PhysicalMemory/OneReadThread.lean) replays any world's read outcome on a line, or at rest in any space with one site per register and one spare. The original world may have horizons. |
| `finite_trees` | The [nine-write outcome](../notes/SPACES.md#nine-writes-on-a-tree) is impossible exactly when every finite configuration fits a tree. [TreeMetric.lean](../PhysicalMemory/TreeMetric.lean) represents a finite rooted tree by nested or disjoint sets of labels with depths, allowing zero-length edges. |
| `tree_exclusion` | Every such tree excludes the three final values, even if several labels represent the same site. |
| `tree_replay` | In the absence of that outcome, every execution at rest has a tree replay preserving all site distances, issue times, knowledge, landing orders, reads and finals. The tree can depend on the execution. |
| `post_pass` | [SpeedLine.lean](../PhysicalMemory/SpeedLine.lean) checks the [echo clocks](../notes/ECHOES.md) against unit-speed signals. Two observers are stationary and a third recedes along the same line. The clocks show positive flash times after the pass. |
| `three_values` | [SpeedTags.lean](../PhysicalMemory/SpeedTags.lean) proves that replacing the distinct tags on the first cell by three values preserves feasibility in every world. Intervening local writes force three distinct sources. |
| `fourteen` | [SpeedTest.lean](../PhysicalMemory/SpeedTest.lean) proves the [14-operation test](../notes/SHORT.md#fourteen-operations-for-the-speed-threshold) with just the reads. For $0<v<1$ the outcome is possible exactly when $v>1/3$. The three threads and both cells can each use any of the three lines. |
| `fixed_table_zero` | [INVERSE, allowing zero delays](../notes/INVERSE.md#allowing-zero-delays). With at least three of each kind, two-way agreement on tagged reads is equivalent to an affine change of clocks or one common delayed connection with both directions positive. [TableClassification.lean](../PhysicalMemory/TableClassification.lean) includes the all-zero table. |
| `fixed_landings_zero` | Under the same size hypotheses, agreement on tagged reads is equivalent to agreement with arbitrary write values and the full order of landings at every register. |
| `symmetric_table_zero` | In that size range, equal delays in both directions leave just a common scale, even with zeros. |
| `single_exception` | [SingleClockExample.lean](../PhysicalMemory/SingleClockExample.lean) changes the sole positive pair from $(3,2)$ to $(6,1)$. On tables with at least two of each kind, the observations agree and no affine change works. |
| `one_thread` | With at most one thread, [OneThread.lean](../PhysicalMemory/OneThread.lean) replays arbitrary timings on any table. |
| `one_register` | With at most one register, [OneRegister.lean](../PhysicalMemory/OneRegister.lean) spaces out the operations to preserve reads and landing order on any table. |
| `two_by_two` | [TWOBYTWO](../notes/TWOBYTWO.md) assumes constant row difference of write delays and round trips $p$ on the diagonal, $q$ off it. The whole interval $1<q/p\le2$ is one equivalence class within this layout, for tagged reads and for full landing orders. [TwoTableSeparation.lean](../PhysicalMemory/TwoTableSeparation.lean) checks both ends. |
| `two_by_two_example` | [TwoTable.lean](../PhysicalMemory/TwoTable.lean) uses one tick for each write, $p=3$ and $q=4$ or $5$. The two tables have positive links, obey the directed triangle inequalities and agree on all programs. Their round trips have different ratios. |
| `mixed_roles` | On arbitrary two-by-two tables the [tagged test](../notes/TWOBYTWO.md#what-mixed-roles-can-measure) compares $k=n+1$ round trips with the available delay through the other register, including the write offset. In the layout above this is $kp<q$. |
| `finals_local` | [OnlyWritesLocal.lean](../PhysicalMemory/OnlyWritesLocal.lean) reproduces any vector of final values in any small ball about a point with a Euclidean tangent of dimension at least two. This includes smooth Riemannian manifolds. No read values are prescribed. |
| `one_read_final` | [RECALL, Theorem 3](../notes/RECALL.md#statements). If every signal arrives in both worlds, inclusion of all read outcomes is equivalent to inclusion for at most one read per thread with all final values observed. |
| `two_per_thread` | Under the same hypotheses, two reads per thread with no final observations suffice. [Recall.lean](../PhysicalMemory/Recall.lean) proves both equivalences by testing patterns. The construction does not claim the note’s operation counts. |
| `ratio_shared` | [COMPLETE, Theorem 2](../notes/COMPLETE.md#statements). For prescribed thread sites $A,B,C$ and free registers, [DistanceRatio.lean](../PhysicalMemory/DistanceRatio.lean) compares $p$ round trips from $A$ to $B$ with $q$ from $A$ to $C$ in $4p+6q$ operations. Every read must return 1. Any positive integers work. |
| `ratio_final` | Observing the final values of the $2q$ link registers reduces the count to $4p+4q$ for the same comparison. |
| `ratio_disjoint` | [DisjointRatio.lean](../PhysicalMemory/DisjointRatio.lean) uses $4p+6q+5$ operations for two separate pairs of threads. In all three variants the sites may coincide. Registers at thread sites suffice for a witness. |
| `recover_distances` | [RecoverDistances.lean](../PhysicalMemory/RecoverDistances.lean) proves that two indexed metric configurations give the same answers on every choice of four sites with repetitions exactly when one scale relates all their distances. |
| `repeated_echo` | [SHORT](../notes/SHORT.md#fourteen-operations-for-the-speed-threshold). For $m\ge1$, [Echo.lean](../PhysicalMemory/Echo.lean) uses $3m+8$ operations to test $v>(m-1)/(m+1)$ by reads alone, after the last pass. One register takes three values and the other two. |
| `echo_placement` | Success forces the first register onto the middle line, U onto the other stationary line and V onto the moving line. The helper and the second register are free. |
| `rational_speed` | [ECHOES, Theorem 3, part 4](../notes/ECHOES.md#proofs). For each $0<p<q$, one program of $10q-2p+10$ operations tests $v>p/q$ on the same three lines. No roles are assigned in advance. [RelaySchedule.lean](../PhysicalMemory/RelaySchedule.lean) fixes the order on each chain independently of speed. |
| `recover_speed` | For $0<v<1$ the full set of possible read outcomes determines the receding speed. [RationalSpeed.lean](../PhysicalMemory/RationalSpeed.lean) separates any two speeds by a rational threshold between them. |
| `all_views` | [GEOMETRY](../notes/GEOMETRY.md). One reader for each subset of $n$ writes, $n+2^n n$ operations. At rest and with motion the exact Euclidean limit is one write at a point, two on a line and $d+2$ in dimension $d\ge2$. |
| `distinguish_dimensions` | [Views.lean](../PhysicalMemory/Views.lean) distinguishes any two Euclidean dimensions with a read outcome possible at rest in the larger and impossible even with motion in the smaller. |
| `two_sided_views` | For the same events probed from both time directions the exact bound is $d+1$ in every dimension. This statement concerns events directly. |
| `hamming_orders` | [ONEPOINT](../notes/ONEPOINT.md#one-table-for-every-order-up-to-a-given-size). A copy of the [scaled Hamming table](../PhysicalMemory/Hamming.lean) with error less than half a unit after rescaling realizes every strict partial order on at most $n$ events. |
| `hamming_outcomes` | With shortest paths and such copies for all $n$, every read outcome from any world is possible with freely moving parts. The construction of the metric and the fixed operation budget are separate written proofs. |
| `circle_orders` | [CIRCLE-ORDERS](../notes/CIRCLE-ORDERS.md). A finite order occurs over a [spatial circle](../PhysicalMemory/CircleOrders.lean) exactly when it has a linear extension in which every four entries with incomparable cyclic neighbours also have incomparable diagonals. |
| `circle_triples` | Equivalently the events have a cyclic order in which $a,b,z$ appear in that direction whenever $a<b$ and $z$ is unrelated to both. |
| `circle_shi` | The orders are exactly the Shi posets of extended affine permutations, up to relabelling. |
| `circle_grid` | On the unit circle, every realizable order on $n>0$ events admits times and places in ticks of $1/(2n)$ with all signal comparisons clear by at least $1/n$. |
| `circle_three_chains` | [THREE-CHAINS](../notes/THREE-CHAINS.md). [Every finite order covered by three chains](../PhysicalMemory/CircleChains.lean) occurs over a spatial circle. |
| `circle_three_reads` | Any read outcome in a world on at most three lines, including one with horizons, is possible with as many moving bodies on a circle. The paths may depend on the outcome. |
| `circle_three_arrivals` | For three lines with bijective arrival maps and strictly advancing circuits through all three, [three curves on a circle](../PhysicalMemory/CircleClocks.lean) realize the entire arrival table after increasing changes of clocks. The curves need not come to rest. |
| `subset_obstruction` | [COMPACT, Theorem 2](../notes/COMPACT.md#dimension-with-35-operations). In positive Euclidean dimension $d$, signals between events cannot realize inclusion of the nonempty proper subsets of $d+2$ elements, even allowing exact arrival. |
| `thirty_five` | The [35 operations](../PhysicalMemory/DimensionTestProgram.lean) force this order on 14 events. [DimensionTest.lean](../PhysicalMemory/DimensionTest.lean) proves that the read outcome is possible exactly in Euclidean dimensions at least three, at rest or with motion. |
| `thirty_five_curved` | The outcome works at rest on [every round sphere](../PhysicalMemory/DimensionTestSphere.lean) of positive radius and fails even with motion in the [hyperbolic plane](../PhysicalMemory/DimensionTestHyperbolic.lean). |
| `sphere_subset_obstruction` | In every positive dimension $d$, the subsets of Theorem 2 together with one unrelated event cannot occur on the round $d$-sphere. [SpherePatch.lean](../PhysicalMemory/SpherePatch.lean) preserves the signal relation in both directions, including exact arrival. |
| `forty` | [COMPACT, three dimensions and not a sphere](../notes/COMPACT.md#three-dimensions-and-not-a-sphere). The [40 operations](../PhysicalMemory/DimensionFortyProgram.lean) use eight threads and eleven registers. The read values occur exactly in Euclidean dimensions at least three, at rest or with motion. |
| `forty_curved` | [DimensionFortyEvents.lean](../PhysicalMemory/DimensionFortyEvents.lean) makes the extra landing unrelated to all 14 subset events. [DimensionForty.lean](../PhysicalMemory/DimensionForty.lean) rules out the round two-sphere of every positive radius and the hyperbolic plane, even with moving threads and registers. |
| `forty_sites` | The [integer schedule](../PhysicalMemory/DimensionFortySpace.lean) tolerates errors up to $s/32$ in every thread-to-register distance at prescribed stationary sites, for any scale $s>0$. |
| `local_replay` | [LocalSchedule.lean](../PhysicalMemory/LocalSchedule.lean) copies any finite stationary Euclidean execution into any ball about a point with a Euclidean tangent of at least that dimension. Known writes, read values, all actual landing orders and final values are preserved. |
| `forty_local` | All sites of the 40-operation program can stay at rest inside any prescribed ball of any smooth Riemannian manifold of dimension at least three. |
| `six_spaces` | All 18 entries of the [three-program table](../notes/SPACES.md#six-spaces-with-three-yes-or-no-questions) for the real line, geodesic trees with a branch, intrinsic circles, Euclidean spaces of dimension at least two, round two-spheres and the hyperbolic upper half-plane. [ShapeTable.lean](../PhysicalMemory/ShapeTable.lean) uses only read values and allows different placements for the three runs. |
| `seventeen_sites` | At **fixed** sites the [four strict comparisons](../notes/MINIMAL.md#seventeen-operations-for-positive-curvature) are necessary and sufficient. [SeventeenScheduleGeneral.lean](../PhysicalMemory/SeventeenScheduleGeneral.lean) constructs issue times for all 17 operations. |
| `fifty_five` | The [bend program](../PhysicalMemory/BendProgram.lean) uses 55 operations on four threads and seven bits. Every read asks for 1. |
| `bend_comparisons` | For arbitrary sites, [the read values force](../PhysicalMemory/BendNecessary.lean) $3Ao<AB$, $3Bo<2BC$ and $3Co<2CA$, where $o$ is the shared register. |
| `bend_schedule` | For the radii and side bounds of [BEND](../notes/BEND.md#one-fixed-order), [Bend.lean](../PhysicalMemory/Bend.lean) gives a schedule with the helper at the centre and the link registers at their readers. |
| `bend_obstruction` | The [weighted inequality](../PhysicalMemory/BendWeighted.lean) rules out the outcome, in particular in every real inner product space. |
| `bend_branch` | Three arms of arbitrary positive lengths meeting at a [branch point](../PhysicalMemory/HyperbolicBend.lean) in a geodesic space suffice for the 55 operations. |
| `curvature_models` | In order 17 and 55 the answers are no/no on an [intrinsic circle](../PhysicalMemory/CircleWait.lean), no/yes in the [hyperbolic plane](../PhysicalMemory/HyperbolicComparison.lean), yes/no on a [round two-sphere](../PhysicalMemory/HingeSphere.lean) and yes/no on a [rectangular flat torus](../PhysicalMemory/LoopSeventeenTorus.lean) with sides $1,a$ for $a\ge1$. |
| `wait_circle` | The sharp cutoff on a [circle](../PhysicalMemory/CircleWait.lean) of length $L$ is $\max(0,2D-L/2)$ for $D\le L/2$ and $L/2$ with no size bound. |
| `wait_sphere` | The exact [spherical cutoff](../PhysicalMemory/SphereWait.lean) up to the diameter $\pi R$, and saturation at the diameter thereafter. |
| `wait_hyperbolic` | The exact [hyperbolic cutoff](../PhysicalMemory/HyperbolicWait.lean) with all distances scaled by $R>0$. With no size bound the cutoff is $2R\log 2$. |
| `wait_ptolemy` | The [hyperbolic upper bound](../PhysicalMemory/HyperbolicWaitBound.lean) for any metric satisfying sinh-Ptolemy and the stated segment extension property. |
| `sectional_curvature` | In dimension at least two every point has a tangent two-plane. [SectionTests.lean](../PhysicalMemory/SectionTests.lean) checks the curvature convention against the geometry library and the expansion of distance on a normal disk. |
| `positive_section` | One plane of positive sectional curvature gives [17 operations](../PhysicalMemory/PositiveSection.lean) within **every** ball about its base point, including the registers. |
| `negative_section` | One plane of negative sectional curvature gives [55 operations](../PhysicalMemory/NegativeSection.lean) within every such ball. |
| `wait_cubic` | For each section of curvature $K$ and each $k<K$, the [12-operation wait](../PhysicalMemory/WaitCurvature.lean) can exceed $(2-\sqrt2)D+(\sqrt2/48)kD^3$ at every sufficiently small $D>0$. |
| `seventeen_two_paths` | [Two distinct shortest paths](../PhysicalMemory/LoopSeventeen.lean) between one pair of points suffice in a complete Riemannian manifold of dimension at least two. |
| `seventeen_closed` | Every nonempty closed Riemannian manifold of dimension at least two permits the 17 operations. |
| `seventeen_loop` | In the complete case in these dimensions, failure of simple connectivity suffices, even without a shortest essential loop. |
| `nineteen_loop` | In any dimension, failure of simple connectivity in a complete Riemannian manifold gives [19 operations](../PhysicalMemory/ShortLoop.lean) by approximation to a circle. |
| `bend_comparison` | [Alexandrov comparison from below](../PhysicalMemory/HingeComparison.lean) with curvature zero rules out the 55 operations in a complete Riemannian manifold. |
| `both_impossible` | In a complete Riemannian manifold of dimension at least two, failure of both outcomes forces contractibility and zero curvature on every tangent two-plane. |
| `wait_loop` | In a complete Riemannian manifold with an [essential loop](../PhysicalMemory/LoopWait.lean) the wait can exceed $cD$ at some scale for every $c<1$. |
| `wait_flat_bound` | If no wait exceeds the Euclidean cutoff at any positive scale, the complete manifold is simply connected and every sectional curvature is nonpositive. |
| `wait_negative_bound` | With the hyperbolic cutoff of radius $R>0$, the [same hypothesis](../PhysicalMemory/WaitCurvature.lean) forces simple connectivity and every sectional curvature at most $-1/R^2$. |
| `local_to_global` | In a proper simply connected geodesic space [local CAT(0) comparison](../PhysicalMemory/LocalCAT.lean) implies global comparison. |
| `cartan_hadamard` | A complete Riemannian manifold satisfies [CAT(0) comparison](../PhysicalMemory/CartanHadamard.lean) exactly when it is simply connected and all sectional curvatures are nonpositive. |
| `seventeen_criterion` | On a complete Riemannian manifold of dimension at least two, the [17 operations](../PhysicalMemory/ComparisonTests.lean) are impossible exactly under those two conditions. |
| `nineteen_nonpositive` | On a complete Riemannian manifold of nonpositive sectional curvature, the 19 operations are impossible exactly when every loop contracts. |
| `wait_flat_criterion` | On a complete Riemannian manifold the wait stays within $(2-\sqrt2)D$ for every $D>0$ exactly under the two Cartan–Hadamard conditions. |
| `seventeen_wait` | In dimension at least two on a complete Riemannian manifold, the 17 operations work exactly when the timed 12 operations can beat the Euclidean bound at some scale. |
| `local_to_global_below` | In a proper geodesic space, [local triangle comparison from below](../PhysicalMemory/LocalCBB.lean) at curvature zero implies [global comparison](../PhysicalMemory/CBBGlobal.lean), including at points with several shortest paths. |
| `toponogov_zero` | On a complete Riemannian manifold this [comparison](../PhysicalMemory/Toponogov.lean) is equivalent to nonnegative sectional curvature. There is no assumption on the fundamental group. |
| `bend_weighted_criterion` | The single [weighted inequality](../PhysicalMemory/BendProgram.lean) with weights $4,1,4$ for all quadruples characterizes nonnegative sectional curvature among complete Riemannian manifolds. |
| `bend_criterion` | On a complete Riemannian manifold the [55 operations](../notes/BEND.md) work exactly when some tangent two-plane has negative sectional curvature. [Both directions](../PhysicalMemory/BendCriterion.lean) use read values alone. |
| `twenty_nine_nonnegative` | The 29 operations fail on every complete Riemannian manifold of nonnegative sectional curvature by the [same hinge comparison](../PhysicalMemory/HingeComparison.lean). |
| `both_flat_criterion` | On a complete Riemannian manifold of dimension at least two, the 17 and 55 both fail exactly when the manifold is simply connected and every sectional curvature is zero. |
| `flat_euclidean` | A complete simply connected flat manifold of dimension $d$ is [isometric to Euclidean $d$-space](../PhysicalMemory/FlatComparison.lean). |
| `profiles_in_dimension_one` | On a geodesic [one-dimensional manifold](../PhysicalMemory/OneDimProfiles.lean) every distance profile is one of the two endpoint bounds. |
| `both_impossible_classification` | In every dimension the 17 and 55 both fail [exactly on Euclidean spaces and intrinsic circles](../PhysicalMemory/FlatClassification.lean) among complete Riemannian manifolds. The circle case requires dimension one. |
| `cartan_hyperbolic` | On a simply connected complete Riemannian manifold of sectional curvature at most $-1/R^2$, [hyperbolic midpoint comparison](../PhysicalMemory/CartanHyperbolic.lean) holds at all distances. |
| `hyperbolic_ptolemy` | Under the same assumptions [Ptolemy's inequality](../PhysicalMemory/ModelPtolemy.lean) holds for the chord function $\sinh(d/(2R))$. |
| `wait_negative_criterion` | On a complete Riemannian manifold the [hyperbolic wait bound](../PhysicalMemory/NegativeWait.lean) at every positive scale is equivalent to simple connectivity and sectional curvature at most $-1/R^2$. |
| `wait_cutoff` | In any nonempty metric space the test succeeds for a nonnegative threshold exactly when it is strictly below the [supremum of achievable thresholds](../PhysicalMemory/WaitCutoff.lean), with zero included. |
| `wait_criterion` | For each $k\le0$ the [observed cutoff stays below or equal to the model cutoff](../PhysicalMemory/WaitCriterion.lean) at every scale exactly when a complete manifold is simply connected with sectional curvature at most $k$. |
| `max_section` | On a closed Riemannian manifold of dimension at least two, some tangent plane [realizes the largest sectional curvature](../PhysicalMemory/SectionMax.lean). |
| `wait_small_comparison` | On a closed manifold with any nonzero upper curvature bound, [comparison with the model square](../PhysicalMemory/SmallWait.lean) holds for every placement at all sufficiently small scales. |
| `wait_cubic_upper` | If all sectional curvatures on a closed manifold are at most $K$, then for every $k>K$ the 12 operations cannot beat $(2-\sqrt2)D+(\sqrt2/48)kD^3$ for sufficiently small $D>0$. |
| `wait_asymptotic` | In dimension at least two on a closed manifold, subtracting the flat cutoff from the observed cutoff and dividing by $D^3$ gives [a limit](../PhysicalMemory/WaitAsymptotic.lean) of $\sqrt2/48$ times the largest sectional curvature. |
| `round_order` | The [order of ROUND](../PhysicalMemory/RoundTest/Order.lean) is a strict partial order on 35 events. |
| `round_exclusion` | No round three-sphere up to scale admits this order, with freely chosen times and positions. The [rank obstruction](../PhysicalMemory/RoundTest/Rank.lean) needs only the signs of the pairings and a zero diagonal. |
| `round_flat` | The same order is [impossible in Euclidean three-space](../PhysicalMemory/RoundTest/Exclusion.lean). |
| `round_local` | In dimension at least three, [two different sectional curvatures at one point](../PhysicalMemory/RoundTest/Isotropy.lean) give an occurrence in every neighborhood of that point, using ambient distances. |
| `schur` | On a smooth connected manifold of dimension at least three, equality of all sectional curvatures at each point implies [one constant curvature](../PhysicalMemory/RoundTest/Constant.lean) on the whole manifold. |
| `round_constant` | Absence of the 35 events forces constant curvature on such a manifold. Neither completeness nor compactness is needed. |
| `round_or_short_cut` | In the closed three-dimensional case a space missing the order is round or has constant curvature with [two shortest routes](../PhysicalMemory/RoundTest/Cut.lean) from every point to some other point, before the first possible spherical focus. |
| `round_two_paths` | In such a constant-curvature space [two routes to one point](../PhysicalMemory/RoundTest/Routes.lean) before the first focus suffice for the order. One target is distant and [the other 34 events](../PhysicalMemory/RoundTest/Nearby.lean) are placed in a small polar chart. |
| `round_iff` | On a smooth connected closed Riemannian three-manifold the 35-event order is [absent exactly on a round sphere up to scale](../PhysicalMemory/RoundTest/Round.lean). |
| `round_shorter` | The [34-event restriction](../PhysicalMemory/RoundTest/Shorter.lean) is a strict partial order and has the same characterization. The surface and higher-dimensional constructions in [ROUND-DIMENSIONS](../notes/ROUND-DIMENSIONS.md) are on paper. |
| `round_pattern` | The [pattern](../PhysicalMemory/RoundTest/Pattern.lean) forces the exact order. For the two standard translations, 979 and 732 operations are optimal among patterns forcing this labelled order on the same events. The [proof](../PhysicalMemory/OrderConstraints.lean) uses critical pairs and covers. |
| `round_program` | With freely moving threads and registers a [fixed 979-operation program](../PhysicalMemory/RoundTest/Program.lean) has a specified read outcome impossible exactly on round three-spheres, under the hypotheses of `round_iff`. |
| `round_at_writer` | With each register following its writer a 732-operation program gives the same test. |
| `knowledge_replay` | [KNOWLEDGE, Theorem 1](../notes/KNOWLEDGE.md#one-apparatus-for-all-plays). Inclusion of ordinary read outcomes is equivalent to [copying every checkpoint partition exactly](../PhysicalMemory/Snapshots.lean) on all bit assignments. Fresh registers, possible horizons. The copy chooses player lines, register lines and times anew, preserving local order, once for all assignments. |
| `knowledge_more` | [KNOWLEDGE](../notes/KNOWLEDGE.md#one-apparatus-for-all-plays). If the copy may show extra bits, a single chosen line of any target world suffices. |
| `knowledge_four` | [KNOWLEDGE, Theorem 2](../notes/KNOWLEDGE.md#placing-registers-on-a-line). For one register at rest on a line with fixed reader events, [four demands suffice](../PhysicalMemory/KnowledgeLine.lean) to witness infeasibility. The example proving sharpness is in the note. |
| `knowledge_two` | [DISCLOSURE](../notes/DISCLOSURE.md#back-to-the-geometry). For one release on a line, two members of any nonempty finite group see all the replies seen by the group. Both line results include deadline ties and assume all signals arrive. |
| `knowledge_formulas` | [Disclosure criterion (1)](../notes/DISCLOSURE.md#what-is-being-compiled) is equivalent to agreement on all [formulas](../PhysicalMemory/Knowledge.lean) with facts about inputs, Boolean connectives, indexed knowledge and common knowledge. An index can represent a pool of records. |
| `knowledge_iterated` | [KNOWLEDGE](../notes/KNOWLEDGE.md#what-a-checkpoint-means). Over the full product of slot values, one nested sequence of individual knowledge operators is equivalent to common knowledge of the observers in that sequence. |
| `knowledge_commute` | [KNOWLEDGE](../notes/KNOWLEDGE.md#when-does-one-order-suffice-in-two-steps). For two readers, a fixed ordered pair of knowledge operators gives common knowledge for all facts exactly when the relations commute. The [proof](../PhysicalMemory/KnowledgeDepth.lean) includes the equivalent condition on components of the graph of records. |
| `knowledge_depth` | [KNOWLEDGE](../notes/KNOWLEDGE.md#how-deep-can-knowledge-go). In a path of $k+1$ distinct pairs of records the first play loses the given fact at level $k$ of "everyone knows". |
| `knowledge_depth_minimum` | [KNOWLEDGE](../notes/KNOWLEDGE.md#how-deep-can-knowledge-go). With at most $m\ge n\ge1$ records and $m>1$, the [least uniform depth](../PhysicalMemory/KnowledgeDepth.lean) is $2n-2$ for $m=n$, and $2n-1$ for $m>n$. |
| `knowledge_order` | [KNOWLEDGE](../notes/KNOWLEDGE.md#one-order-of-nesting). With at most $m>1$ and $n\ge1$ records respectively, the least uniform length of a single alternating sequence starting with the first reader is $\min(2m-1,2n)$. |
| `knowledge_deterministic` | [DISCLOSURE, Theorem 1](../notes/DISCLOSURE.md#the-two-tests). Fixed channel audiences, finite inputs, arbitrary finite words from an informed deterministic source. No prior data at the readers. |
| `knowledge_coins` | [DISCLOSURE, Theorem 2](../notes/DISCLOSURE.md#the-two-tests). With private source choices and finite channels, observers and inputs, the exact test is monotonicity of the partitions under channel inclusion and no information for an observer seeing nothing. The claim concerns support, without probabilities. |
| `knowledge_shared` | [DISCLOSURE](../notes/DISCLOSURE.md#an-extra-way-to-coordinate). With a fully informed sender, if no shared word can vary at a fixed input, any exact implementation implies that a deterministic one exists. |
| `knowledge_network` | [SENDERS, (1)](../notes/SENDERS.md#one-round-many-observers). The [component test](../PhysicalMemory/Senders.lean) is necessary and sufficient for classical senders with independent edge coins, local inputs, arbitrary finite words and prior data at the readers. The proof includes the permutation construction. Distributions, complexity bounds and the quantum corollary are outside the statement. |
| `knowledge_sites` | [VISIBILITY, Theorem 1](../notes/VISIBILITY.md#the-geometry-of-one-release). In a stationary metric space, [inclusion of the possible register sites](../PhysicalMemory/Visibility.lean) recovers causal order on reachable events for every release exactly when closed balls satisfy the converse triangle test. |
| `knowledge_causal` | [VISIBILITY, Theorem 2](../notes/VISIBILITY.md#prescribing-the-knowledge). With this ball condition an informed sender with coins and one launch can realize all causally consistent individual partitions. One channel per ordered pair plus one suffices. No prior reader data. |
| `knowledge_uniform_sites` | [VISIBILITY, Theorem 2](../notes/VISIBILITY.md#prescribing-the-knowledge). Fix the sender, $n$ readers and their deadlines under the ball condition. The same list of $n(n-1)+1$ sites works for every finite input set and every causally consistent family of individual partitions. Sites may repeat. |
| `knowledge_one_release` | [VISIBILITY, converse to Theorem 2](../notes/VISIBILITY.md#prescribing-the-knowledge). Universal feasibility for one release with private coins is equivalent to the ball condition, even when a different list of sites is allowed for each specification. Two readers and one bit witness failure. |
| `knowledge_later` | [VISIBILITY, Theorem 3](../notes/VISIBILITY.md#when-later-launches-are-allowed). The deterministic criterion for a source that can choose later launches in any world, including motion and horizons. Parallel channels, receipt at ties. |
| `knowledge_release_bound` | [POOLING](../notes/POOLING.md#one-date-or-arbitrarily-many). At a fixed sender, a finite bound over all tasks is equivalent to one release at zero, with sites fixed before the partitions. [The proof](../PhysicalMemory/ReleaseDates.lean) uses a nonempty finite index type for the pool, allowing repeated readers. No prior reader information. |
| `knowledge_many_dates` | [POOLING](../notes/POOLING.md#amplifying-one-failed-exclusion). One failed exclusion yields a task costing exactly $n$ dates, with $n+1$ inputs and an implementation by $n$ deterministic bits. The lower bound allows private coins. The extra quantitative margin is outside the Lean statement. |
| `knowledge_pool_metric` | [POOLING](../notes/POOLING.md#the-metric-test). Simultaneous near equality in a ball is equivalent to the one-release exclusion test at every sender for the same finite pool size. The minimax and Banach space results have written proofs only. |
| `knowledge_bit_cut` | [BIT-COST](../notes/BIT-COST.md#one-order-for-all-the-readers). Slots heard by a group and missed by a single outsider carry at least the group's total demand in bits. |
| `knowledge_bit_order` | [BIT-COST](../notes/BIT-COST.md#one-order-for-all-the-readers). One reader order gives weighted bit and history lower bounds for any fixed family of binary slots. The [proof](../PhysicalMemory/BitCost.lean) uses possible records at every input, with all combinations allowed. |
| `knowledge_bit_equality` | [BIT-COST](../notes/BIT-COST.md#one-order-for-all-the-readers). When the input and the history bound account for all transmitted bits, every bit vector occurs over exactly one input and all inputs have the same number of histories. |
| `knowledge_bit_prices` | [BIT-COST](../notes/BIT-COST.md#exactness-when-at-most-one-reader-is-skipped). Exact prices for ordered menus skipping at most one reader, including a binary code attaining both. The geometry of the menu and the additional site budget are outside the statement. |
| `knowledge_local_spectrum` | [LOCAL-STATES](../notes/LOCAL-STATES.md#from-identical-local-states-to-a-nonnegative-fourier-transform). [Orthogonal states](../PhysicalMemory/LocalStates.lean) with equal reduced density matrices give a nonnegative array of total mass the message count, unit entry at zero, the prescribed zeros and nonnegative Fourier and shadow transforms. States are Gram matrices with any finite number of columns, block diagonal on the classical slots. |
| `knowledge_local_shorten` | Keeping only labels zero on a chosen set preserves the inequalities and at least the corresponding uniform fraction of the total mass. |
| `knowledge_local_weighted` | [Weighted bound](../notes/LOCAL-STATES.md#overlapping-groups-and-budgets) for every family covering all sets below the specified cost, with overlapping bundles. |
| `knowledge_local_bound` | [Unweighted bound](../notes/LOCAL-STATES.md#the-threshold-for-all-groups-of-a-given-size) with one bit or qubit at each lab. The equality characterization has a written proof. |
| `knowledge_local_odd` | [Odd number of qubits](../notes/LOCAL-STATES.md#the-odd-case). Equal reductions on every proper subset allow at most two orthogonal messages. |
| `knowledge_joint_moments` | [Simultaneous estimate](../notes/LOCAL-STATES.md#the-joint-estimate) for bounded real variables with all [mixed moments](../PhysicalMemory/JointMoments.lean) nonnegative on a finite space. The rank, approximation, construction and rate theorems have written proofs. |

The [ROUND](../notes/ROUND.md) tests use ordinary time, speed one and free
event positions. All incomparable pairs must be strictly spacelike. The
[local construction](../PhysicalMemory/RoundTest/Placement.lean) perturbs
the square at cubic scale. [Schur's theorem in coordinates](../PhysicalMemory/Geometry/Schur.lean)
uses the two Bianchi identities and [polarization](../PhysicalMemory/Geometry/SectionTensor.lean).

The untimed curvature tests use read values alone. All parts are at rest, signals always arrive,
and positions are free except where fixed explicitly. In the wait tests only the two
diagonals $AB,Cx$ are bounded by $D$. Success at a threshold $h\ge0$ means that A
can wait **strictly longer** than $h$ between its reads. The model formulas are in
[SPACES](../notes/SPACES.md#the-longest-wait-and-curvature).

[SectionalCurvature](../PhysicalMemory/SectionTests.lean) uses $g(R(u,v)v,u)$
for an orthonormal pair in a chart, with the metric determined by the Riemannian
bundle. [NormalCurvature.lean](../PhysicalMemory/NormalCurvature.lean) relates this to
the fourth-order term in squared distance. [NormalExpansion.lean](../PhysicalMemory/NormalExpansion.lean)
controls the error even when the rays approach collinearity. The two local tests
and the cubic lower estimate need no completeness. The global hypotheses are collected
in [IsCompleteRiemannian](../PhysicalMemory/LoopSeventeenComplete.lean).

[Cartan–Hadamard](../PhysicalMemory/CartanHadamard.lean) has two parts.
[Changing charts](../PhysicalMemory/SectionChange.lean) transports the curvature
bound to the chart of the distance calculation. A [radial estimate](../PhysicalMemory/Geometry/RadialSign.lean)
then gives [local triangle comparison](../PhysicalMemory/Geometry/LocalHessian.lean).
For the global step, [straightening](../PhysicalMemory/CATStraighten.lean)
successive samples of a homotopy proves [uniqueness of shortest paths](../PhysicalMemory/CATUnique.lean).
[Subdivision](../PhysicalMemory/CATGlobal.lean) extends the midpoint inequality
to distant vertices. In the reverse direction the wait test recovers both
simple connectivity and the curvature bound from global comparison.

For [Toponogov comparison](../PhysicalMemory/Toponogov.lean) at curvature
zero, the radial calculation works with the opposite sign. The global
step [cuts the longer arm of a hinge](../PhysicalMemory/CBBSubdivision.lean)
until local comparison applies. The [tangent space model](../PhysicalMemory/TangentModel.lean)
compares all points at once. With both curvature bounds it preserves
distances exactly and [fills the target space](../PhysicalMemory/FlatOnto.lean).

For negative upper bounds the [Hessian estimate](../PhysicalMemory/Geometry/ModelHessian.lean)
uses the hyperbolic cosine of the distance in units of the curvature radius.
[Bisecting a longest side](../PhysicalMemory/CoshGlobal.lean) and
[joining the comparisons](../PhysicalMemory/CoshJoin.lean) prove the
global bound. The proof of [Ptolemy's inequality](../PhysicalMemory/ModelPtolemy.lean)
uses two weighted points on the diagonals. [Extending the diagonals](../PhysicalMemory/WaitDiagonals.lean)
to the size bound then gives the wait estimate.

For the cubic term, [compactness](../PhysicalMemory/SmallComparison.lean)
gives a common comparison radius. The same argument on small balls
includes positive curvature. The [fourth-order expansion](../PhysicalMemory/CubicSide.lean)
and the earlier small squares at a single point give matching bounds.

**Scope.** The explicit sphere and hyperbolic plane in the table are
two-dimensional. The curvature bound and the limit have the dimension
hypotheses stated in their rows. The sphere obstruction for subset events holds in every positive
dimension. The program audit covers the 40 operations. The 96-operation placement in four dimensions
is a [computational replay](../checks/compact_check.py). No minimality search is part of the audit.

The positive reconstruction theorem needs at least two threads and two registers and at least three of one kind.
The indices stay fixed. [Table.lean](../PhysicalMemory/Table.lean) takes arbitrary nonnegative
outward and return delays. Only the source needs positive round trips. There is no triangle
inequality assumption. [FixedProgram.lean](../PhysicalMemory/FixedProgram.lean) uses `ReadsValue`
with effective times $t+\omega$ for a write and $t-\rho$ for a read. Write tags are distinct and
nonzero. [TableObserve.lean](../PhysicalMemory/TableObserve.lean) converts observations of tags
to comparisons, [TableRows.lean](../PhysicalMemory/TableRows.lean) and
[TableColumns.lean](../PhysicalMemory/TableColumns.lean) recover the ratios, and
[TableAffine.lean](../PhysicalMemory/TableAffine.lean) transports all executions under the recovered
clock changes.

For tables with zeros, [TableOverlap.lean](../PhysicalMemory/TableOverlap.lean) uses two
positive round trips to fix one scale. With at most one active pair, [SparseCompare.lean](../PhysicalMemory/SparseCompare.lean)
detects each positive direction. When both directions take time, [SingleClock.lean](../PhysicalMemory/SingleClock.lean)
changes the clock rate during pending writes. The separate two-by-two proof uses
[finite systems of strict inequalities](../PhysicalMemory/TwoTableProgram.lean) and
[cycles of tight comparisons](../PhysicalMemory/TwoTableCycle.lean). It classifies the stated
interval within its layout. Identification for general symmetric two-by-two tables remains open.

## Coverage of the memory paper

The printed numbers are those of `overleaf/memory.tex` at revision `a628999`. The labels do not change with the numbering.

| Label | Printed | Status |
|---|---|---|
| `eq:crownprog` | program of the introduction | proved as `crown_program`: possible in the plane, and not on a straight line for any motion, positions and timing. `crown_events` is the analysis in Section 3: in every world, the moments $A_k$ and $B_k$ are related as claimed. `crown_order` after Proposition 7.1: in every space with shortest paths the outcome is possible if and only if the order of the six events occurs over it, and this holds for the circle (`Crown.lean`) |
| `thm:main` | Theorem 1.4 | proved, for inclusion as in the paper. The statement for equality follows by symmetry, also in Proposition 4.3 |
| none | Section 2, on `W(X)` | `without_rest`: the same outcomes are possible if bodies need not rest at the beginning and at the end, all signals arrive if the space is compact, and a uniformly accelerated body is not reached by late signals (`Curves.lean`) |
| `prop:sb` | Proposition 2.2 | proved |
| `thm:program` | Theorem 3.2 | proved, with the size of the program |
| `lem:strict`, `lem:trace` | Lemmas 3.3, 3.4 | proved |
| `cor:bits` | Corollary 4.1 | proved |
| `prop:oneread` | Proposition 4.2 | proved, and the example with five operations after it (`two_reads`, in `SmallPrograms.lean`) |
| `prop:atwriter` | Proposition 4.3 | proved, with a program that tests a given pattern |
| `prop:nobound` | Proposition 4.4 | proved |
| `prop:lb` | Proposition 6.3 | proved, and the message passing example before it (`message_passing`) |
| `thm:laws`, `lem:lawshold` | Theorem 5.1, Lemma 5.2 | proved |
| `lem:nofirst` | Lemma 5.3 | proved from laws II, IV and V. The proof of Theorem 5.1 uses its analogue for the countable history |
| `cor:union`, `prop:greatest` | Corollary 5.4, Proposition 5.5 | proved, and that outcomes and histories give the same comparison of worlds |
| `prop:independent` | Proposition 5.6 | proved, in `Independent.lean`. `series_parallel` is the statement in its proof that the orders built by sequential and parallel composition are those without N, and violate only law V (`SeriesParallel.lean`) |
| `thm:ra` | Theorem 6.2, half of 1.1 | proved |
| `thm:tso` | Theorem 6.1, half of 1.1 | proved, for every metric space in which some shortest path begins at the point of the registers |
| `prop:free`, `cor:orders` | Proposition 7.1, Corollary 7.2 | proved, for metric spaces in which any two points are joined by a shortest path. `complete_manifold`: complete connected Riemannian manifolds are such spaces |
| `prop:sphere` | Proposition 7.4 | proved. The order of the subsets is excluded in every dimension |
| `cor:manifold` | Theorem 1.2 | proved for connected closed Riemannian manifolds, with Theorem 1.1 of the geometry paper. The case of a point is in `Geometry/Point.lean` |
| `cor:incomparable` | Theorem 1.3 | proved, with Theorem 1.2 of the geometry paper. The remark on the round sphere after it is `round_sphere`, from Theorem 1.3 of the geometry paper. That there are no three closed manifolds in a row is only in the paper |
| `cor:atwriter` | Corollary 7.3 | proved, with Theorems 1.1 and 1.2 of the geometry paper. The last sentence is `cor_atwriter_inclusion` |
| `cor:nobound` | Corollary 7.5 | proved, for the flat tori with sides `1` and `a`. Of infinitely many worlds, two always agree on the programs with at most `n` operations (`Count.lean`). The tori are closed Riemannian manifolds: their charts are local inverses of the covering by the plane, two charts differ by a translation, and so the inner product of the plane is a metric on the torus (`Geometry/FlatTorus.lean`) |

Remarks between the numbered statements are formalized only where the table says so.

## Coverage of the geometry paper

The printed numbers are those of `overleaf/geometry.tex` at revision `f141ea8`.

`IsClosedRiemannian d X` says that `X` is a connected closed Riemannian manifold of dimension `d`, in terms of Mathlib's
`IsManifold`, `RiemannianBundle` and `IsRiemannianManifold`. The definition is not empty (`Geometry/Existence.lean`): every
compact connected smooth manifold has a Riemannian metric, by a partition of unity, and with the distance of any such
metric it satisfies `IsClosedRiemannian` (`closed_exists`). The spheres are examples (`sphere_closed`), but their usual round
metric is not constructed there. Statements that use less are for metric spaces. Apart from Theorem 5.2 and Lemma A.1, for which see
[below](#the-theorems-of-hawking-king-mccarthy-and-malament), the proofs use four properties of closed Riemannian
manifolds, which are proved in `Geometry/Riemannian.lean`:

- Any two points are joined by a shortest path (`ShortestPaths`). The path is a limit of almost shortest ones.
- Close to a point, two shortest paths of the same length with a common beginning have the same end
  (`LocallyNonBranching`), and close points are joined by only one shortest path (`LocallyUniquePaths`).
- Close to a point, finite sets of points of `ℝ^d` can be drawn on small scales with almost the right distances
  (`FlatAt`).

Mathlib has no geodesics or exponential map, and the proof of the second property does without them. In a chart the
squared distance of `a` and `b` is $g_a(b-a,b-a)$ up to a term of third order (`IsForm.exists_localMetric`). By the
parallelogram law, consecutive pieces of a shortest path of length $h$ then differ in direction by order $\sqrt h$, so
the path has a continuous derivative. The first variation of the energy gives an equation for the derivative, and for
two short paths with a common beginning or with the same ends it shows that the difference of the derivatives is at most
half of itself (`LocalMetric.eqOn`). Proposition 6.3 uses a consequence, `Wide`, that holds in dimension at least two
(`Geometry/Paths.lean`).

| Label | Printed | Status |
|---|---|---|
| `lem:strict` | Lemma 2.2 | proved |
| `lem:conformal` | Lemma 2.3 | proved as `lem_conformal` for conformal isometries of class $C^1$, see [below](#conformal-isometries-and-random-events), and as `lem_similar` for similar metric spaces |
| `prop:dimension` | Proposition 3.1 | proved for closed Riemannian manifolds. The theorem of Borsuk and Ulam is proved in `Topology/Odd.lean` |
| `prop:support` | Proposition 3.2 | proved. The law of the events only has to charge every nonempty open set |
| `prop:local` | Proposition 4.1 | proved, for compact metric spaces with at least two points |
| `lem:chains` | Lemma 6.2 | proved |
| `lem:envelopes`, `lem:conejumps`, `lem:nojumps` | Lemmas 6.4, 6.5, 6.6 | not stated separately, steps in `Extension.lean`. Lemma 6.5 is replaced by its consequence for distances |
| `prop:extension` | Proposition 6.3 | proved for closed Riemannian manifolds, with a weaker (M3): the time function need not be continuous, and is only needed on the sets of events between two given ones. The dense set need not be countable, and the target need not be a manifold |
| `thm:criterion` | Theorem 6.1 | proved for closed Riemannian manifolds. The invariance of domain is proved in `Topology/Domain.lean` |
| `thm:allevents` | Theorem 5.2 | proved for closed Riemannian manifolds, by the proof in Appendix A of the paper ([notes](../notes/ALL-EVENTS.md)). It uses neither the general spacetime theorem nor Obata's theorem |
| `lem:waveorder` | Lemma 7.1 | proved in another form, see below. The limit is described by the function $S$, not by the plane wave metric. Part (1) is not formalized, and in part (2) null lines are defined by the order and not as geodesics |
| `lem:cones`, `lem:generators` | Lemmas 7.2, 7.3 | in part and in another form, see below. The limits of pasts are taken along an ultrafilter. In place of the functions $H_n$ there is a first-order inequality at each boundary point to which $y_n$ does not converge. The convergence of $H_n$ in $C^1$, that the direction is null, and the form of $J$ for unbounded $y_n$ are open. The null line of Lemma 7.3 is replaced by a line defined by the order (`Geometry/Lines.lean`) |
| `lem:sweep`, `lem:corner` | Lemmas 8.3, 8.7 | Lemma 8.7 is proved in `Geometry/Samples.lean`, see below. Lemma 8.3 is replaced by a statement about shortest paths |
| `lem:slab` | Lemma 8.5 | replaced by a simpler region, a product of an interval and a ball (`Geometry/Slab.lean`) |
| `lem:minimal` | Lemma 8.6 | proved in `Geometry/Minimal.lean`. The pair of events around the images has the least distance, where the paper takes a nearly minimal one |
| `lem:notconstant`, `lem:notray` | Lemmas 8.8, 8.9 | proved in `Geometry/Constant.lean` and `Geometry/Strict.lean` under the assumptions listed in `Magnified.Setting`, see below. `exists_setting` proves that these assumptions hold in the proof of Proposition 8.2 |
| `prop:magnify` | Proposition 8.2 | `prop_magnify` includes conformality in equal dimensions. The map onto its open image and its inverse are $C^2$ for the limit model. The metric is the diagonal Hessian of $-S$ divided by two. See [below](#the-theorems-of-hawking-king-mccarthy-and-malament) for the smooth case |
| `thm:collapse` | Theorem 8.1 | proved as `thm_collapse`, for samples as in `prop_magnify`. The proof does not use the Weyl and Cotton tensors or the theorem of Hawking, King, McCarthy and Malament ([argument](../notes/CURVATURE.md)): the symmetries of the plane wave come from its order, the map to it is twice differentiable, and the symmetries give conformal fields on the region that force constant curvature. The curvature is computed in charts (`HasConstantCurvatureOn`); `curvature_example` checks the definition |
| `prop:variable`, `lem:margins` | Proposition 9.1, Lemma 9.2 | proved as `prop_variable`. This is Theorem 1.2 for a source of variable curvature. The proof in `Geometry/Spread.lean` is simpler than the one in the paper, see below. Lemma 9.2 has no separate statement |
| `thm:inclusion` | Theorem 1.2 | proved as `thm_inclusion`. The round sphere is `UnitSphere`, the unit vectors with their angles as distances. This is the distance of the metric of the sphere as a submanifold (`sphere_round`). For constant curvature the proof is that of [Section 5 of the notes](../notes/CUTPOINTS.md#5-a-metric-proof-of-the-rest), see below |
| `prop:localmax`, `lem:unbounded`, `lem:halfspace`, `lem:images` | Proposition 10.7, Lemmas 10.5, 10.6, 10.2 | proved in `Geometry/LocalMax.lean` and `Geometry/Probe.lean`, by the [proof in the notes](../notes/CUTPOINTS.md), which does not need Lemma 7.2 in full |
| `prop:ray`, `cor:point` | Proposition 10.3, Corollary 10.4 | Proposition 10.3 is proved in `Geometry/Ray.lean`, in the form that the events close to $z$ on the line on which only $u$ grows are before $y$. It follows that $K(x)$ has at most one point if $\nu>0$ (`Magnified.twoPaths_unique`). With Proposition 10.7 this gives `similar_or_focus` in `Geometry/Focus.lean`, for all closed $X$ and $Y$: they are similar, or on some open set of places of $X$ either all $K(x)$ have at most one point or the sums of two distances have the local maxima of Proposition 10.7. Corollary 10.4 has no separate statement |
| `lem:cut` | Lemma 10.1 | not needed and not formalized. The end of Section 10 in the paper is replaced by a metric proof that uses the curvature only for a law of cosines in small balls, see below |
| `thm:main` of the geometry paper | Theorem 1.1 | proved as `thm_main`. In dimension one the paper uses that a closed manifold of dimension one is a circle, and Lean proves directly that the spaces are similar (`Geometry/Circle.lean`) |
| `cor:equivalent` | Corollary 1.4 | proved as `cor_equivalent`, all four statements, see [below](#conformal-isometries-and-random-events) |
| `thm:sphere` | Theorem 1.3, Section 11 | proved. The first part is `thm_sphere`: on every closed manifold there is a metric of variable curvature with the strict inclusion. The second is `thm_sphere_analytic`, for the metrics $(1+a\lvert q\rvert^4)^2h$ on the sphere, see [below](#the-exceptional-metrics) |
| `lem:regular` | Lemma A.1 | proved as `lem_regular`. The given order isomorphism of products is a smooth conformal isometry preserving the future timelike cone |
| `rem:local` | Remark after Lemma A.1 | proved as `rem_local` using the diamond basis and local squared intervals of the remark. See [below](#the-theorems-of-hawking-king-mccarthy-and-malament) |

The note `overleaf/finite-orders.tex` (at revision `e6cce8d`) asks what finitely many orders tell about a manifold. Its main theorem
is formalized. The formal proof places the events by explicit displacements and uses constant curvature where two shortest paths meet.

| Label | Printed | Status |
|---|---|---|
| `thm:round` | Theorem 1.1 | proved as `round_iff` in `Notes.lean` |
| `lem:halving`, `prop:exclusion` | Lemma 2.1, Proposition 2.2 | proved as `round_exclusion` and `round_flat` |
| `lem:spread` | Lemma 2.3 | not formalized. The placements are constructed directly |
| `prop:curved` | Proposition 2.4 | proved as `round_local` |
| `prop:twopaths` | Proposition 2.5 | proved for constant curvature as `round_two_paths` |
| `cor:asymmetry` | Corollary 2.6 | not formalized |
| `thm:size`, `lem:cells`, `lem:clock`, `lem:compare` | Theorem 3.1, Lemmas 3.2 to 3.4 | not formalized. See also [RESOLUTION](../notes/RESOLUTION.md) |
| `lem:table` | Lemma 4.2 | proved as `hamming_orders` in `Notes.lean` |
| `thm:rough`, `lem:copy`, `thm:surfaces`, `lem:visible` | Theorem 4.1, Lemma 4.3, Theorem 4.4, Lemma 4.5 | not formalized. See also [ONEPOINT](../notes/ONEPOINT.md) and [SURFACES](../notes/SURFACES.md) |

Section 7 needs the square of the distance to be more than twice differentiable. In a metric of class
$C^{n+1}$ this function is of class $C^{n+1}$ near the diagonal (`Segments.contDiffOn_sq_dist_of`), and `exists_chart_segments`
gives this for every finite `n`. The neighborhood may depend on `n`, so this does not say that the function is smooth in
one neighborhood. `RayChart` fixes `n = 5`. The coordinates `(s, z)` of `Geometry/Adapted.lean` do not use
parallel frames or the exponential map in the directions orthogonal to the geodesic. The point is displaced linearly in
the chart, by a fixed frame projected orthogonally to the geodesic. This is enough for the form $M$ in the paper:

- `RayChart.exists_form`: the square of the distance is $(s-s')^2$ plus $M[z,z']$, by `Geometry/Taylor.lean`. $M$ is $C^2$
  in the coordinates and in the position and velocity of the geodesic.
- `IsFrame.exists_form_near`: $M[z,z']$ differs from $|z-z'|^2$ by at most $\varepsilon(|z|^2+|z'|^2)$ close to a
  given geodesic.
- `IsFrame.exists_coordinates`: all points close to the geodesic have coordinates.

The frames are not parallel, so the limit has the form $\Delta u\,\Delta v-m_{v,v'}[\zeta,\zeta']$, but not the
standard form of a plane wave metric. For Lemma 7.1 this is enough. The statement `lem_waveorder` in `PaperGeometry.lean`
is the result of these steps:

- `exists_magnified` (`Geometry/Region.lean`): a closed manifold has a number $\beta$ such that every sequence of pairs
  $p_n\prec q_n$ with time differences at most $\beta/2$, whose Lorentzian distance tends to zero, has a subsequence with
  the coordinates $(u,v,\zeta)$ of the paper. The geodesic is counted from the point in the middle, so $p_n$ and $q_n$ are
  $\mp(\frac12,\frac12,0)$.
- `Magnified.le_of_causal` and `Magnified.eventually_before` (`Geometry/Magnify.lean`): part (3), the two directions of the
  convergence of the orders.
- `Magnified.order` (`Geometry/Between.lean`): the limit is a `CausalOrder`, which is what Proposition 6.3 asks.
- `Magnified.exists_compact` (`Geometry/Between.lean`): for large $n$ every event between $p_n$ and $q_n$ has coordinates, in a
  compact set of points of the limit that does not depend on $n$. Section 8 needs this for the images of the samples: a
  subsequence of their coordinates converges to a point to which (3) applies.

The proof differs from the one in the paper and solves no variational problem. Transitivity passes to the limit by (3).
So do the points with a given $v$ between two related points, from a chain of events on a shortest path. If
$P\le Q\le R$ and $P\not\prec R$, then $Q$ minimizes a quadratic function of $\zeta$. If $v$ increases from $P$ to $Q$
and from $Q$ to $R$, the equation for its critical points determines $R$ by its coordinate $v$. In the other cases a part
of the chain is on a line on which $v$ and $\zeta$ are constant. This gives the corner property (M2). The function in (M3) need not be
continuous, and counting a dense sequence with weights gives one, so (M3) follows from the other properties
(`WaveForm.exists_time`). That the derivative of $m_{v,v'}[\zeta,\zeta]$ in $v'$ vanishes at $v'=v$ follows from
the symmetry of the distance.

`WaveForm.Null.trans` (`Geometry/NullLine.lean`) takes the place of the null geodesics in part (2). Call two points null
related if one is before the other, but not strictly. The points that are null related to two different points, which are
null related themselves, are all null related to each other.

For Lemma 7.2, `Geometry/Past.lean` defines the limit $J$ of the pasts of events $y_n$ by the order alone: $J$ contains
the points $A$ such that every $A'\prec A$ is strictly before some $B$ whose events are before $y_n$ for large $n$.
Then the first statement of the lemma, the case of convergent $y_n$, and the remarks after the lemma follow from part (3)
of Lemma 7.1, for any order with such limits. The limit is taken along an ultrafilter, so no subsequence depends on
$y_n$. Reversing time gives the limits of futures.

The second part of the lemma is replaced on purpose. The paper passes to a subsequence and finds functions $H_n$ that
converge in $C^1$ near a boundary point $P$, such that $H_n(P')\ge0$ if and only if $P'\le y_n$, for all $P'$ near
$P$. Lean has a statement about pairs of sequences that converge to $P$, along an ultrafilter.
`Magnified.exists_direction` (`Geometry/Direction.lean`) gives the direction of $J$ at a boundary point $P$ to which
$y_n$ does not converge. It is a linear function $f\ne0$ that is not positive on the future directed timelike vectors
at $P$. If $a_n$ and $b_n$ converge to $P$, $a_n$ is before $y_n$ and $b_n$ is not, then
$f(a_n-b_n)\ge-\varepsilon\lVert a_n-b_n\rVert$ for every $\varepsilon>0$ and large $n$. If $f(w)>0$, the points
$P+\tau w$ are in $J$ for small $\tau>0$, and if $f(w)<0$ they are not (`IsPastDirection`). As in the paper,
$S_n(\cdot,y_n)$ is divided by $L_n=1+|U_n|+|V_n|$ if $y_n$ is unbounded, and the derivative is a continuous function of
bounded quantities (`RayChart.grad`), which converge along the ultrafilter. The limit is not zero because the region is
small compared to the derivatives of $M$. The paper had estimates of second derivatives here, and now uses this argument.
It shows in addition that the limit depends only on $v$, which gives the half-spaces.

The proof of Lemma 8.7 uses $H_n$ only to compare the images of two samples, divided by their greatest distance. For this the
inequality is enough: if $(a_n-b_n)/\varepsilon_n\to w$, then $f(w)\ge0$ (`Magnified.nonneg_of_rescaled`).

These statements of the paper are not formalized: the convergence of $H_n$ in $C^1$ on a neighborhood, that the direction is
null, and that $J=\{h\le h_0\}$ if $y_n$ is unbounded. In Section 8 the plane wave metric
is used once more, for the curvature of the region.

Lemma 8.7 is `Samples.exists_common_direction` (`Geometry/Samples.lean`). It is stated for maps $\varphi_n$ that
preserve the order of a dense set of samples, such that the images of all samples close to $z$ converge to $P$ in the magnified
coordinates. There is one linear function that is the direction at $P$, up to a positive factor, for all probes of $z$ whose images do not
converge to $P$. For earlier probes the sign is reversed. In place of the assumption on the injectivity radius, shortest paths between the places of the samples can
be extended by a fixed length. In a closed manifold every point has a neighborhood with this property
(`IsClosedRiemannian.locallyExtendable`). The steps are:

- `localIn_separates` (`Geometry/Probes.lean`) takes the place of Lemma 8.3 here. Let $K$ be the product of a short
  interval of time and a small ball. Then every event of $K$ is separated from another event of $K$ by the events close to a point
  on the light cone. The paper finds an open cone of directions by differentiating the distance. In Lean, if $w$ is
  separated from no event of $K$, then $K\setminus\{w\}$ is the union of two closed sets: the events whose signals
  arrive later than those from $w$, at all places in an open set, and those whose signals arrive earlier. As it is connected, $w$ is
  the first or the last event of $K$ for all these places, and then they are on one shortest path.
  Only shortest paths, their extensions and the dimension are used.
- `exists_finite_connected`: the finite set of samples that is connected in all three graphs, as in the paper.
- `IsPastDirection.proportional` and `IsPastDirection.not_tendsto`: if $y_n\le y_n'$, then the two directions are proportional, and
  $y_n'$ does not converge to $P$.
- `Good.parForm_eq` (`Geometry/Cone.lean`) and `Magnified.tendsto_cone` (`Geometry/LightCone.lean`): close to $P$ the
  function $S_n$ is a quadratic form in the difference of the coordinates, and these forms converge. The paper uses a bound for
  the third derivatives of $S_n$. Here $M$ is only $C^2$, and continuity of the forms is enough.
- `Magnified.proportional_of_connected` (`Geometry/Corner.lean`): the differences of the images are divided by the
  greatest of them. Two directions that vanish at the same causal vector are proportional. They need not be null.
- `Magnified.reverse` (`Geometry/Reverse.lean`): reversing time and the geodesic gives magnified coordinates again,
  so the statements about later probes hold for earlier ones.

Lemmas 8.8 and 8.9 use a null line through $P$. In Lean this line is defined by the order. Two points are null related if they
are related and not strictly related, and a set of points that are pairwise null related takes the place of a null
geodesic. No geodesics of the limit metric, no uniqueness of solutions, and no half-spaces for unbounded $y_n$ are used:

- `exists_earlier` (`Geometry/Generators.lean`): every boundary point of $J$ has an earlier boundary point that is
  null related to it. It is a limit of points on extended shortest paths in $X$. For this, shortest paths in $X$ of length less than
  $2\beta$ must be extendable by a fixed length (`Extends`).
- `null_of_mem_past` (`Geometry/Lines.lean`): all points of $J$ after a boundary point are null related to each other.
- `Up.not_before_of_down` (`Geometry/NullDirection.lean`): one direction at $P$ determines at most one null line through $P$. The proof
  compares first derivatives of $S$, which is concave along the lines used.
- `Samples.exists_line` (`Geometry/ProbeLine.lean`): the null line at $P$, and the step along it from a sample to a strictly
  related one.
- `Slab` (`Geometry/Slab.lean`): the region is $(-h,h)\times B(x_0,1000h)$, with $Z$ a finite set of samples at times
  between $2h$ and $4h$ before and after. The set of events spacelike to $z$ need not be connected. It is enough that such an
  event is joined to $z$ by a connected set whose other events are spacelike to $z$ (`exists_section`).
- `Setting.not_constant` (Lemma 8.8), `Setting.not_null_line` (Lemma 8.9), and their consequence `Setting.before`:
  the limits of two strictly related samples in the region are strictly related.

The choices at the beginning of the proof of Proposition 8.2 are in `Geometry/Pairs.lean` and `Geometry/Collapse.lean`.
`exists_short` finds two samples with a small difference of time. Among the pairs of events around the images of $Z$ and close to
them there is one with the least Lorentzian distance, because these pairs form a compact set (`exists_minimal_pair`), so the
factor $1+\frac1n$ in the paper is not needed. `exists_magnified` gives a $\beta$ below any given bound, and this is used to make
shortest paths of length $2\beta$ extendable. The limits are taken along an ultrafilter, so the set of samples need not be countable.

In Section 9 the paper sends light from a region where the limit map might collapse to a distant open set where it does not, and
this set must avoid a cut locus. In Lean (`WeakMap.strict`, `Geometry/Spread.lean`) light travels only a short way. Let $f$ be the limit map,
$B$ a ball in which short paths can be extended, and $N\subseteq B$ open. If $f$ preserves the strict relations over $N$, then it does so over
$B$. So the set of places with a neighborhood of this kind is open and closed, and all margins are positive if they are positive over some open
set. The step from $N$ to $B$ uses only the properties (M1)–(M4) of the target. Suppose that $p\ll q$ are over $B$ and $f(p)\not\ll f(q)$. The
values of $f$ between them are on one light ray. The events that lie on a continuation of this ray are pairwise related (`Continues.le_or_le`), but there are two
events over $N$ on the light cone of an event between $p$ and $q$ that are spacelike separated. So one of them has a neighborhood $\mathcal Y$ in which no value is on a
continuation. As in the paper, $\mathcal Y$ separates events and $f$ is constant, equal to $P$, close to an event $z$ between $p$ and $q$. Finally let $y\ll y'$ be samples
over $N$ that are spacelike to $z$ and later than some other samples with value $P$. Then $P\le f(y)\ll f(y')$, but $f(z)=P\not\ll f(y')$. This does not use
the extension of $f$ to all events over $N$, the invariance of domain, or the density of the places with constant curvature.

For a source of constant curvature the last part of the proof is about $X$ alone. It uses no Jacobi fields, no covering by the sphere
and no second derivative of a long distance. The paper covers $X$ by a space form, and uses the law of cosines for a triangle
with a right angle there, once the two paths are known to be shorter than $\pi/2$ if $k=1$. The steps in Lean are:

- `exists_lawOfCosines` (`Geometry/Cosines.lean`): in small balls the distance from a point to a moving point of a ray satisfies the law of cosines. This is the
  only place where the curvature is used. The equation of the Hessian along the rays from the point is in `Geometry/Radial.lean`.
- `exists_third` (`Geometry/TwoRays.lean`): two geodesics from one point satisfy the law of cosines at all times, as long as they are close.
- `Homogeneous.sn_nonpos` (`Geometry/Distant.lean`): if the sum of the distances from two points has a local maximum at $p$, and the shortest
  paths from them to $p$ are unique, then $k>0$ and the two paths have together at least the length $\pi/\sqrt k$.
- `RayChart.exists_polar` (`Geometry/Polar.lean`) and `ConstantSpace.meet` (`Geometry/Meet.lean`): the directions at a point are the unit vectors of a Euclidean space,
  and as they are connected, all geodesics from the point meet at the time $\pi/\sqrt k$.
- `ConstantSpace.exists_poles` (`Geometry/Poles.lean`): each of the two alternatives of `similar_or_focus` gives two points such that all
  points are on shortest paths of length $\pi/\sqrt k$ between them.
- `Poles.similar` (`Geometry/Sphere.lean`): polar coordinates preserve small distances, and so all distances.

The proof of Proposition 3.1 in the paper was simplified after the one in Lean: the poset has one event for each cell
of a sphere, where it had two. Lean does not triangulate the sphere. It covers it by small cubes in `2^d` colors, such that
cubes of one color do not overlap, and the colors take the place of the dimensions of the cells.

The proof of Lemma 6.6 in the paper was taken from Lean. One jump forces a jump at every point of a short path, and each
of these a jump over one of two fixed places, at a time that increases along the path.

## Existing Lean code

Searched on 27 December 2026 through web search and GitHub code search. The licences are those that GitHub reports. Only
file listings and some files were read. Of the projects below only `formal-papers` was used: the count of labelled simplices
in `PhysicalMemory/Topology/Parity.lean` is copied from it and changed. The labels there come from maps between spheres,
in seven files with about 4,400 lines that also use another library. Here they are arbitrary, and nothing else is needed.

**Memory models.** Nothing found covers our statements. The x86-TSO file of
[google/anneal](https://github.com/google/anneal) (Apache-2.0) has an axiomatic model and buffer machines for two fixed
litmus tests. The release–acquire semantics in [decidability-ra](https://github.com/kobusgiovanna/decidability-ra) (Apache-2.0)
is part of an undecidability proof. [silmaril-lean](https://github.com/hiloopai/silmaril-lean) (MIT) has a general buffer
machine for x86. Our machine in `Machine.lean` was written without it and is shorter than an adaptation. A comparison would be a useful check.

**Geometry.** The pinned Mathlib has Riemannian distance and the Levi-Civita connection. A search of its sources found no
sectional curvature or Weyl tensor, no invariance of domain, and nothing on Lorentzian geometry or causality.

| Needed for the geometry paper | Candidate | Licence, Lean version |
|---|---|---|
| Causal relations, strong causality, limit curves, null cones, exponential map, conformal metrics, Weyl tensor | [pseudo-riemannian](https://github.com/or4nge19/pseudo-riemannian) | Apache-2.0, 4.36.0 |
| Invariance of domain (proved here in the meantime) | [scottish-book-ulam](https://github.com/mateuszrajzermath-dot/scottish-book-ulam-164-165-lean), a few small files, a local version for the ball | Apache-2.0, 4.37.0-rc2 |
| | [formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib/Topology/BorsukUlam`, injective continuous maps of a Euclidean space are open | Apache-2.0, 4.37.0 |
| Shortest geodesics (Hopf–Rinow; shortest paths in complete manifolds are proved here) | [differential-geometry](https://github.com/qinz1yang/differential-geometry) | Apache-2.0, 4.36.0 |
| Orders of balls | [formal-papers](https://github.com/google-deepmind/formal-papers), `PaperLib/Order/Dimension/Containment`, definitions | Apache-2.0, 4.37.0 |

`formal-papers` and the other large collections are over 1 GB, so copy the few files that are needed with their notices,
and do not add these projects as dependencies.

## Conformal isometries and random events

`IsConformalIsometry` in `Geometry/ConformalIsometry.lean` is a diffeomorphism of $\mathbb R\times X$ and $\mathbb R\times Y$
that preserves the quadratic form $-dt^2+g$ up to a positive factor. For events with $d(x,y)<t'-t$ take a shortest path from
$x$ to $y$, with the time as a linear function of its parameter. The image of this curve has a timelike velocity
at each parameter, and the quotients of distances and times converge to its norm (`tendsto_dist_div`). So each event of
the image is before the next ones, and the ends are ordered too (`before_of_steps`). No length of curves is needed. The
derivative of the new time in the direction of the old one is continuous and never zero, so its sign is constant.

`Geometry/SimilaritySmooth.lean` proves the part of the theorem of Myers and Steenrod that is needed: a map onto $Y$ that
multiplies all distances by a constant is smooth. The squares of the distances to $d$ points nearby are
coordinates of class $C^n$, for each $n$ with other points, and the map takes such coordinates to such coordinates.

`Geometry/Volume.lean` has the measures of statement (4). `HasPositiveDensity` refers to the product of the length of the time
and the Hausdorff measure of dimension $d$. This is a constant multiple of the volume, which is not proved, and
does not affect which measures have a continuous positive density. The law of the orders is given by the probabilities of
the isomorphism types.

## The exceptional metrics

`Geometry/Boost.lean` has the maps $\Phi_r$ of Lemma 11.1 with an explicit formula for the new time, so that no choice of a
continuous branch is needed. It proves that the distances of all places from the plane of a great circle become as small
as we want, in comparison with the sines of the distances between the places. In place of the rates of the lemma it says that
the fourth powers of these distances become small in comparison with the margins.

`Geometry/RoundCap.lean` and `Geometry/Exception.lean` have the metric. In one chart it is conformal to the flat one. With $y$
the stereographic coordinate, it is the round metric for $|y|<3/2$, which contains the equator $|y|=1$, and its factor is at
least $s^2$ for $2\le|y|\le3$. Elsewhere it is arbitrary. For $s\ge2\pi$ a path that leaves the cap is longer than any shortest
path of the sphere, so no map from $M$ to the sphere is needed. The distance of
two places is the same as on the sphere if the sum of their heights above the equator is less than $\frac5{13}\sin d$, where $d$ is
their distance on the sphere (`RoundCap.dist_eq`). The bound depends on $d$, since the shortest path between two almost opposite
points close to the equator can pass close to the pole.

For $s=7$ the inclusion is strict. Otherwise the space would be similar to the unit sphere, by Theorem 1.1 and because the unit
sphere is a closed Riemannian manifold (`IsClosedRiemannian.similar_unitSphere`, `Geometry/RoundMetric.lean`). On the unit sphere two points that are
joined by two shortest paths have the greatest distance, and a similarity preserves this (`TwoPaths.not_similar_of_far`). But two
points of the equator at distance $\pi$ are joined by two shortest paths, and some distance is at least $\frac72$.

`Geometry/CapCurvature.lean` shows that the curvature is not constant for $s>2\pi$. Two great circles in the cap start at one point
and meet again at distance $\pi$, so by the law of cosines a constant curvature would be at least one. Then no distance
would be greater than $\pi$, but some distance is at least $s/2$.

The metrics $h_a=(1+a|q|^4)^2h$ on the sphere are in `Geometry/ThickMetric.lean`, as analytic metrics in the sense of Mathlib. The
other arguments (`ThickSphere`, `Geometry/ThickSphere.lean`) use only that shortest paths exist and that $h_a$ multiplies small distances by
$1+a|q|^4$. The paper compares volumes to show that the curvature is not constant. Lean uses no volume:

- Opposite points $p,-p$ of the circle $C$ have distance $\pi$ for $h_a$ and are joined by two shortest paths. Opposite points
  $y,-y$ far from $C$ have a greater distance (`ThickSphere.exists_long_pair`), because a path from $y$ is longer than its image on the unit
  sphere already close to $y$. As before, the space is not similar to the unit sphere, and the inclusion is strict.
- If the curvature is a constant $k$, the law of cosines holds in small balls. For a triangle with one side of length $2\rho$ on $C$ and its
  third vertex at height $\eta\to0$ above the midpoint, the terms of order $\eta^2$ are those of the round sphere. This gives
  $\tan_k\rho=\tan\rho$ for small $\rho$, so $k=1$ (`ThickSphere.curvature_eq_one`). Then no distance would be greater than $\pi$.

## The theorems of Hawking, King, McCarthy and Malament

[HKMM.hkmm](../PhysicalMemory/Geometry/HKMM/Manifold.lean) takes a bijection preserving strict chronology in
both directions. In equal spacetime dimensions at least three it proves smoothness of that bijection and
its inverse, and equality of the two metric squares up to a positive factor at each point. The hypotheses
on each space are `DiamondBasis` (chronological diamonds form a basis) and `HasIntervals`. The latter
requires a smooth symmetric signed squared interval near each diagonal point, zero on the diagonal,
negative exactly for events chronologically related in either direction, with diagonal Hessian twice
the Lorentzian metric. `WorldFunction.of_curves` checks the Hessian on one curve per initial velocity.

The proof differs from [the argument in the notes](../notes/ALL-EVENTS.md#6-other-spacetimes) in its
choice of clocks. In a small chart, a curve cut out by independent light cones can take the place of
a light ray. Its intersections are determined by chronology. `HKMM/Generic.lean` proves that an open
patch of a punctured cone cannot have all its normals in a hyperplane in dimension at least three.
`HKMM/Regular.lean` uses these normals to choose matching clocks, and `Separated.lean` proves the
functional equation argument at every finite order. The neighborhoods may shrink with the order.

For products, [hkmm_product](../PhysicalMemory/Geometry/HKMM/Product.lean) proves the hypotheses from the
closed Riemannian assumptions using $d^2-\Delta t^2$. It also proves preservation of time orientation,
including on a round sphere. The proofs of Theorems 5.2 and 8.1 still use their independent $C^2$
arguments. Theorem 5.2 uses the finite-dimensional space of fields and least mean of
[Sections 3–5](../notes/ALL-EVENTS.md). Theorem 8.1 works with the limit wave order.

For the open map in Proposition 8.2, [Magnified.conformal](../PhysicalMemory/Geometry/HKMM/Magnify.lean)
derives symmetry of $S$ from the finite-scale identities and proves conformality for the actual limit in
equal dimensions. The form coefficients in the construction are $C^2$. The differential and its inverse
come from `WaveRegular.lean`. [WaveMap.hkmm](../PhysicalMemory/Geometry/HKMM/Wave.lean) proves smoothness
in both directions and conformality for symmetric waves with coefficients smooth at the diagonal.
The formalization uses the interval metric and does not identify it with a separately constructed
plane-wave tensor in Brinkmann coordinates.

The [upstream check](../upstream/README.md) proves the general spacetime theorem directly from
`pseudo-riemannian`'s smooth Lorentzian metric, time orientation and strong causality. It also proves
smoothness of the factor multiplying the bilinear metric and preservation of the future timecone.
Run `./upstream/check.sh` separately. It uses the local toolchain on a compatibility copy of the
pinned source. This is the target of [issue 78](https://github.com/or4nge19/pseudo-riemannian/issues/78), and is proposed
in [pull request 79](https://github.com/or4nge19/pseudo-riemannian/pull/79).

- **Destination.** [Physlib](https://github.com/leanprover-community/physlib) (formerly PhysLean, Apache-2.0, on the same
  Lean version as this repository). It has special relativity and Minkowski causality so far. The author of
  `pseudo-riemannian` is submitting that library in ten parts. The first is
  [pull request 2404](https://github.com/leanprover-community/physlib/pull/2404), open on 27 December 2026.
- **Second choice.** [hilbert6](https://github.com/hilbert6/hilbert6) (Apache-2.0, 4.37.1) has four-dimensional spacetimes
  with their Alexandrov topology. Our theorems need every dimension.
- **Policy.** Physlib accepts work made with AI tools if a person vouches for every definition, statement and proof step,
  checks the references personally, and conducts the communication with the reviewers.
