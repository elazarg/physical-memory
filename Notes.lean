module

public import PhysicalMemory.LoopOrders
public import PhysicalMemory.OnlyWrites
public import PhysicalMemory.OneReadThread
public import PhysicalMemory.TreeMetric
public import PhysicalMemory.SpeedTest
public import PhysicalMemory.TriangleTest
public import PhysicalMemory.CompareDistances
public import PhysicalMemory.BoundedWait
public import PhysicalMemory.Seventeen
public import PhysicalMemory.SeventeenWitness
public import PhysicalMemory.Nineteen
public import PhysicalMemory.NineteenSphere
public import PhysicalMemory.TwentyNine
public import PhysicalMemory.TwentyNineWitness
public import PhysicalMemory.Reconstruction
public import PhysicalMemory.RingClassification
public import PhysicalMemory.RotatingSquare
public import PhysicalMemory.Steady
public import PhysicalMemory.OnlyWritesLocal
public import PhysicalMemory.Recall
public import PhysicalMemory.DistanceRatio
public import PhysicalMemory.RecoverDistances
public import PhysicalMemory.OneThread
public import PhysicalMemory.OneRegister
public import PhysicalMemory.TableClassification
public import PhysicalMemory.TwoTableSeparation
public import PhysicalMemory.Echo
public import PhysicalMemory.RationalSpeed
public import PhysicalMemory.DimensionTestSphere
public import PhysicalMemory.DimensionForty
public import PhysicalMemory.Views
public import PhysicalMemory.ShapeTable
public import PhysicalMemory.ShortLoop
public import PhysicalMemory.LoopSeventeenTorus
public import PhysicalMemory.HingeComparison
public import PhysicalMemory.HyperbolicBend
public import PhysicalMemory.CircleWait
public import PhysicalMemory.SphereWait
public import PhysicalMemory.HyperbolicWait
public import PhysicalMemory.FlatClassification
public import PhysicalMemory.WaitCriterion
public import PhysicalMemory.WaitAsymptotic
public import PhysicalMemory.Hamming
public import PhysicalMemory.CircleOrders
public import PhysicalMemory.CircleChains
public import PhysicalMemory.CircleClocks
public import PhysicalMemory.RoundTest.Program
public import PhysicalMemory.RoundTest.Shorter
public import PhysicalMemory.Knowledge
public import PhysicalMemory.KnowledgeDepth
public import PhysicalMemory.KnowledgeLine
public import PhysicalMemory.LocalStates
public import PhysicalMemory.JointMoments
public import PhysicalMemory.Snapshots
public import PhysicalMemory.Senders
public import PhysicalMemory.Visibility
public import PhysicalMemory.ReleaseDates
public import PhysicalMemory.BitCost

/-!
# Audited statements from the research notes and slides

The program definitions in the named namespaces specify every operation.
The vector `values` is consulted only at reads. `Final` asks for a register's
value after the last landing. The replay theorems allow arbitrary source
worlds. The metric, motion and fixed-table tests have no missing signals.
The operation counts are upper bounds. The lower bound in `round_pattern`
is specific to compiling patterns that force one labelled order.
-/

@[expose] public section

namespace Notes

open PhysicalMemory

variable {X : Type} [Nonempty X]

section Shape

variable [MetricSpace X]

/-- SPACES. The three specified final values are possible precisely when
one of the three sums pairing four points is strictly largest. -/
theorem nine_writes :
    (∃ E : Execution NineWrites.program (World.rest X),
      E.Final 0 1 ∧ E.Final 1 2 ∧ E.Final 2 3) ↔ FourPointGap X 0 :=
  NineWrites.possible_iff

/-- Allowing all six parts to move independently does not change this answer. -/
theorem nine_moving :
    (∃ E : Execution NineWrites.program (World.moving X),
      E.Final 0 1 ∧ E.Final 1 2 ∧ E.Final 2 3) ↔ FourPointGap X 0 :=
  NineWrites.moving_iff

theorem line_plane : Nat.card NineWrites.program.Op = 9 ∧
    ¬ NineWrites.MovingFinal ℝ ∧ NineWrites.PossibleFinal (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Nat.card_fin 9, NineWrites.moving_line, NineWrites.plane⟩

/-- SPACES. Six read values test the same four-point condition. -/
theorem four_point_reads : Nat.card FourPoint.program.Op = 12 ∧
    (Possible (World.rest X) FourPoint.program FourPoint.values ↔ NineWrites.PossibleFinal X) :=
  ⟨Nat.card_fin 12, FourPoint.possible_iff.trans NineWrites.possible_iff.symm⟩

/-- A waits strictly more than h between reading x and reading z. -/
theorem four_point_wait {h : ℝ} (hh : 0 ≤ h) :
    (∃ E : Execution FourPoint.program (Delays.metric X).world,
      E.issue 2 + h < E.issue 3 ∧ E.Produces FourPoint.values) ↔ FourPointGap X h :=
  FourPoint.timed_iff hh

/-- RING. Seven reads. With free placement the three conditions need only five sites. -/
theorem seven_reads : Possible (World.rest X) Ring.program Ring.values ↔
    ∃ A B C y z : X, dist A C + dist B y + dist B z < dist A z + dist C y ∧
      dist A y + dist B C + dist B y < dist A z + dist C z ∧
      dist A y + dist B C + dist B z < dist A z + dist C y :=
  Ring.possible_iff

theorem tree_circle_plane : Nat.card Ring.program.Op = 12 ∧
    (Possible (World.rest X) Ring.program Ring.values → FourPointGap X 0) ∧
    (∀ L : ℝ, ∀ [Fact (0 < L)], ¬ Possible (World.rest (AddCircle L)) Ring.program Ring.values) ∧
    Possible (World.rest (EuclideanSpace ℝ (Fin 2))) Ring.program Ring.values :=
  ⟨Nat.card_fin 12, Ring.four_point, fun L _ => Ring.circle L, Ring.plane⟩

/-- RING. The five positions are distinct in every placement that works.
Moving x to C still allows the same seven read values. -/
theorem seven_sites {a b : Fin 3 → X} (h : Ring.Fits a b) :
    [a 0, a 1, a 2, b 1, b 2].Nodup ∧ Ring.Fits a ![a 2, b 1, b 2] :=
  ⟨h.five_sites, h.relocate⟩

omit [Nonempty X] in
theorem tree_four_point (hs : ShortestPaths X) :
    IsRealTree X ↔ ¬ FourPointGap X 0 :=
  isRealTree_iff_no_gap hs

omit [Nonempty X] in
theorem distance_profiles (hs : ShortestPaths X) :
    TwoProfiles X ↔ IsRealTree X ∨ IsIntrinsicCircle X :=
  twoProfiles_iff hs

theorem seven_classification (hs : ShortestPaths X) :
    ¬ Possible (World.rest X) Ring.program Ring.values ↔ IsRealTree X ∨ IsIntrinsicCircle X :=
  Ring.impossible_iff hs

theorem seven_strict (hs : ShortestPaths X) :
    Possible (World.rest X) Ring.program Ring.values ↔ StrictProfile X :=
  Ring.possible_iff_strict hs

end Shape

/-- MOTION. At the same positions up to f, the entire landing order,
knowledge, read outcomes and final values survive the clock changes. -/
theorem clock_changes {Y : Type} [Nonempty Y] (D : Delays X) (D' : Delays Y)
    (f : X → Y) (o : X → ℝ) {k : ℝ} (hk : 0 < k)
    (hd : ∀ p q, D' (f p) (f q) = k * D p q + o q - o p)
    (P : Program) (E : Execution P D.world) :
    ∃ F : Execution P D'.world, F.line = f ∘ E.line ∧ F.regLine = f ∘ E.regLine ∧
      (∀ i, F.issue i = k * E.issue i + o (E.line (P.thread i))) ∧ E.Agrees F :=
  Delays.transport f o hk hd E

/-- MOTION. Unit signal speed in a medium with uniform velocity v.
A rigid apparatus may be freely placed in either world. -/
theorem steady {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : V} (hv : ‖v‖ < 1) :
    (∀ a b t, ‖(b-a) - t • v‖ = t ↔ Steady.delays v a b = t) ∧
    (∀ (P : Program) (w : P.Op → ℕ), Possible (Steady.delays v).world P w ↔ Possible (World.rest V) P w) :=
  ⟨Steady.signal_iff hv, Steady.possible_iff hv⟩

/-- MOTION. Four reads at fixed sites. The minimum time between operations
on the same thread is h. For h = 0 their order is still strict. -/
theorem eight (D : Delays X) (A B x y : X) {h : ℝ} (hh : 0 ≤ h) :
    Turning.Fits D A B x y h ↔
      3*h < D B x + D x A - (D B y + D y A) ∧
      3*h < D A y + D y B - (D A x + D x B) :=
  Turning.fits_iff D A B x y hh

theorem eight_finals (D : Delays X) :
    Nat.card Turning.program.Op = 8 ∧
    (∀ E : Execution Turning.program D.world, E.Produces Turning.values → E.Final false 1 ∧ E.Final true 1) ∧
    ((∀ p q, D p q = D q p) → ¬ Possible D.world Turning.program Turning.values) :=
  ⟨Nat.card_fin 8, fun _ => Turning.finals, Turning.impossible⟩

open Real in
/-- MOTION. Stations initially at p move to angle p − ωt on the unit circle.
A signal takes the straight path from the emitting to the receiving position. -/
theorem rotating_square {ω : ℝ} (hw : |ω| < 1) :
    (∀ p q s t, RotatingSquare.delays hw p q = t ↔
      dist (RotatingSquare.position ω p s) (RotatingSquare.position ω q (s+t)) = t) ∧
    (Turning.Fits (RotatingSquare.delays hw) 0 π (π/2) (3*π/2) 0 ↔ 0 < ω) :=
  ⟨RotatingSquare.signal_iff hw, RotatingSquare.turning_iff hw⟩

/-- LOOP. Five read values with free placement detect any unequal closed trip.
Clock offsets remove all directional differences exactly when this test fails. -/
theorem nine_loop (D : Delays X) :
    Nat.card Loop.program.Op = 9 ∧
    (Possible D.world Loop.program Loop.values ↔ ∃ p rs, D.imbalance p p rs ≠ 0) ∧
    (Possible D.world Loop.program Loop.values ↔ ¬ D.Symmetrizable) ∧
    (∀ E : Execution Loop.program D.world, E.Produces Loop.values → E.Final false 2 ∧ E.Final true 2) :=
  ⟨Nat.card_fin 9, Loop.unequal_loop_iff D, Loop.possible_iff D, fun _ => Loop.finals⟩

theorem nine_loop_wait (D : Delays X) {h : ℝ} (hh : 0 ≤ h) :
    (∃ E : Execution Loop.program D.world, E.Gap h ∧ E.Produces Loop.values) ↔
    ∃ A y x, D A y + D y x + D x A + 4*h < D y A + D x y + D A x :=
  Loop.timed_iff D hh

/-- LOOP. Full landing orders let us omit a read from the nine-operation test. -/
theorem eight_orders (D : Delays X) : Nat.card LoopOrders.program.Op = 8 ∧
    ((∃ E : Execution LoopOrders.program D.world, E.Produces LoopOrders.values ∧ LoopOrders.Orders E) ↔
      ∃ p rs, D.imbalance p p rs ≠ 0) :=
  ⟨Nat.card_fin 8, LoopOrders.unequal_loop_iff D⟩

theorem eight_orders_wait (D : Delays X) {h : ℝ} (hh : 0 ≤ h) :
    (∃ E : Execution LoopOrders.program D.world,
      E.Gap h ∧ E.Produces LoopOrders.values ∧ LoopOrders.Orders E) ↔
    ∃ A y x, D A y + D y x + D x A + 4*h < D y A + D x y + D A x :=
  LoopOrders.timed_iff D hh

/-- A line can reproduce the reads and final values without the required order. -/
theorem orders_vs_finals :
    (¬ ∃ E : Execution LoopOrders.program (Delays.metric ℝ).world,
      E.Produces LoopOrders.values ∧ LoopOrders.Orders E) ∧
    (∃ E : Execution LoopOrders.program (Delays.metric ℝ).world,
      E.Produces LoopOrders.values ∧ E.Final false 3 ∧ E.Final true 2) := by
  obtain ⟨E, hv, hx, hy, _⟩ := LoopOrders.line_finals
  exact ⟨LoopOrders.line_impossible, E, hv, hx, hy⟩

/-- RECALL. With only final values observed, any program can be replayed
on the plane and on every circle of positive circumference. -/
theorem finals_only {P : Program} {M : World} {f : P.Reg → ℕ}
    (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    (∃ F : Execution P (World.rest (EuclideanSpace ℝ (Fin 2))), ∀ r, F.Final r (f r)) ∧
    (∀ L : ℝ, ∀ [Fact (0 < L)], ∃ F : Execution P (World.rest (AddCircle L)), ∀ r, F.Final r (f r)) :=
  ⟨OnlyWrites.plane E hf, fun L _ => OnlyWrites.circle L E hf⟩

section Distances

variable [MetricSpace X]

/-- SPACES. Nine operations with two final values, or eleven with reads alone. -/
theorem strict_triangle : Nat.card (TriangleTest.program 0).Op = 9 ∧
    ((∃ E : Execution (TriangleTest.program 0) (World.rest X),
      E.Produces (TriangleTest.values 0) ∧ E.Final false 3 ∧ E.Final true 3) ↔ TriangleTest.StrictTriangle X) ∧
    Nat.card (TriangleTest.program 2).Op = 11 ∧
    (Possible (World.rest X) (TriangleTest.program 2) (TriangleTest.values 2) ↔ TriangleTest.StrictTriangle X) :=
  ⟨TriangleTest.card 0, TriangleTest.nine_iff, TriangleTest.card 2, TriangleTest.eleven_iff⟩

/-- PLACES. The threads stay at A, B and C. The four registers may be placed freely. -/
theorem ten_distances (n : ℕ) (A B C : X) : Nat.card (CompareDistances.program n).Op = 10 ∧
    (CompareDistances.Fits n A B C ↔ dist A B < dist A C) :=
  ⟨Nat.card_fin 10, CompareDistances.possible_iff n A B C⟩

omit [MetricSpace X] in
theorem ten_round_trips (n : ℕ) (D : Delays X) (A B C : X) {h : ℝ} (hh : 0 ≤ h) :
    (∃ E : Execution (CompareDistances.program n) D.world,
      E.line = ![A,B,C] ∧ E.Gap h ∧ E.Produces (CompareDistances.values n)) ↔
    D A B + D B A + 4*h < D A C + D C A :=
  CompareDistances.timed_iff n D A B C hh

/-- SPACES. The two diagonals AB and Cx have length at most D. -/
theorem longest_wait {D h : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h) :
    (FourPoint.Bounded X D h → h < D) ∧
    (Quadrilateral X → FourPoint.Bounded X D h → h < (2 - Real.sqrt 2)*D) ∧
    (FourPoint.Bounded (EuclideanSpace ℝ (Fin 2)) D h ↔ h < (2 - Real.sqrt 2)*D) :=
  ⟨FourPoint.bounded_lt hh, fun hq => FourPoint.bounded_lt_of_quadrilateral hq hh,
    FourPoint.bounded_plane_iff hD hh⟩

/-- MINIMAL. Both read outcomes violate the quadrilateral inequality.
The squared-distance comparison for CAT(0) spaces implies this inequality. -/
theorem quadrilateral_tests :
    (CATZeroComparison X → Quadrilateral X) ∧
    (Quadrilateral X → (¬ Possible (World.rest X) Seventeen.program Seventeen.values) ∧
      ¬ Possible (World.rest X) Nineteen.program Nineteen.values) :=
  ⟨CATZeroComparison.quadrilateral, fun h => ⟨Seventeen.impossible h, Nineteen.impossible h⟩⟩

/-- MINIMAL and ORDERS. Read values alone rule out every Euclidean dimension. -/
theorem flat_exclusions (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (¬ Possible (World.rest V) Seventeen.program Seventeen.values) ∧
    (¬ Possible (World.rest V) Nineteen.program Nineteen.values) ∧
    ¬ Possible (World.rest V) TwentyNine.program TwentyNine.values :=
  ⟨Seventeen.inner V, Nineteen.impossible_inner V, TwentyNine.impossible V⟩

theorem seventeen (R : Set.Ioi (0 : ℝ)) : Nat.card Seventeen.program.Op = 17 ∧
    Possible (World.rest (RoundSphere R)) Seventeen.program Seventeen.values :=
  ⟨Nat.card_fin 17, Seventeen.possible_sphere R⟩

theorem nineteen (L : ℝ) [Fact (0 < L)] (R : Set.Ioi (0 : ℝ)) :
    Nat.card Nineteen.program.Op = 19 ∧
    Possible (World.rest (AddCircle L)) Nineteen.program Nineteen.values ∧
    Possible (World.rest (RoundSphere R)) Nineteen.program Nineteen.values ∧
    (∀ f : AddCircle L → X, Isometry f → Possible (World.rest X) Nineteen.program Nineteen.values) :=
  ⟨Nat.card_fin 19, Nineteen.circle L, Nineteen.possible_sphere R, fun _ => Nineteen.of_circle⟩

theorem twenty_nine : Nat.card TwentyNine.program.Op = 29 ∧
    Possible (World.rest UpperHalfPlane) TwentyNine.program TwentyNine.values :=
  ⟨Nat.card_fin 29, TwentyNine.hyperbolic⟩

theorem three_branches (o A B C : X) {s : ℝ} (hs : 0 < s)
    (hA : dist A o = 3*s) (hB : dist B o = 4*s) (hC : dist C o = 6*s)
    (hAB : dist A B = 7*s) (hBC : dist B C = 10*s) (hCA : dist C A = 9*s) :
    Possible (World.rest X) TwentyNine.program TwentyNine.values :=
  TwentyNine.branch o A B C hs hA hB hC hAB hBC hCA

end Distances

section Tables

variable {I R : Type} [Finite I] [Finite R] [Nontrivial I] [Nontrivial R] {D E : Fixed.Table I R}

/-- INVERSE. Fixed threads and registers, independent nonnegative delays.
Only the first table needs positive round trips. -/
theorem fixed_table (size : 3 ≤ Nat.card I ∨ 3 ≤ Nat.card R) (hd : D.Positive) :
    Fixed.Includes D E ↔ ∃ (a : ℝ) (p : I → ℝ) (q : R → ℝ), 0 < a ∧
      ∀ i x, E.send i x = a * D.send i x + q x - p i ∧
        E.back i x = a * D.back i x + p i - q x :=
  Fixed.reconstruct size hd

theorem fixed_landings (size : 3 ≤ Nat.card I ∨ 3 ≤ Nat.card R) (hd : D.Positive) :
    Fixed.Includes D E ↔ Fixed.Full D E ∧ Fixed.Full E D :=
  Fixed.full_iff size hd

theorem symmetric_table (size : 3 ≤ Nat.card I ∨ 3 ≤ Nat.card R) (hd : D.Positive)
    (hs : ∀ i x, D.send i x = D.back i x) (ht : ∀ i x, E.send i x = E.back i x)
    (h : Fixed.Includes D E) :
    ∃ a : ℝ, 0 < a ∧ ∀ i x, E.send i x = a * D.send i x ∧ E.back i x = a * D.back i x :=
  ((Fixed.reconstruct size hd).mp h).symmetric_scale hs ht

end Tables

/-- RECALL. Only the read values are observed. The original world may
have horizons. One site per cell plus one spare suffices at rest. -/
theorem one_read [MetricSpace X] {P : Program} {v : P.Op → ℕ} {M : World}
    (h : ∀ i j r s, P.act i = .read r → P.act j = .read s → P.thread i = P.thread j → i = j)
    (hv : Possible M P v) :
    Possible (World.rest ℝ) P v ∧ ((Option P.Reg ↪ X) → Possible (World.rest X) P v) :=
  ⟨OneReadThread.line h hv, fun f => OneReadThread.possible h f hv⟩

/-- SPACES. All distances on any finite list of sites can be realized
as path lengths in a finite rooted tree. Sites may coincide. -/
theorem finite_trees [MetricSpace X] :
    (¬ NineWrites.PossibleFinal X) ↔ ∀ (I : Type) [Finite I] (f : I → X), TreeMetric.Representable f :=
  TreeMetric.nine_writes_iff

theorem tree_exclusion {I : Type} [Finite I] [Nonempty I] (T : TreeMetric.Tree I) :
    ¬ ∃ E : Execution NineWrites.program T.delays.world,
      E.Final 0 1 ∧ E.Final 1 2 ∧ E.Final 2 3 :=
  T.excludes_nine

open TreeMetric in
theorem tree_replay [MetricSpace X] {P : Program} (h : ¬ NineWrites.PossibleFinal X)
    (E : Execution P (Delays.metric X).world) :
    ∃ (T : TreeMetric.Tree (Option (P.Thread ⊕ P.Reg))) (F : Execution P T.delays.world),
      (∀ i, F.issue i = E.issue i) ∧
      (∀ i j, T.distance (sites F i) (sites F j) = @dist X _ (sites E i) (sites E j)) ∧
      E.Agrees F :=
  replay h E

/-- SHORT and ECHOES. Two stationary observers and a third receding
after the pass. The outer clocks are set by flashes from the middle. -/
theorem post_pass {v : ℝ} (hv : 0 < v) (hs : v < 1) (i j : Fin 3) {s t : ℝ} (h : 0 < s) (g : 0 < t) :
    Speed.time v j t - Speed.time v i s = |Speed.position v j t - Speed.position v i s| ↔
    Speed.arrive (Speed.factor v) i j s = t :=
  Speed.signal_iff hv hs i j h g

theorem three_values (M : World) :
    Possible M Speed.three Speed.answers ↔ Possible M Speed.program Speed.values :=
  Speed.three_iff M

theorem fourteen {v : ℝ} (hv : 0 < v) (hs : v < 1) :
    Nat.card Speed.three.Op = 14 ∧
    (Possible (Speed.world (Speed.factor_gt hv hs)) Speed.three Speed.answers ↔ 1/3 < v) :=
  ⟨Nat.card_fin 14, Speed.possible_iff hv hs⟩

section SmallTables

open Fixed

variable {I R : Type} [Finite I] [Finite R] {D E : Table I R}

/-- INVERSE. Equivalence in both directions permits zero round trips. -/
theorem fixed_table_zero (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R) :
    (Includes D E ∧ Includes E D) ↔ Affine D E ∨ ∃ i x, D.Single i x ∧ E.Single i x :=
  Fixed.classify hi hr

theorem fixed_landings_zero (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R) :
    (Includes D E ∧ Includes E D) ↔ Full D E ∧ Full E D :=
  classify_full hi hr

theorem symmetric_table_zero (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    (hs : ∀ i x, D.send i x = D.back i x) (ht : ∀ i x, E.send i x = E.back i x) :
    (Includes D E ∧ Includes E D) ↔
      ∃ a : ℝ, 0 < a ∧ ∀ i x, E.send i x = a * D.send i x ∧ E.back i x = a * D.back i x :=
  symmetric_classification hi hr hs ht

theorem single_exception [Nontrivial I] [Nontrivial R] (i : I) (x : R) :
    ∃ D E : Table I R, D.Single i x ∧ E.Single i x ∧
      D.send i x = 3 ∧ D.back i x = 2 ∧ E.send i x = 6 ∧ E.back i x = 1 ∧
      Full D E ∧ Full E D ∧ ¬ Affine D E :=
  Fixed.single_exception i x

theorem one_thread [Subsingleton I] (D E : Table I R) : Full D E :=
  Fixed.one_thread D E

theorem one_register [Subsingleton R] (D E : Table I R) : Full D E :=
  one_register_full D E

/-- TWOBYTWO. Write delays have constant row difference and the round
trips are p on the diagonal and q off it. The endpoint 2 is included. -/
theorem two_by_two {A B : Table Bool Bool} {p q r s : ℝ}
    (ha : Two.Family A p q) (hb : Two.Layout B r s) :
    ((Includes A B ∧ Includes B A) ↔ r < s ∧ s ≤ 2*r) ∧
    ((Full A B ∧ Full B A) ↔ r < s ∧ s ≤ 2*r) :=
  ⟨ha.includes_iff hb, ha.full_iff hb⟩

theorem two_by_two_example :
    ∃ A B : Table Bool Bool, Two.DirectedDelays A ∧ Two.DirectedDelays B ∧
      Full A B ∧ Full B A ∧ ¬ Affine A B :=
  Two.counterexample

open Two.Test in
theorem mixed_roles (n : ℕ) (A : Table Bool Bool) :
    (code n).Tagged ∧ ((∃ t, (code n).Valid A t ∧ (code n).Produces A t values) ↔
      (n + 1 : ℝ) * short A < budget A) :=
  ⟨tagged n, threshold n A⟩

end SmallTables

section Memory

open Recall

variable {M N : World}

/-- RECALL. The source is arbitrary. Only the final values are retained. -/
theorem finals_local [MetricSpace X] {d : ℕ} {p : X} {ρ : ℝ} {P : Program} {u : P.Reg → ℕ}
    (hp : FlatAt d p) (hd : 2 ≤ d) (hρ : 0 < ρ)
    (E : Execution P M) (hf : ∀ r, E.Final r (u r)) :
    ∃ F : Execution P (World.rest X), (∀ r, F.Final r (u r)) ∧
      (∀ i, F.line i ∈ Metric.ball p ρ) ∧ ∀ r, F.regLine r ∈ Metric.ball p ρ :=
  OnlyWrites.near hp hd hρ E hf

/-- Both worlds deliver every signal. Each program chooses its own placement. -/
theorem one_read_final (ha : Arrives M) (hb : Arrives N) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v) ↔
    (∀ (P : Program) (v : P.Op → ℕ) (u : P.Reg → ℕ), AtMost P 1 →
      WithFinal M P v u → WithFinal N P v u) :=
  all_iff_one_final ha hb

theorem two_per_thread (ha : Arrives M) (hb : Arrives N) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v) ↔
    (∀ (P : Program) (v : P.Op → ℕ), AtMost P 2 → Possible M P v → Possible N P v) :=
  all_iff_two ha hb

end Memory

section Ratios

variable {p q : ℕ}

open DistanceRatio in
/-- COMPLETE. The thread sites are inputs. Registers may be anywhere. -/
theorem ratio_shared (D : Delays X) (A B C : X) (hp : 0 < p) (hq : 0 < q) :
    Nat.card (program p q true).Op = 4*p + 6*q ∧
    ((∃ E : Execution (program p q true) D.world, E.line = ![A,B,C] ∧ E.Produces (fun _ => 1)) ↔
      (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A)) :=
  ⟨card_reads p q, reads_iff D A B C hp hq⟩

open DistanceRatio in
theorem ratio_final (D : Delays X) (A B C : X) (hp : 0 < p) (hq : 0 < q) :
    Nat.card (program p q false).Op = 4*p + 4*q ∧
    ((∃ E : Execution (program p q false) D.world, E.line = ![A,B,C] ∧
      E.Produces (fun _ => 1) ∧ (∀ j : Fin q, ∀ k, E.Final (link j k) 1)) ↔
      (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A)) :=
  ⟨card_final p q, final_iff D A B C hp hq⟩

open DisjointRatio in
theorem ratio_disjoint (D : Delays X) (A B C F : X) (hp : 0 < p) (hq : 0 < q) :
    Nat.card (program p q).Op = 4*p + 6*q + 5 ∧
    ((∃ E : Execution (program p q) D.world, E.line = ![A,B,C,F] ∧ E.Produces (fun _ => 1)) ↔
      (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D C F + D F C)) :=
  ⟨card p q, reads_iff D A B C F hp hq⟩

open DisjointRatio in
theorem recover_distances {I Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty Y]
    (f : I → X) (g : I → Y) :
    (∀ i j k l p q, 0 < p → 0 < q → (Answer f i j k l p q ↔ Answer g i j k l p q)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i j, dist (g i) (g j) = c * dist (f i) (f j) :=
  recover f g

end Ratios

section SpeedTests

open Speed

/-- SHORT. The cell x takes three values and y is a bit. -/
theorem repeated_echo {m : ℕ} (hm : 0 < m) {v : ℝ} (hv : 0 < v) (hs : v < 1) :
    Nat.card (Echo.program m).Op = 3*m + 8 ∧
    (Possible (world (factor_gt hv hs)) (Echo.program m) Echo.values ↔
      ((m : ℝ) - 1) / (m + 1) < v) :=
  ⟨Echo.card_op m, Echo.speed_iff hm hv hs⟩

theorem echo_placement {m : ℕ} (hm : 0 < m) {K : ℝ} (hk : 1 < K) (x u v : Fin 3) :
    (∃ E : Execution (Echo.program m) (world hk), E.regLine false = x ∧
      E.line 1 = u ∧ E.line 2 = v ∧ E.Produces Echo.values) ↔
    x = 0 ∧ u = 1 ∧ v = 2 ∧ (m : ℝ) < K :=
  Echo.placement_iff hm hk x u v

/-- ECHOES. One program per rational threshold with all positions free. -/
theorem rational_speed {p q : ℕ} (hp : 0 < p) (hpq : p < q) {v : ℝ} (hv : 0 < v) (hs : v < 1) :
    Nat.card (Relay.test p q).program.Op = 10*q - 2*p + 10 ∧
    (Possible (world (factor_gt hv hs)) (Relay.test p q).program (Relay.test p q).intended ↔
      (p : ℝ) / q < v) :=
  ⟨Relay.size hpq, Relay.speed_iff hp hpq hv hs⟩

theorem recover_speed {v w : ℝ} (hv : 0 < v) (hs : v < 1) (hw : 0 < w) (ht : w < 1) :
    (∀ (P : Program) (z : P.Op → ℕ),
      Possible (world (factor_gt hv hs)) P z ↔ Possible (world (factor_gt hw ht)) P z) ↔ v = w :=
  Relay.recover hv hs hw ht

end SpeedTests

section Dimension

open Views

/-- GEOMETRY. One reader for each subset, with n single-write registers. -/
theorem all_views (d n : ℕ) :
    Nat.card {w : (program n).Op // ∃ r, (program n).IsWrite w r} = n ∧
    Nat.card (program n).Op = n + 2 ^ n * n ∧
    (Possible (World.rest (EuclideanSpace ℝ (Fin d))) (program n) (values n) ↔
      n ≤ if d ≤ 1 then d + 1 else d + 2) ∧
    (Possible (World.moving (EuclideanSpace ℝ (Fin d))) (program n) (values n) ↔
      n ≤ if d ≤ 1 then d + 1 else d + 2) :=
  ⟨write_count n, operation_count n, threshold d n, (moving_iff _ n).trans (threshold d n)⟩

theorem distinguish_dimensions {d e : ℕ} (h : d < e) :
    let n := capacity d + 1
    Possible (World.rest (EuclideanSpace ℝ (Fin e))) (program n) (values n) ∧
      ¬ Possible (World.moving (EuclideanSpace ℝ (Fin d))) (program n) (values n) :=
  distinguishes h

/-- This is a statement about probes of the same events in both time directions. -/
theorem two_sided_views (d n : ℕ) :
    (∃ (t : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
      Shattered t x ∧ Shattered (fun i => -t i) x) ↔ n ≤ d + 1 :=
  two_sided_iff d n

end Dimension

section Universality

variable [MetricSpace X]

omit [Nonempty X] in
/-- ONEPOINT. One approximate Hamming table handles every order of up to n events. -/
theorem hamming_orders {n : ℕ} (hc : Hamming.Copy X n) {E : Type} [Finite E]
    (hn : Nat.card E ≤ n) (r : E → E → Prop) [IsStrictOrder E r] : OccursOver X r :=
  hc.occursOver hn r

/-- ONEPOINT. Both threads and registers can move. Only read values are specified. -/
theorem hamming_outcomes (hX : ShortestPaths X) (hc : ∀ n, Hamming.Copy X n)
    {M : World} {P : Program} {v : P.Op → ℕ} (h : Possible M P v) :
    Possible (World.moving X) P v :=
  Hamming.possible hX hc h

end Universality

/-- CIRCLE-ORDERS. A linear extension with a rule on four entries characterizes
the finite orders over a spatial circle. The entries need not be consecutive. -/
theorem circle_orders {E : Type} [Finite E] (r : E → E → Prop) [IsStrictOrder E r] :
    OccursOver (AddCircle (1 : ℝ)) r ↔
      ∃ l : E → ℝ, Function.Injective l ∧ (∀ a b, r a b → l a < l b) ∧
        ∀ a b c d, l a < l b → l b < l c → l c < l d →
          ¬r a b → ¬r b c → ¬r c d → ¬r a d → ¬r a c ∧ ¬r b d := by
  rw [CircleOrders.occurs_iff]
  constructor
  · rintro ⟨l, h⟩
    exact ⟨l, h.inj, fun _ _ => h.mono, fun _ _ _ _ => h.four⟩
  · rintro ⟨l, hinj, hm, hf⟩
    exact ⟨l, hinj, fun {_ _} => hm _ _, fun {_ _ _ _} => hf _ _ _ _⟩

/-- CIRCLE-ORDERS. A single cyclic rule on three events also suffices. -/
theorem circle_triples {E : Type} [Finite E] (r : E → E → Prop) [IsStrictOrder E r] :
    OccursOver (AddCircle (1 : ℝ)) r ↔
      ∃ f : E ≃ Fin (Nat.card E), ∀ a b z, r a b → ¬r a z → ¬r z a → ¬r b z → ¬r z b →
        (f a < f b ∧ f b < f z) ∨ (f b < f z ∧ f z < f a) ∨ (f z < f a ∧ f a < f b) :=
  CircleOrders.sweep_iff

/-- CIRCLE-ORDERS. The same class in the language of affine permutations. -/
theorem circle_shi {E : Type} [Finite E] (r : E → E → Prop) [IsStrictOrder E r] :
    OccursOver (AddCircle (1 : ℝ)) r ↔
      ∃ (f : E ≃ Fin (Nat.card E)) (w : E → ℤ),
        (Function.Injective fun i => w i % (Nat.card E : ℤ)) ∧
        ∀ i j, r i j ↔ (f j < f i ∧ w i < w j) ∨ w i + (Nat.card E : ℤ) < w j := by
  rw [CircleOrders.shi_iff]
  exact ⟨fun ⟨f, w, h⟩ => ⟨f, w, h.residues, h.cmp⟩, fun ⟨f, w, h, e⟩ => ⟨f, w, h, e⟩⟩

/-- CIRCLE-ORDERS. There is a grid realization with a prescribed positive margin. -/
theorem circle_grid {E : Type} [Finite E] (r : E → E → Prop) [IsStrictOrder E r] :
    OccursOver (AddCircle (1 : ℝ)) r ↔
      ∃ T X : E → ℤ, let n : ℝ := Nat.card E
        let t := fun i => (T i : ℝ) / (2*n)
        let x := fun i => ((X i : ℝ) / (2*n) : ℝ)
        let d := fun i j => dist (↑(x i) : AddCircle (1 : ℝ)) (↑(x j))
        (∀ i j, r i j → d i j + 1/n ≤ t j - t i) ∧
        ∀ i j, i ≠ j → ¬ r i j → ¬ r j i → |t j - t i| + 1/n ≤ d i j :=
  CircleOrders.grid_iff

/-- THREE-CHAINS. An arbitrary partition into at most three chains. -/
theorem circle_three_chains {E : Type} [Finite E] (r : E → E → Prop) [IsStrictOrder E r]
    (c : E → Fin 3) (hc : ∀ i j, c i = c j → i = j ∨ r i j ∨ r j i) :
    OccursOver (AddCircle (1 : ℝ)) r :=
  CircleOrders.of_three_chains hc

/-- THREE-CHAINS. The source can have horizons. The target bodies are chosen afresh. -/
theorem circle_three_reads {M : World} (c : M.Line ↪ Fin 3) {P : Program}
    {v : P.Op → ℕ} (h : Possible M P v) :
    ∃ B : M.Line → Body (AddCircle (1 : ℝ)), Possible (CircleOrders.onCircle M B) P v :=
  CircleOrders.copy_reads c h

/-- THREE-CHAINS. Exact first arrivals for bijective arrival maps when the
two loops through all three lines advance strictly. No rest condition. -/
theorem circle_three_arrivals (α : Fin 3 → Fin 3 → ℝ ≃o ℝ)
    (self : ∀ i s, α i i s = s)
    (relay : ∀ i j k s, α i k s ≤ α j k (α i j s))
    (cw : ∀ s, s < α 2 0 (α 1 2 (α 0 1 s)))
    (ccw : ∀ s, s < α 1 0 (α 2 1 (α 0 2 s))) :
    ∃ (b : Fin 3 → Curve (AddCircle (1 : ℝ))) (t : Fin 3 → ℝ ≃o ℝ),
      ∀ i j s, (b i).Arrives (b j) (t i s) (t j (α i j s)) :=
  CircleClocks.exact_arrivals α self relay cw ccw

section Compact

open DimensionTest

/-- COMPACT. Arrival exactly on the light cone counts as reaching the event. -/
theorem subset_obstruction {d : ℕ} (hd : 0 < d) :
    ¬ ∃ e : Middle (d + 2) → ℝ × EuclideanSpace ℝ (Fin d),
      ∀ S T, Reach (e S) (e T) ↔ S.1 ⊆ T.1 :=
  not_signal_order hd

theorem thirty_five (d : ℕ) :
    Nat.card program.Op = 35 ∧
    (Possible (World.rest (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d) ∧
    (Possible (World.moving (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d) :=
  ⟨card_program, rest_iff, moving_iff⟩

theorem thirty_five_curved (R : Set.Ioi (0 : ℝ)) :
    Possible (World.rest (RoundSphere R)) program values ∧
    ¬ Possible (World.rest UpperHalfPlane) program values ∧
    ¬ Possible (World.moving UpperHalfPlane) program values :=
  ⟨possible_sphere R, not_rest_hyperbolic, not_moving_hyperbolic⟩

end Compact

section Forty

open DimensionForty Metric Manifold Bundle
open scoped ContDiff

omit [Nonempty X] in
/-- COMPACT. Even an exact arrival counts as a signal. A subset of a
round sphere inherits its arc distances from the whole sphere. -/
theorem sphere_subset_obstruction {d : ℕ} (hd : 0 < d) [MetricSpace X]
    (R : Set.Ioi (0 : ℝ)) (f : X → EuclideanSpace ℝ (Fin (d+1)))
    (hf : ∀ x, ‖f x‖ = 1) (hR : ∀ x y, dist x y = R.val * Real.arccos (inner ℝ (f x) (f y)))
    (o : ℝ × X) :
    ¬ ∃ e : Middle (d+2) → ℝ × X, (∀ S, Spacelike o (e S)) ∧
      ∀ S T, Reach (e S) (e T) ↔ S.1 ⊆ T.1 :=
  SpherePatch.not_signal_order hd R f hf hR o

/-- Five extra operations, one common writer for the four singletons. -/
theorem forty (d : ℕ) :
    Nat.card program.Op = 40 ∧ Nat.card program.Thread = 8 ∧ Nat.card program.Reg = 11 ∧
    (Possible (World.rest (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d) ∧
    (Possible (World.moving (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d) :=
  ⟨card_program, Nat.card_fin _, Nat.card_fin _, rest_iff, moving_iff⟩

theorem forty_curved (R : Set.Ioi (0 : ℝ)) :
    ¬ Possible (World.rest (RoundSphere R)) program values ∧
    ¬ Possible (World.moving (RoundSphere R)) program values ∧
    ¬ Possible (World.rest UpperHalfPlane) program values ∧
    ¬ Possible (World.moving UpperHalfPlane) program values :=
  ⟨not_rest_sphere R, not_moving_sphere R, not_rest_hyperbolic, not_moving_hyperbolic⟩

/-- The prescribed sites can deviate from the rescaled certificate. -/
theorem forty_sites [MetricSpace X] (a : Fin 8 → X) (b : Fin 11 → X) {s : ℝ} (hs : 0 < s)
    (h : ∀ i r, |dist (a i) (b r) - s * dist (threadSite i) (cellSite r)| ≤ s/32) :
    ∃ E : Execution program (World.rest X), E.line = a ∧ E.regLine = b ∧ E.Produces values :=
  at_approximate_sites a b hs h

/-- The local replay step applies to every finite program at rest.
It preserves the order of actual writes on each register. -/
theorem local_replay [MetricSpace X] {m d : ℕ} {p : X} {ρ : ℝ} {P : Program}
    (hp : FlatAt d p) (hd : m ≤ d) (hρ : 0 < ρ)
    (E : Execution P (World.rest (EuclideanSpace ℝ (Fin m)))) :
    ∃ F : Execution P (World.rest X), (∀ i, F.line i ∈ ball p ρ) ∧ (∀ r, F.regLine r ∈ ball p ρ) ∧
      (∀ r w i, E.Known r w i ↔ F.Known r w i) ∧
      (∀ r u w, P.IsWrite u r → P.IsWrite w r → (E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w)) ∧
      (∀ v, E.Produces v ↔ F.Produces v) ∧ ∀ r v, E.Final r v ↔ F.Final r v :=
  hp.replay_rest hd hρ E

theorem forty_local [MetricSpace X]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsRiemannianManifold 𝓘(ℝ, V) X] (hd : 3 ≤ Module.finrank ℝ V)
    (p : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Execution program (World.rest X), F.Produces values ∧
      (∀ i, F.line i ∈ ball p ρ) ∧ ∀ r, F.regLine r ∈ ball p ρ :=
  DimensionForty.riemannian V hd p hρ

end Forty

section Curvature

open Real Filter Topology Metric Manifold Bundle
open scoped ContDiff

variable [MetricSpace X]

/-- SPACES. The bits stand for the 12-, 19- and 29-operation read outcomes,
in that order. The hypothesis on X describes a geodesic tree with a branch. -/
theorem six_spaces (L : ℝ) [Fact (0 < L)] (R : Set.Ioi (0:ℝ)) :
    ShapeAnswers ℝ false false false ∧
    (∀ {X : Type} [MetricSpace X] [Nonempty X], ShortestPaths X → (¬ FourPointGap X 0) →
      ∀ p a b c : X, p ≠ a → p ≠ b → p ≠ c → dist a b = dist p a + dist p b →
        dist b c = dist p b + dist p c → dist c a = dist p c + dist p a → ShapeAnswers X false false true) ∧
    ShapeAnswers (AddCircle L) false true false ∧
    (∀ d : ℕ, 2 ≤ d → ShapeAnswers (EuclideanSpace ℝ (Fin d)) true false false) ∧
    ShapeAnswers (RoundSphere R) true true false ∧
    ShapeAnswers UpperHalfPlane true false true :=
  ⟨ShapeAnswers.line, (by intro X _ _ paths hg p a b c; exact ShapeAnswers.tree paths hg),
    ShapeAnswers.circle L, fun _ => ShapeAnswers.euclidean, ShapeAnswers.sphere R, ShapeAnswers.hyperbolic⟩

/-- MINIMAL. The four loops suffice even when none of the six sites can change. -/
theorem seventeen_sites (A B C x y z : X) :
    (∃ E : Execution Seventeen.program (World.rest X), E.line = ![A,B,C] ∧ E.regLine = ![x,y,z] ∧
      E.Produces Seventeen.values) ↔
    dist A x + dist C x + dist C z + dist B z < dist A y + dist B y ∧
    3 * (dist A x + dist B x) < dist A y + dist B y ∧
    dist A y + dist C y < dist A z + dist C z ∧
    dist A y + dist B z + 2 * dist C z < dist A z + dist B y :=
  Seventeen.at_sites_iff A B C x y z

/-- BEND. Four threads and seven bits, with every read asking for 1. -/
theorem fifty_five :
    Nat.card Bend.program.Op = 55 ∧ Nat.card Bend.program.Thread = 4 ∧
    Nat.card Bend.program.Reg = 7 ∧ (∀ i r v, Bend.program.act i = .write r v → v ≤ 1) ∧
    ∀ i, Bend.values i = 1 :=
  ⟨Bend.card_program, Bend.bits.1, Bend.bits.2.1, Bend.bits.2.2, fun _ => rfl⟩

theorem bend_comparisons {E : Execution Bend.program (World.rest X)} (hr : E.Produces Bend.values) :
    Bend.Conditions (X := X) (E.regLine 0) (E.line 0) (E.line 1) (E.line 2) :=
  Bend.necessary (X := X) (E := E) hr

theorem bend_schedule {o A B C : X} {t x : ℝ} (h : Bend.Placement o A B C t x) :
    ∃ E : Execution Bend.program (World.rest X),
      E.line = ![A,B,C,o] ∧ E.regLine = ![o,A,B,B,C,C,A] ∧ E.Produces Bend.values :=
  Bend.sufficient h

theorem bend_obstruction (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (Bend.Weighted X → ¬ Possible (World.rest X) Bend.program Bend.values) ∧
    ¬ Possible (World.rest V) Bend.program Bend.values :=
  ⟨Bend.not_possible, Bend.not_possible_inner V⟩

theorem bend_branch (paths : ShortestPaths X) {p a b c : X}
    (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) :
    Possible (World.rest X) Bend.program Bend.values :=
  Bend.branch paths ha hb hc hab hbc hca

/-- RING and SPACES. The two signs give different pairs of answers. -/
theorem curvature_models (L : ℝ) [Fact (0 < L)] (R : Set.Ioi (0:ℝ)) {a : ℝ} (ha : 1 ≤ a) :
    (¬ Possible (World.rest (AddCircle L)) Seventeen.program Seventeen.values) ∧
    (¬ Possible (World.rest (AddCircle L)) Bend.program Bend.values) ∧
    (¬ Possible (World.rest UpperHalfPlane) Seventeen.program Seventeen.values) ∧
    Possible (World.rest UpperHalfPlane) Bend.program Bend.values ∧
    Possible (World.rest (RoundSphere R)) Seventeen.program Seventeen.values ∧
    (¬ Possible (World.rest (RoundSphere R)) Bend.program Bend.values) ∧
    Possible (World.rest (FlatTorus a)) Seventeen.program Seventeen.values ∧
    ¬ Possible (World.rest (FlatTorus a)) Bend.program Bend.values :=
  ⟨Seventeen.circle L, Bend.not_possible (Bend.weighted_circle L),
    Seventeen.impossible hyperbolic_quadrilateral, Bend.hyperbolic,
    Seventeen.possible_sphere R, Bend.not_possible (Bend.weighted_sphere R),
    Seventeen.possible_torus ha, Bend.not_possible (Bend.weighted_torus a)⟩

section Wait

open FourPoint

variable {D h : ℝ} {R : Set.Ioi (0:ℝ)}

theorem wait_circle {L : ℝ} [Fact (0 < L)] (hD : D ≤ L/2) (hh : 0 ≤ h) :
    (Bounded (AddCircle L) D h ↔ h < max 0 (2*D-L/2)) ∧
    ((∃ E : Execution program (World.rest (AddCircle L)), E.issue 2 + h < E.issue 3 ∧
      E.Produces values) ↔ h < L/2) :=
  ⟨bounded_circle_iff hD hh, timed_circle_iff hh⟩

theorem wait_sphere (hD : 0 ≤ D) (hh : 0 ≤ h) :
    (D ≤ π*R → (Bounded (RoundSphere R) D h ↔ h < 2*D - 4*R*arcsin (sin (D/(2*R))/√2))) ∧
    (π*R ≤ D → (Bounded (RoundSphere R) D h ↔ h < π*R)) :=
  ⟨fun hπ => bounded_sphere_iff hD hπ hh, fun hπ => bounded_sphere_of_diameter_le hπ hh⟩

theorem wait_hyperbolic (hD : 0 ≤ D) (hh : 0 ≤ h) :
    (Bounded (HyperbolicPlane R) D h ↔ h < 2*D - 4*R*arsinh (sinh (D/(2*R))/√2)) ∧
    ((∃ E : Execution program (World.rest (HyperbolicPlane R)), E.issue 2 + h < E.issue 3 ∧
      E.Produces values) ↔ h < 2*R*log 2) :=
  ⟨bounded_hyperbolic_scaled_iff hD hh, timed_hyperbolic_scaled_iff hh⟩

theorem wait_ptolemy (hp : SinhPtolemy X) (hx : Extendible X)
    (hh : 0 ≤ h) (he : Bounded X D h) : h < 2*D - 4*arsinh (sinh (D/2)/√2) :=
  bounded_lt_of_sinh_ptolemy hp hx hh he

end Wait

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

section Local

variable [IsManifold (𝓡 d) ∞ X] [IsRiemannianManifold (𝓡 d) X]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)]
  {p : X} {K ρ : ℝ}

omit [Nonempty X] in
/-- The curvature used in the tests agrees with the geometry library's
constant curvature and the coefficient of the local distance expansion. -/
theorem sectional_curvature (hd : 2 ≤ d) (p : X) :
    (∃ K, SectionalCurvature d p K) ∧
    ∀ K, SectionalCurvature d p K →
      (∀ k, HasConstantCurvature (EuclideanSpace ℝ (Fin d)) X k → K = k) ∧
      ∃ F : PlaneCoord → X, F 0 = p ∧ NormalDisk F ∧ Section F K :=
  ⟨SectionalCurvature.exists hd p, fun _ hK => ⟨fun _ => hK.of_constant, hK.normal⟩⟩

/-- Both signs are tested locally. Every thread and register is inside the ball. -/
theorem positive_section (hK : SectionalCurvature d p K) (h : 0 < K) (hρ : 0 < ρ) :
    ∃ E : Execution Seventeen.program (World.rest X), E.Produces Seventeen.values ∧
      (∀ i, E.line i ∈ ball p ρ) ∧ ∀ j, E.regLine j ∈ ball p ρ :=
  Seventeen.positive hK h hρ

theorem negative_section (hK : SectionalCurvature d p K) (h : K < 0) (hρ : 0 < ρ) :
    ∃ E : Execution Bend.program (World.rest X), E.Produces Bend.values ∧
      (∀ i, E.line i ∈ ball p ρ) ∧ ∀ j, E.regLine j ∈ ball p ρ :=
  Bend.negative hK h hρ

theorem wait_cubic (hK : SectionalCurvature d p K) {k : ℝ} (hk : k < K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), FourPoint.Bounded X (2*t) ((2-√2)*(2*t) + √2/48*k*(2*t)^3) :=
  FourPoint.cubic hK hk

omit [Nonempty X] in
/-- ROUND. Two different sectional curvatures at the same point suffice.
The distance on the neighborhood is the ambient distance. -/
theorem round_local (hd : 3 ≤ d) {L : ℝ} (hK : SectionalCurvature d p K) (hL : SectionalCurvature d p L)
    (hne : K ≠ L) {U : Set X} (hU : U ∈ 𝓝 p) : OccursOver U RoundTest.before :=
  RoundTest.local_of_unequal hd hK hL hne hU

omit [Nonempty X] in
/-- Schur's theorem. The hypothesis compares only planes at the same point. -/
theorem schur [ConnectedSpace X] (hd : 3 ≤ d)
    (h : ∀ p : X, ∀ K L, SectionalCurvature d p K → SectionalCurvature d p L → K = L) :
    ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin d)) X k :=
  SectionalCurvature.schur hd h

omit [Nonempty X] in
/-- ROUND. The 35-event test for constant curvature does not require compactness. -/
theorem round_constant [ConnectedSpace X] (hd : 3 ≤ d) (h : ¬ OccursOver X RoundTest.before) :
    ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin d)) X k :=
  RoundTest.constant_of_missing hd h

end Local

theorem seventeen_two_paths (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    {p q : X} (ht : TwoPaths p q) : Possible (World.rest X) Seventeen.program Seventeen.values :=
  Seventeen.of_two_paths hd hX ht

theorem seventeen_closed (hd : 2 ≤ d) (hX : IsClosedRiemannian d X) :
    Possible (World.rest X) Seventeen.program Seventeen.values :=
  Seventeen.closed hd hX

theorem seventeen_loop (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) (ht : ¬ SimplyConnectedSpace X) :
    Possible (World.rest X) Seventeen.program Seventeen.values :=
  Seventeen.of_not_simplyConnected hd hX ht

/-- SPACES. No shortest essential loop is assumed. -/
theorem nineteen_loop (hX : IsCompleteRiemannian d X) (ht : ¬ SimplyConnectedSpace X) :
    Possible (World.rest X) Nineteen.program Nineteen.values :=
  have := hX.complete
  have := hX.distance
  Nineteen.of_complete_riemannian (EuclideanSpace ℝ (Fin d)) ht

theorem bend_comparison (hX : IsCompleteRiemannian d X) (hc : CBBZeroComparison X) :
    ¬ Possible (World.rest X) Bend.program Bend.values :=
  Bend.not_possible (Bend.weighted_of_cbb hX hc)

theorem both_impossible (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    (h₁ : ¬ Possible (World.rest X) Seventeen.program Seventeen.values)
    (h₂ : ¬ Possible (World.rest X) Bend.program Bend.values) :
    ContractibleSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K = 0 :=
  flat_of_impossible hd hX h₁ h₂

theorem wait_loop (hX : IsCompleteRiemannian d X) (ht : ¬ SimplyConnectedSpace X) {c : ℝ} (hc : c < 1) :
    ∃ D > 0, ∃ h ≥ 0, c * D < h ∧ FourPoint.Bounded X D h :=
  have := hX.complete
  have := hX.distance
  FourPoint.wait_of_complete_riemannian (EuclideanSpace ℝ (Fin d)) ht hc

theorem wait_flat_bound (hX : IsCompleteRiemannian d X)
    (hw : ∀ D : ℝ, 0 < D → ¬ FourPoint.Bounded X D ((2-√2)*D)) :
    SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 :=
  FourPoint.flat_cutoff hX hw

theorem wait_negative_bound (hX : IsCompleteRiemannian d X) {R : ℝ} (hR : 0 < R)
    (hw : ∀ D : ℝ, 0 < D → ¬ FourPoint.Bounded X D (2*D - 4*R*arsinh (sinh (D/(2*R))/√2))) :
    SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2) :=
  FourPoint.negative_cutoff hX hR hw

omit [Nonempty X] in
/-- Local comparison suffices in a proper simply connected geodesic space. -/
theorem local_to_global [ProperSpace X] [SimplyConnectedSpace X]
    (hs : ShortestPaths X) (h : LocalCATZero X) : CATZeroComparison X :=
  h.global hs

/-- SPACES. Both directions, with no global comparison assumption. -/
theorem cartan_hadamard (hX : IsCompleteRiemannian d X) :
    CATZeroComparison X ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 :=
  catZeroComparison_iff hX

theorem seventeen_criterion (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) :
    ¬ Possible (World.rest X) Seventeen.program Seventeen.values ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 :=
  Seventeen.impossible_iff hd hX

theorem nineteen_nonpositive (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) :
    ¬ Possible (World.rest X) Nineteen.program Nineteen.values ↔ SimplyConnectedSpace X :=
  Nineteen.impossible_iff_of_nonpositive hX hk

theorem wait_flat_criterion (hX : IsCompleteRiemannian d X) :
    (∀ D : ℝ, 0 < D → ¬ FourPoint.Bounded X D ((2-√2)*D)) ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 :=
  FourPoint.flat_cutoff_iff hX

theorem seventeen_wait (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) :
    Possible (World.rest X) Seventeen.program Seventeen.values ↔
      ∃ D : ℝ, 0 < D ∧ FourPoint.Bounded X D ((2-√2)*D) :=
  Seventeen.iff_wait hd hX

omit [Nonempty X] in
/-- Local comparison from below needs no assumption about loops. -/
theorem local_to_global_below [ProperSpace X] (hs : ShortestPaths X)
    (h : LocalCBBZero X) : CBBZeroComparison X :=
  h.global hs

theorem toponogov_zero (hX : IsCompleteRiemannian d X) :
    CBBZeroComparison X ↔ ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K :=
  cbbZeroComparison_iff hX

theorem bend_weighted_criterion (hX : IsCompleteRiemannian d X) :
    Bend.Weighted X ↔ ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K :=
  Bend.weighted_iff hX

/-- BEND. Free positions at rest, read values alone, in every dimension. -/
theorem bend_criterion (hX : IsCompleteRiemannian d X) :
    Possible (World.rest X) Bend.program Bend.values ↔
      ∃ p : X, ∃ K, SectionalCurvature d p K ∧ K < 0 :=
  Bend.possible_iff_negative hX

theorem twenty_nine_nonnegative (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K) :
    ¬ Possible (World.rest X) TwentyNine.program TwentyNine.values :=
  TwentyNine.impossible_of_nonnegative hX hk

theorem both_flat_criterion (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) :
    ((¬ Possible (World.rest X) Seventeen.program Seventeen.values) ∧
      ¬ Possible (World.rest X) Bend.program Bend.values) ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K = 0 :=
  both_impossible_iff_flat hd hX

omit [Nonempty X] in
theorem flat_euclidean (hX : IsCompleteRiemannian d X) (ht : SimplyConnectedSpace X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K = 0) :
    Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin d)) :=
  hX.euclidean_of_flat ht hk

omit [Nonempty X] in
theorem profiles_in_dimension_one [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    (hs : ShortestPaths X) : TwoProfiles X :=
  twoProfiles_of_dimension_one hs

/-- SPACES. Each negative answer quantifies over its own placements and schedules. -/
theorem both_impossible_classification (hX : IsCompleteRiemannian d X) :
    ((¬ Possible (World.rest X) Seventeen.program Seventeen.values) ∧
      ¬ Possible (World.rest X) Bend.program Bend.values) ↔
      Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin d)) ∨ (d = 1 ∧ IsIntrinsicCircle X) :=
  both_impossible_iff hX

omit [Nonempty X] in
/-- The midpoint comparison holds at every scale. -/
theorem cartan_hyperbolic (hX : IsCompleteRiemannian d X) (ht : SimplyConnectedSpace X)
    {R : ℝ} (hR : 0 < R) (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2)) :
    CoshOn R (Set.univ : Set X) :=
  PhysicalMemory.cartan_hyperbolic hX ht hR hk

omit [Nonempty X] in
theorem hyperbolic_ptolemy (hX : IsCompleteRiemannian d X) (ht : SimplyConnectedSpace X)
    {R : ℝ} (hR : 0 < R) (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2))
    (A B C x : X) :
    sinh (dist A B / (2*R)) * sinh (dist C x / (2*R)) ≤
      sinh (dist A C / (2*R)) * sinh (dist B x / (2*R)) +
      sinh (dist C B / (2*R)) * sinh (dist A x / (2*R)) :=
  (cartan_hyperbolic hX ht hR hk).ptolemy hR hX.shortestPaths A B C x

theorem wait_negative_criterion (hX : IsCompleteRiemannian d X) {R : ℝ} (hR : 0 < R) :
    (∀ D : ℝ, 0 < D → ¬ FourPoint.Bounded X D (2*D - 4*R*arsinh (sinh (D/(2*R))/√2))) ↔
    SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2) :=
  FourPoint.negative_cutoff_iff hX hR

/-- SPACES. Only AB and Cx are bounded, all positions are free, and
the wait between two reads must strictly exceed the threshold. -/
theorem wait_cutoff {D h : ℝ} (hh : 0 ≤ h) :
    FourPoint.Bounded X D h ↔ h < FourPoint.cutoff X D :=
  FourPoint.bounded_iff_lt_cutoff hh

theorem wait_criterion (hX : IsCompleteRiemannian d X) {k : ℝ} (hk : k ≤ 0) :
    (∀ D : ℝ, 0 < D → FourPoint.cutoff X D ≤ FourPoint.modelWait k D) ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ k :=
  FourPoint.cutoff_iff hX hk

theorem max_section (hX : IsClosedRiemannian d X) (hd : 2 ≤ d) :
    ∃ p : X, ∃ K : ℝ, SectionalCurvature d p K ∧ ∀ q : X, ∀ L, SectionalCurvature d q L → L ≤ K :=
  hX.max_section hd

/-- The radius works for all quadruples, without a hypothesis on loops. -/
theorem wait_small_comparison (hX : IsClosedRiemannian d X) {k : ℝ} (hk : k ≠ 0)
    (hK : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ k) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), ∀ h, 0 ≤ h → FourPoint.Bounded X D h →
      vs k D < 2 * vs k (D-h/2) :=
  FourPoint.small_wait hX hk hK

theorem wait_cubic_upper (hX : IsClosedRiemannian d X) {K k : ℝ}
    (hK : ∀ p : X, ∀ L, SectionalCurvature d p L → L ≤ K) (hk : K < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬ FourPoint.Bounded X (2*t) ((2-√2)*(2*t) + √2/48*k*(2*t)^3) :=
  FourPoint.cubic_upper hX hK hk

/-- SPACES. The cubic coefficient of the measured cutoff determines
the largest sectional curvature, including its sign. -/
theorem wait_asymptotic (hX : IsClosedRiemannian d X) (hd : 2 ≤ d) :
    ∃ p : X, ∃ K : ℝ, SectionalCurvature d p K ∧
      (∀ q : X, ∀ L, SectionalCurvature d q L → L ≤ K) ∧
      Tendsto (fun D : ℝ => (FourPoint.cutoff X D - (2-√2)*D) / D^3) (𝓝[>] 0) (𝓝 (√2/48*K)) :=
  FourPoint.longest_wait_asymptotic hX hd

end Curvature

/-- ROUND. The two antichains and all their comparisons. -/
theorem round_order :
    Fintype.card RoundTest.Event = 35 ∧ IsStrictOrder RoundTest.Event RoundTest.before :=
  ⟨RoundTest.card, inferInstance⟩

omit [Nonempty X] in
/-- ROUND. Any radius is allowed. Positions and times are free. -/
theorem round_exclusion [MetricSpace X] (h : Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4)))) :
    ¬ OccursOver X RoundTest.before :=
  RoundTest.round h

theorem round_flat : ¬ OccursOver (EuclideanSpace ℝ (Fin 3)) RoundTest.before :=
  RoundTest.flat

open Manifold Bundle in
omit [Nonempty X] in
/-- ROUND. Reduction to constant curvature and a pair of shortest routes. -/
theorem round_or_short_cut [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]
    (hX : IsClosedRiemannian 3 X) (h : ¬ OccursOver X RoundTest.before) :
    Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) ∨
      ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin 3)) X k ∧
        ∀ x : X, ∃ y, TwoPaths x y ∧ Short k (dist x y) :=
  RoundTest.round_or_short_cut hX h

omit [Nonempty X] in
/-- ROUND. Use the two routes for one target and keep the other 34 events near the source. -/
theorem round_two_paths [MetricSpace X] {k r e : ℝ} (H : ConstantSpace X k r e 3)
    {p q : X} (ht : TwoPaths p q) (hs : Short k (dist p q)) : OccursOver X RoundTest.before :=
  RoundTest.two_paths H ht hs

open Manifold Bundle in
omit [Nonempty X] in
/-- ROUND. Absence of the specified 35-event order identifies the round sphere up to scale. -/
theorem round_iff [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]
    (hX : IsClosedRiemannian 3 X) :
    ¬ OccursOver X RoundTest.before ↔ Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) :=
  RoundTest.round_iff hX

open Manifold Bundle RoundTest.Shorter in
omit [Nonempty X] in
/-- ROUND-DIMENSIONS. Deleting the last target with signs (+,−,−)
preserves the three-dimensional characterization. -/
theorem round_shorter [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]
    (hX : IsClosedRiemannian 3 X) :
    Fintype.card Mark = 34 ∧ IsStrictOrder Mark earlier ∧
      (¬ OccursOver X earlier ↔ Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4)))) :=
  ⟨RoundTest.Shorter.count, inferInstance, RoundTest.Shorter.round_iff hX⟩

/-- ROUND. Among patterns forcing precisely this order on the same labelled
events, both standard translations give the smallest possible counts
when applied to this pattern. -/
theorem round_pattern :
    RoundTest.pattern.Forces (Equiv.refl RoundTest.Event) RoundTest.before ∧
    Nat.card RoundTest.pattern.program.Op = 979 ∧
    Nat.card RoundTest.pattern.programAtWriter.Op = 732 ∧
    ∀ (Q : Pattern) (e : RoundTest.Event ≃ Q.Event), Q.Forces e RoundTest.before →
      979 ≤ Nat.card Q.program.Op ∧ 732 ≤ Nat.card Q.programAtWriter.Op :=
  ⟨RoundTest.forces, RoundTest.size, RoundTest.size_at_writer, fun _ _ h => RoundTest.pattern_lower h⟩

open Manifold Bundle in
/-- ROUND. A fixed read outcome is impossible exactly on a round sphere.
Threads and registers may move independently. -/
theorem round_program [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]
    (hX : IsClosedRiemannian 3 X) :
    ¬ Possible (World.moving X) RoundTest.pattern.program RoundTest.pattern.intended ↔
      Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) :=
  RoundTest.program_iff hX

open Manifold Bundle in
/-- ROUND. The same test with each register following its writer. -/
theorem round_at_writer [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]
    (hX : IsClosedRiemannian 3 X) :
    ¬ PossibleAtWriter (World.moving X) RoundTest.pattern.programAtWriter RoundTest.pattern.intendedAtWriter ↔
      Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) :=
  RoundTest.at_writer_iff hX

section Knowledge

open PhysicalMemory.Knowledge

/-- KNOWLEDGE, Theorem 1. The copy chooses all player and register lines
and times anew, preserving local order. One such choice must reproduce the
exact partition at every checkpoint across all assignments. -/
theorem knowledge_replay (M N : World) :
    Replays M N ↔ ∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v :=
  replays_iff

/-- KNOWLEDGE. Requiring only a superset of the visible bits would be
vacuous. Even a single chosen line of any target world suffices. -/
theorem knowledge_more {M N : World} {P : Program} (p : N.Line) (hf : Fresh P)
    (E : Execution P M) :
    ∃ F : Execution P N, (∀ t, F.line t = p) ∧ (∀ r, F.regLine r = p) ∧
      ∀ i, Checkpoint P i → Seen E i ⊆ Seen F i :=
  more_information p hf E

/-- KNOWLEDGE, Theorem 2. Given readers and deadlines on a line.
The single unknown is the register position. -/
theorem knowledge_four {I : Type} [Finite I] (p : ℝ) (b t : I → ℝ) (want : I → Prop) :
    (∃ m, ∀ i, want i ↔ Hears p (b i) (t i) m) ↔
      ∀ S : Finset I, S.card ≤ 4 → ∃ m, ∀ i ∈ S, want i ↔ Hears p (b i) (t i) m :=
  four_suffice p b t want

/-- DISCLOSURE. The same two members suffice to pool all replies from one release,
regardless of the number or placements of its registers. -/
theorem knowledge_two {I : Type} (p : ℝ) (b t : I → ℝ) (S : Finset I) (hne : S.Nonempty) :
    ∃ l ∈ S, ∃ r ∈ S, ∀ i ∈ S, ∀ m, Hears p (b i) (t i) m →
      Hears p (b l) (t l) m ∨ Hears p (b r) (t r) m :=
  two_cover p b t S hne

/-- DISCLOSURE. One-step lifting of alternatives is exact for the whole
language, including arbitrary nesting and common knowledge. -/
theorem knowledge_formulas {I H W : Type} (π : W → H) (R : I → W → W → Prop)
    (T : I → H → H → Prop) :
    Projects π R T ↔ ∀ (φ : Knowledge.Formula I H) x,
      Holds π R φ x ↔ Holds id T φ (π x) :=
  projects_iff

/-- KNOWLEDGE. When all assignments are possible and each observer sees
a fixed subset of the coordinates, one pass through a list is enough. -/
theorem knowledge_iterated {I C A : Type} (V : I → Set C) (l : List I)
    (φ : Knowledge.Formula I (C → A)) (x : C → A) :
    Holds id (fun i => Agree (V i)) (l.foldr Knowledge.Formula.knows φ) x ↔
      Holds id (fun i => Agree (V i)) (.common {i | i ∈ l} φ) x :=
  iterated_iff_common V l φ x

/-- KNOWLEDGE. For two readers, a fixed nesting order suffices for every
fact precisely when their indistinguishability relations commute. -/
theorem knowledge_commute {H A B : Type} (a : H → A) (b : H → B) :
    (∀ (φ : Knowledge.Formula Bool H) x,
      Holds id (twoViews a b) (.knows false (.knows true φ)) x ↔
      Holds id (twoViews a b) (.common Set.univ φ) x) ↔
      Relation.Comp (twoViews a b false) (twoViews a b true) =
      Relation.Comp (twoViews a b true) (twoViews a b false) :=
  (nested_iff_rectangular a b).trans (rectangular_iff_commute a b)

/-- KNOWLEDGE. A restricted list of n+1 pairs. At the first pair a fact
holds through n-1 levels of "everyone knows" and fails at level n. -/
theorem knowledge_depth (n : ℕ) :
    Function.Injective (fun i : Fin (n + 1) => (firstRecord i, secondRecord i)) ∧
    ∀ (d : ℕ) (i : Fin (n + 1)),
      Holds id (twoViews firstRecord secondRecord)
        (everyone d (.fact fun j : Fin (n + 1) => j.val < n)) i ↔ i.val + d < n :=
  ⟨records_injective n, alternating_depth n⟩

/-- KNOWLEDGE. With at most m and n possible records, the least uniform
depth at which "everyone knows" iterated equals common knowledge. -/
theorem knowledge_depth_minimum {m n : ℕ} (hm : 1 < m) (hn : 0 < n) (hle : n ≤ m) :
    IsLeast {d | SufficientDepth m n d} (if n = m then 2*n - 2 else 2*n - 1) :=
  least_depth hm hn hle

/-- KNOWLEDGE. If only one alternating sequence is tested, starting with
the reader with at most m records, the least uniform length changes. -/
theorem knowledge_order {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    IsLeast {d | SufficientOrder m n d} (min (2*m - 1) (2*n)) :=
  least_order hm hn

/-- DISCLOSURE, Theorem 1. The sender may name the common-knowledge
components of each audience, and this conveys everything permitted. -/
theorem knowledge_deterministic {I C H : Type} [Finite H] (V : I → Set C) (E : I → Setoid H) :
    Deterministic V E ↔ ∀ i h k, (∀ c ∈ V i, Component V E c h k) → (E i).r h k :=
  deterministic_iff V E

/-- DISCLOSURE, Theorem 2. A fully informed sender may use private
randomness. Only possibilities are specified, with no prior data at readers. -/
theorem knowledge_coins {I C H : Type} [Finite H] [Finite I] [Finite C]
    (V : I → Set C) (E : I → Setoid H) :
    WithCoins V E ↔ MonotoneViews V E :=
  withCoins_iff V E

/-- DISCLOSURE. If the source coins cannot vary any word seen by two
different observers at a fixed input, a deterministic solution exists. -/
theorem knowledge_shared {I C H W A : Type} [Finite H] (V : I → Set C)
    (E : I → Setoid H) (π : W → H) (f : W → C → A) (hπ : Function.Surjective π)
    (hp : Projects π (fun i x y => Agree (V i) (f x) (f y)) (fun i => (E i).r))
    (hs : StableShared V π f) : Deterministic V E :=
  deterministic_of_stable V E π f hπ hp hs

/-- SENDERS. Each sender has local data, private coins and a separate shared
coin on each incident edge. Each observer sees its own prior data and a
prescribed subset of the simultaneous outputs. Arbitrary finite words. -/
theorem knowledge_network {I C H : Type} [Finite H] [Finite I] [Finite C]
    (G : C → C → Prop) (A : C → Setoid H) (V : I → Set C) (B E : I → Setoid H) :
    Network.Realizes G A V B E ↔ Network.Criterion G A V B E :=
  Network.realizes_iff

/-- VISIBILITY, Theorem 1. At rest, inclusion of the possible register
sites exactly recovers the causal order iff ordinary balls have the stated
containment property. No geodesic or compactness hypothesis. -/
theorem knowledge_sites {Y : Type} [MetricSpace Y] : SiteOrder Y ↔ BallOrder Y :=
  siteOrder_iff

/-- VISIBILITY, Theorem 2. One fixed release from a fully informed sender
with private coins. Count sites, allowing arbitrary finite words. -/
theorem knowledge_causal {Y I H : Type} [MetricSpace Y] [Finite I] [Finite H]
    (hb : BallOrder Y) (p : Y) (b : I → Y) (t : I → ℝ) (E : I → Setoid H) :
    (∃ m : Option (I × I) → Y, WithCoins (Channels p b t m) E) ↔ CausalViews p b t E :=
  causal_iff hb p b t E

/-- VISIBILITY, Theorem 2. Choose the sites once for every finite input set
and every list of target partitions, with no need for diagonal pairs. -/
theorem knowledge_uniform_sites {Y I : Type} [MetricSpace Y] [Finite I] (hb : BallOrder Y)
    (p : Y) (b : I → Y) (t : I → ℝ) :
    ∃ C : Type, Finite C ∧ Nat.card C = Nat.card I * (Nat.card I - 1) + 1 ∧
      ∃ m : C → Y, ∀ (H : Type) [Finite H] (E : I → Setoid H),
        WithCoins (Channels p b t m) E ↔ CausalViews p b t E :=
  uniform_sites hb p b t

/-- VISIBILITY, converse to Theorem 2. Even if sites can depend on the
targets, feasibility of all causal requests forces the ball condition. -/
theorem knowledge_one_release {Y : Type} [MetricSpace Y] : OneRelease Y ↔ BallOrder Y :=
  oneRelease_iff

/-- VISIBILITY, Theorem 3. In a general world, allowing the sender to
schedule later launches makes causal monotonicity sufficient deterministically. -/
theorem knowledge_later {M : World} {I H : Type} [Finite I] [Finite H] (p : M.Line)
    (s : M.clock p) (b : I → M.Line) (t : ∀ i, M.clock (b i)) (E : I → Setoid H) :
    Timed.Realizes p s b t E ↔ Timed.Causal p s b t E :=
  Timed.realizes_iff p s b t E

/-- POOLING. For a fixed source, a uniform finite date bound is equivalent
to one date at zero, even with sites chosen before the input partitions.
Pools are K-tuples of readers with repetitions. -/
theorem knowledge_release_bound {Y K : Type} [MetricSpace Y] [Finite K] [Nonempty K] (p : Y) :
    Release.Bounded K p ↔ ∀ (I : Type) [Finite I] (b : I → Y) (t : I → ℝ),
      ∃ m : Option (I × (K → I)) → Y, ∀ (H : Type) [Finite H] (E : I → Setoid H),
        CausalViews p b t E → Release.Exact K (Release.View p b t (fun _ => 0) m) E :=
  Release.bounded_iff_uniform p

/-- POOLING. From one failed exclusion construct a task for each n.
The upper bound uses n deterministic bits, the lower allows arbitrary
finite words and private coins. -/
theorem knowledge_many_dates {Y K : Type} [MetricSpace Y] [Finite K] [Nonempty K] (p : Y)
    (h : ¬ Release.AtZero K p) (n : ℕ) : Release.Costs K p n :=
  Release.costs h n

/-- POOLING. Simultaneous near equality in the triangle inequalities,
with no compactness or geodesic assumption. -/
theorem knowledge_pool_metric {Y K : Type} [MetricSpace Y] [Finite K] [Nonempty K] :
    Release.Extend K Y ↔ ∀ p : Y, Release.AtZero K p :=
  Release.extend_iff

/-- BIT-COST. A group must hear at least its total demand in bits
missed by an outsider. Only supports enter the privacy assumption. -/
theorem knowledge_bit_cut {I C : Type} [Finite C] {V : I → Set C} {w : I → ℕ}
    {H : Delivery.Input w → Set (C → Bool)} (h : Delivery.Exact V w H)
    {j : I} {T : Finset I} (hj : j ∉ T) :
    ∑ i ∈ T, w i ≤ Nat.card (Delivery.Cut V j T) :=
  Delivery.cut_bound h hj

/-- BIT-COST. A single order works simultaneously in the graphs of
pairs of outsiders who can both miss one of a reader's slots. -/
theorem knowledge_bit_order {I C : Type} [LinearOrder I] [Fintype I] [Finite C]
    {V : I → Set C} {w : I → ℕ} {H : Delivery.Input w → Set (C → Bool)}
    {s : I → Finset I} (h : Delivery.Exact V w H) (ord : Delivery.Ordered V s)
    (pos : ∀ i, (s i).Nonempty) :
    (∑ i, (s i).card * w i) ≤ Nat.card C ∧
    ∀ x, 2 ^ ∑ i, ((s i).card - 1) * w i ≤ Nat.card (H x) :=
  Delivery.ordered_bounds h ord pos

/-- BIT-COST. Equality forces every transmitted string to occur and
the number of strings to be the same over every input. -/
theorem knowledge_bit_equality {I C : Type} [Fintype I] [Finite C]
    {V : I → Set C} {w : I → ℕ} {H : Delivery.Input w → Set (C → Bool)}
    (h : Delivery.Exact V w H) {r : ℕ} (many : ∀ x, 2 ^ r ≤ Nat.card (H x))
    (tight : Nat.card C = (∑ i, w i) + r) :
    (∀ x, Nat.card (H x) = 2 ^ r) ∧ (∀ a, ∃! x, a ∈ H x) :=
  Delivery.saturated h many tight

/-- BIT-COST. The exact bit and history minima for a menu where every
audience skips at most one reader. Here d i is its smallest size at i.
Slots may repeat a site. The reader indices in Fin n start at zero. -/
theorem knowledge_bit_prices {n : ℕ} {C : Type} {V : Fin n → Set C}
    (w d : Fin n → ℕ) (hn : 2 ≤ n)
    (skip : ∀ c, ∀ i ∈ Delivery.audience V c, i.val ≤ (Delivery.audience V c).card)
    (sep : ∀ i j, i ≠ j → ∃ c ∈ V i, c ∉ V j)
    (each : ∀ i, ∃ c ∈ V i, (Delivery.audience V c).card = d i)
    (small : ∀ i c, c ∈ V i → d i ≤ (Delivery.audience V c).card) :
    Delivery.Prices V w (∑ i, d i * w i) (∑ i, (d i - 1) * w i) :=
  Delivery.skip_prices w d hn skip sep each small

open PhysicalMemory.Knowledge.LocalStates

/-- LOCAL-STATES. Orthogonal mixed states with arbitrary classical blocks
and equal reductions on the tested sets give a nonnegative array of total
mass the message count, with nonnegative Fourier and shadow transforms. -/
theorem knowledge_local_spectrum {I R M : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [Fintype M] [Nonempty M] (Q : Set I) (F : Set (Finset I))
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hc : ∀ x, ClassicalOn Q (v x))
    (hl : ∀ S ∈ F, ∀ x y, reduced (v x) S = reduced (v y) S) :
    ∃ A, Spectrum Q F A ∧ ∑ p, A p = Fintype.card M :=
  LocalStates.spectrum Q F v hn hd hc hl

/-- LOCAL-STATES. Retaining labels zero on S preserves all Fourier inequalities
and at least the uniform fraction of mass. -/
theorem knowledge_local_shorten {I : Type} [Fintype I] [DecidableEq I]
    {Q : Set I} {F : Set (Finset I)} {A : Label I → ℝ} (h : Spectrum Q F A) (S : Finset I) :
    Spectrum Q F (keep A S) ∧ fraction Q S * (∑ p, A p) ≤ ∑ p, keep A S p :=
  h.shorten S

/-- LOCAL-STATES. Weighted tests with possibly overlapping groups. -/
theorem knowledge_local_weighted {I R M J : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [Fintype M] [Nonempty M] [Fintype J] (Q : Set I) (F : Set (Finset I))
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hc : ∀ x, ClassicalOn Q (v x))
    (hl : ∀ S ∈ F, ∀ x y, reduced (v x) S = reduced (v y) S)
    (B : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (d : ℝ)
    (test : ∀ T, cost B w T < d → ∃ S ∈ F, T ⊆ S) :
    d * ((Fintype.card M : ℝ) - 1) ≤ Fintype.card M * ∑ j, w j * (1 - fraction Q (B j)) :=
  LocalStates.weighted_bound Q F v hn hd hc hl B w hw d test

/-- LOCAL-STATES. The finite bound with one bit or qubit at each lab. -/
theorem knowledge_local_bound {I R M : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [Fintype M] [Nonempty M] (Q : Set I) (t : ℕ)
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hc : ∀ x, ClassicalOn Q (v x))
    (hl : ∀ S : Finset I, S.card ≤ t → ∀ x y, reduced (v x) S = reduced (v y) S) :
    (t + 1 : ℝ) * ((Fintype.card M : ℝ) - 1) ≤ Fintype.card M * ∑ i, price Q i :=
  LocalStates.bound Q t v hn hd hc hl

/-- LOCAL-STATES. With an odd number of qubits the sign at full
weight forbids three messages with equal states on every proper subset. -/
theorem knowledge_local_odd {I R M : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [Fintype M] [Nonempty M] (ho : Odd (Fintype.card I))
    (v : M → Ensemble I R) (hn : ∀ x, Normalized (v x)) (hd : Distinct v)
    (hl : ∀ S : Finset I, S ≠ Finset.univ → ∀ x y, reduced (v x) S = reduced (v y) S) :
    Fintype.card M ≤ 2 :=
  LocalStates.odd_bound ho v hn hd hl

/-- LOCAL-STATES. A joint lower bound from nonnegative mixed moments,
with separate tolerances and exponents allowed at every coordinate. -/
theorem knowledge_joint_moments {I Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (X : I → Ω → ℝ) (S : Finset I) (m : I → ℕ) (η : I → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hb : ∀ i z, -1 ≤ X i z ∧ X i z ≤ 1)
    (mom : Moments.Positive w X) (hη : ∀ i, η i ≤ 1) :
    (1 - ∑ i ∈ S, (1 - η i) ^ m i) * (∑ z, w z) ≤
      (2 : ℝ) ^ (∑ i ∈ S, m i) * Moments.mass w X η S :=
  Moments.joint w X S m η hw hb mom hη

end Knowledge

end Notes
