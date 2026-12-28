module

public import PhysicalMemory.Loop
public import PhysicalMemory.Ring
public import PhysicalMemory.RotatingSquare
public import PhysicalMemory.Steady

/-!
# Audited statements from the research notes and slides

The program definitions in the named namespaces specify every operation.
The vector `values` is consulted only at reads. `Final` asks for a register's
value after every write has landed. All signals arrive in these worlds.
The operation counts are upper bounds. None of these statements asserts minimality.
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

end Notes
