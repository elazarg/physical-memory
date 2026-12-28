module

public import PhysicalMemory.RingCurved
public import PhysicalMemory.TreeShape
public import PhysicalMemory.TwentyNine
public import PhysicalMemory.NineteenSphere
public import PhysicalMemory.HingeSphere
public import PhysicalMemory.HingeQuotient
public import PhysicalMemory.HyperbolicComparison

/-!
# Three read outcomes on six kinds of space

Each bit is a separate existence question. Placements and issue times
can change between programs. Every negative answer quantifies over
all placements of the threads and registers at rest.
-/

@[expose] public section

namespace PhysicalMemory

/-- The bits are in the order 12, 19, 29 operations of `notes/SPACES.md`. -/
def ShapeAnswers (X : Type) [MetricSpace X] [Nonempty X] (r l b : Bool) : Prop :=
  (Possible (World.rest X) Ring.program Ring.values ↔ r = true) ∧
  (Possible (World.rest X) Nineteen.program Nineteen.values ↔ l = true) ∧
  (Possible (World.rest X) TwentyNine.program TwentyNine.values ↔ b = true)

namespace ShapeAnswers

theorem line : ShapeAnswers ℝ false false false := by
  have h : ¬ Possible (World.rest ℝ) Ring.program Ring.values :=
    fun e => NineWrites.line (NineWrites.possible_iff.mpr (Ring.four_point e))
  simp [ShapeAnswers, h, Nineteen.impossible_inner ℝ, TwentyNine.impossible ℝ]

theorem tree {X : Type} [MetricSpace X] [Nonempty X] (paths : ShortestPaths X)
    (hg : ¬ FourPointGap X 0) {p a b c : X} (ha : p ≠ a) (hb : p ≠ b) (hc : p ≠ c)
    (hab : dist a b = dist p a + dist p b) (hbc : dist b c = dist p b + dist p c)
    (hca : dist c a = dist p c + dist p a) : ShapeAnswers X false false true := by
  have h : ¬ Possible (World.rest X) Ring.program Ring.values := fun e => hg (Ring.four_point e)
  simp [ShapeAnswers, h, Nineteen.impossible_tree hg, TwentyNine.tripod paths ha hb hc hab hbc hca]

theorem circle (L : ℝ) [Fact (0 < L)] : ShapeAnswers (AddCircle L) false true false := by
  have h : ¬ Possible (World.rest (AddCircle L)) TwentyNine.program TwentyNine.values :=
    TwentyNine.impossible_of_comparison (V := ℝ) (Bend.quotient_hinges (AddSubgroup.zmultiples L))
  simp [ShapeAnswers, Ring.circle L, Nineteen.circle L, h]

theorem euclidean {d : ℕ} (hd : 2 ≤ d) : ShapeAnswers (EuclideanSpace ℝ (Fin d)) true false false := by
  let f := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hd)
  have h : Possible (World.rest (EuclideanSpace ℝ (Fin d))) Ring.program Ring.values := by
    obtain ⟨A,B,C,y,z,h⟩ := Ring.possible_iff.mp Ring.plane
    refine Ring.possible_iff.mpr ⟨f A, f B, f C, f y, f z, ?_⟩
    simpa only [f.isometry.dist_eq] using h
  simp [ShapeAnswers, h, Nineteen.impossible_inner, TwentyNine.impossible]

theorem sphere (R : Set.Ioi (0:ℝ)) : ShapeAnswers (RoundSphere R) true true false := by
  have h : ¬ Possible (World.rest (RoundSphere R)) TwentyNine.program TwentyNine.values := by
    apply TwentyNine.impossible_of_comparison (V := EuclideanSpace ℝ (Fin 3))
    intro A B C o
    obtain ⟨f, -, hn, hd⟩ := Bend.sphere_hinges o
    exact ⟨f A, f B, f C, hn A, hn B, hn C, hd A B, hd B C, (dist_comm C A).trans_le (hd A C)⟩
  simp [ShapeAnswers, Ring.possible_sphere R, Nineteen.possible_sphere R, h]

theorem hyperbolic : ShapeAnswers UpperHalfPlane true false true := by
  simp [ShapeAnswers, Ring.possible_hyperbolic, Nineteen.impossible hyperbolic_quadrilateral,
    TwentyNine.hyperbolic]

end ShapeAnswers

end PhysicalMemory
