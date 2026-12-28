module

public import PhysicalMemory.CartanHadamard
public import PhysicalMemory.Nineteen
public import PhysicalMemory.ShortLoop
public import PhysicalMemory.WaitCurvature

/-!
# Read values and the Euclidean wait bound on complete manifolds

The wait test detects exactly the Cartan–Hadamard hypotheses. In
dimension at least two the seventeen operations do the same without
a clock. With nonpositive curvature already known, the nineteen
operations test simple connectivity in any dimension.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Real Manifold Bundle

variable {X : Type} [MetricSpace X] [Nonempty X]

theorem Quadrilateral.flat_cutoff (h : Quadrilateral X) (D : ℝ) (hD : 0 < D) :
    ¬ FourPoint.Bounded X D ((2-√2)*D) := by
  have hpos : 0 ≤ 2 - √2 := sub_nonneg.mpr ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  exact fun he => (FourPoint.bounded_lt_of_quadrilateral h (mul_nonneg hpos hD.le) he).false

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem FourPoint.flat_cutoff_iff (hX : IsCompleteRiemannian d X) :
    (∀ D : ℝ, 0 < D → ¬ Bounded X D ((2-√2)*D)) ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 :=
  ⟨flat_cutoff hX, fun h => (cartan_hadamard hX h.1 h.2).quadrilateral.flat_cutoff⟩

theorem catZeroComparison_iff (hX : IsCompleteRiemannian d X) :
    CATZeroComparison X ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 :=
  ⟨fun h => FourPoint.flat_cutoff hX h.quadrilateral.flat_cutoff,
   fun h => cartan_hadamard hX h.1 h.2⟩

theorem Seventeen.impossible_iff (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) :
    ¬ Possible (World.rest X) program values ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 := by
  constructor
  · intro hn
    have := contractible_of_impossible hd hX hn
    exact ⟨inferInstance, fun _ _ => nonpositive hX hn⟩
  · rintro ⟨ht,hk⟩
    exact impossible (cartan_hadamard hX ht hk).quadrilateral

theorem Seventeen.iff_wait (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) :
    Possible (World.rest X) program values ↔
      ∃ D : ℝ, 0 < D ∧ FourPoint.Bounded X D ((2-√2)*D) := by
  rw [← not_iff_not, impossible_iff hd hX, ← FourPoint.flat_cutoff_iff hX]
  simp

theorem Nineteen.impossible_iff_of_nonpositive (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) :
    ¬ Possible (World.rest X) program values ↔ SimplyConnectedSpace X := by
  have := hX.complete
  have := hX.distance
  exact ⟨fun hn => Classical.byContradiction fun ht =>
    hn (of_complete_riemannian (EuclideanSpace ℝ (Fin d)) ht),
    fun ht => impossible (cartan_hadamard hX ht hk).quadrilateral⟩

end PhysicalMemory
