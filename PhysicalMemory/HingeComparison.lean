module

public import PhysicalMemory.BendWeighted
public import PhysicalMemory.TangentModel
public import PhysicalMemory.TwentyNine

/-!
# Nonnegative comparison and the two program obstructions

The same three tangent vectors preserve the radii and dominate all
three sides. This rules out the 29 operations directly and gives the
weighted inequality for the 55.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Bundle Manifold

variable {X : Type} [MetricSpace X] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem CBBZeroComparison.hinges (hc : CBBZeroComparison X) (hX : IsCompleteRiemannian d X)
    (A B C o : X) : ∃ a b c : EuclideanSpace ℝ (Fin d),
    ‖a‖ = dist A o ∧ ‖b‖ = dist B o ∧ ‖c‖ = dist C o ∧
    dist A B ≤ ‖a-b‖ ∧ dist B C ≤ ‖b-c‖ ∧ dist C A ≤ ‖a-c‖ := by
  obtain ⟨f, hf, h, -⟩ := hX.tangent_model o
  refine ⟨f A, f B, f C, hf A, hf B, hf C, ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm C A]
  exact ⟨h hc A B, h hc B C, h hc A C⟩

theorem Bend.weighted_of_cbb (hX : IsCompleteRiemannian d X) (hc : CBBZeroComparison X) :
    Weighted X :=
  weighted_of_hinges (hc.hinges hX)

theorem TwentyNine.impossible_of_cbb [Nonempty X]
    (hX : IsCompleteRiemannian d X) (hc : CBBZeroComparison X) :
    ¬ Possible (World.rest X) program values :=
  impossible_of_comparison (hc.hinges hX)

end PhysicalMemory
