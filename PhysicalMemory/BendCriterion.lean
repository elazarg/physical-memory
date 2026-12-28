module

public import PhysicalMemory.ComparisonTests
public import PhysicalMemory.HingeComparison
public import PhysicalMemory.Toponogov

/-!
# Negative sectional curvature in 55 operations

For complete manifolds the one fixed weighted inequality already
characterizes nonnegative sectional curvature. A negative section
supplies a successful execution in every ball around its base point.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Manifold Bundle

variable {X : Type} [MetricSpace X] [Nonempty X] {d : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem Bend.weighted_iff (hX : IsCompleteRiemannian d X) :
    Weighted X ↔ ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K :=
  ⟨fun hw _ _ => nonnegative hX (not_possible hw),
    fun hk => weighted_of_cbb hX (toponogov_zero hX hk)⟩

theorem cbbZeroComparison_iff (hX : IsCompleteRiemannian d X) :
    CBBZeroComparison X ↔ ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K :=
  ⟨fun hc => (Bend.weighted_iff hX).mp (Bend.weighted_of_cbb hX hc), toponogov_zero hX⟩

theorem Bend.impossible_iff (hX : IsCompleteRiemannian d X) :
    ¬ Possible (World.rest X) program values ↔
      ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K :=
  ⟨fun hn _ _ => nonnegative hX hn, fun hk => not_possible ((weighted_iff hX).mpr hk)⟩

theorem Bend.possible_iff_negative (hX : IsCompleteRiemannian d X) :
    Possible (World.rest X) program values ↔ ∃ p : X, ∃ K, SectionalCurvature d p K ∧ K < 0 := by
  rw [← not_iff_not, impossible_iff hX]
  simp

theorem TwentyNine.impossible_of_nonnegative (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K) :
    ¬ Possible (World.rest X) program values :=
  impossible_of_cbb hX (toponogov_zero hX hk)

theorem both_impossible_iff_flat (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X) :
    ((¬ Possible (World.rest X) Seventeen.program Seventeen.values) ∧
      ¬ Possible (World.rest X) Bend.program Bend.values) ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K = 0 := by
  rw [Seventeen.impossible_iff hd hX, Bend.impossible_iff hX]
  exact ⟨fun ⟨⟨h, hu⟩, hl⟩ => ⟨h, fun p k hk => le_antisymm (hu p k hk) (hl p k hk)⟩,
    fun ⟨h, he⟩ => ⟨⟨h, fun p k hk => (he p k hk).le⟩, fun p k hk => (he p k hk).ge⟩⟩

end PhysicalMemory
