module

public import PhysicalMemory.TangentModel
public import PhysicalMemory.FlatOnto
public import PhysicalMemory.CartanHadamard
public import PhysicalMemory.Toponogov

/-!
# When both triangle comparisons hold

Equality in radial comparison scales every pair of distances by the
same factor. Taking the limit in a single chart gives an isometric
embedding into Euclidean space. Completeness and invariance of domain
make that embedding surjective.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle

variable {X : Type} [MetricSpace X]

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem IsCompleteRiemannian.euclidean_of_comparisons [Nonempty X] (hX : IsCompleteRiemannian d X)
    (hu : CATZeroComparison X) (hl : CBBZeroComparison X) :
    Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin d)) := by
  have := hX.complete
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨f, _, lower, upper⟩ := hX.tangent_model p
  have hf : Isometry f := isometry_iff_dist_eq.mpr fun a b =>
    le_antisymm (upper hu a b) (lower hl a b)
  exact ⟨IsometryEquiv.mk (Equiv.ofBijective f
    ⟨hf.injective, surjective_of_isometry_euclidean hf⟩) hf⟩

theorem IsCompleteRiemannian.euclidean_of_flat (hX : IsCompleteRiemannian d X)
    (ht : SimplyConnectedSpace X) (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K = 0) :
    Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin d)) :=
  hX.euclidean_of_comparisons (cartan_hadamard hX ht (fun p k h => (hk p k h).le))
    (toponogov_zero hX (fun p k h => (hk p k h).ge))

end PhysicalMemory
