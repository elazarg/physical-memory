module

public import PhysicalMemory.Geometry.Riemannian

/-!
# Complete Riemannian manifolds for the seventeen-operation test

These are the smoothness and distance assumptions of `IsClosedRiemannian`,
together with metric completeness. Compactness is unnecessary when a
pair of endpoints with two shortest paths is given.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Manifold Bundle
open scoped ContDiff

/-- A smooth finite-dimensional Riemannian manifold without boundary,
complete for its Riemannian distance. -/
structure IsCompleteRiemannian (d : ℕ) (X : Type) [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] : Prop where
  manifold : IsManifold (𝓡 d) ∞ X
  smooth : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)
  distance : IsRiemannianManifold (𝓡 d) X
  complete : CompleteSpace X

namespace IsCompleteRiemannian

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (hX : IsCompleteRiemannian d X)

include hX

theorem proper : ProperSpace X :=
  have := hX.distance
  have := hX.complete
  properSpace_of_complete (EuclideanSpace ℝ (Fin d))

theorem shortestPaths : ShortestPaths X :=
  have := hX.distance
  have := hX.complete
  shortestPaths_of_complete (EuclideanSpace ℝ (Fin d))

theorem locallyNonBranching : LocallyNonBranching X :=
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  locallyNonBranching_of_riemannian (EuclideanSpace ℝ (Fin d)) hX.shortestPaths

theorem locallyUniquePaths : LocallyUniquePaths X :=
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  locallyUniquePaths_of_riemannian (EuclideanSpace ℝ (Fin d)) hX.shortestPaths

end IsCompleteRiemannian

theorem IsClosedRiemannian.toComplete {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    (hX : IsClosedRiemannian d X) : IsCompleteRiemannian d X :=
  have := hX.compact
  ⟨hX.manifold,hX.smooth,hX.distance,inferInstance⟩

end PhysicalMemory
