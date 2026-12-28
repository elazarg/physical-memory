module

public import PhysicalMemory.CartanHadamard
public import PhysicalMemory.CoshGlobal
public import PhysicalMemory.CoshTangent
public import PhysicalMemory.Geometry.LocalCosh

/-!
# Cartan–Hadamard comparison for a negative upper bound

Use the curvature bound twice. Nonpositive curvature gives unique
shortest paths and Euclidean comparison. Keeping the specified bound
in the local Hessian calculation gives the stronger comparison on
small balls. The tangent vectors let us join triangles in those balls.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {R : ℝ}

theorem IsCompleteRiemannian.localCosh (hX : IsCompleteRiemannian d X) (hR : 0 < R)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2)) :
    LocalCosh R X := by
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  intro p
  obtain ⟨C, hg⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  exact C.exists_coshOn hR hg hX.shortestPaths (SectionalCurvature.le_chart hX hk C hg)

theorem cartan_hyperbolic (hX : IsCompleteRiemannian d X) (ht : SimplyConnectedSpace X)
    (hR : 0 < R) (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2)) :
    CATZeroComparison X ∧ CoshOn R (univ : Set X) := by
  have := hX.proper
  have hcat := cartan_hadamard hX ht fun p K h => (hk p K h).trans (neg_nonpos.mpr (by positivity))
  obtain ⟨F, hF⟩ := hX.cosh_model hR hcat
  exact ⟨hcat, F.global hX.shortestPaths hcat (hX.localCosh hR hk) hF⟩

end PhysicalMemory
