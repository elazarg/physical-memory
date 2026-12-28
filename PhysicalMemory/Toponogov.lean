module

public import PhysicalMemory.CBBGlobal
public import PhysicalMemory.Geometry.LocalHessian
public import PhysicalMemory.SectionChange

/-!
# Toponogov comparison at curvature zero

In a chart the sign of sectional curvature bounds the Hessian of half
the squared distance. Completeness supplies shortest paths and compact
closed balls for the metric globalization argument.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Manifold Bundle

variable {X : Type} [MetricSpace X]

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem IsCompleteRiemannian.localCBBZero (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K) : LocalCBBZero X := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  intro p
  obtain ⟨C, hg⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  exact C.exists_cbbOn hg hX.shortestPaths (SectionalCurvature.nonnegative_chart hX hk C hg)

theorem toponogov_zero (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K) : CBBZeroComparison X :=
  have := hX.proper
  (hX.localCBBZero hk).global hX.shortestPaths

end PhysicalMemory
