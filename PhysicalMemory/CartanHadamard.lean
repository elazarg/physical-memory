module

public import PhysicalMemory.CATGlobal
public import PhysicalMemory.CATUnique
public import PhysicalMemory.Geometry.LocalHessian
public import PhysicalMemory.SectionChange

/-!
# Cartan–Hadamard comparison

First globalize local comparison in a proper simply connected geodesic
space. In the Riemannian application the sectional curvature bound gives
the local comparison in each chart, and completeness supplies properness
and shortest paths.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Manifold Bundle

variable {X : Type} [MetricSpace X]

theorem LocalCATZero.global [ProperSpace X] [SimplyConnectedSpace X]
    (h : LocalCATZero X) (hs : ShortestPaths X) : CATZeroComparison X :=
  h.global_of_unique hs (h.unique hs)

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem IsCompleteRiemannian.localCATZero (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) : LocalCATZero X := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  intro p
  obtain ⟨C, hg⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  exact C.exists_catOn hg hX.shortestPaths (SectionalCurvature.nonpositive_chart hX hk C hg)

theorem cartan_hadamard (hX : IsCompleteRiemannian d X) (ht : SimplyConnectedSpace X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) : CATZeroComparison X :=
  have := hX.proper
  (hX.localCATZero hk).global hX.shortestPaths

end PhysicalMemory
