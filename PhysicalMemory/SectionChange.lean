module

public import PhysicalMemory.SectionChangeMetric
public import PhysicalMemory.SectionSign
public import PhysicalMemory.Geometry.CurvatureTransport

/-!
# Sectional curvature away from a chart centre

Transport the curvature tensor between two geodesic charts. Taking
the second chart centred at the point in question gives the curvature
sign throughout the first chart's neighbourhood.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Filter Topology Metric Manifold Bundle
open scoped ContDiff

namespace RayChart

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  {p q x : X} (C : RayChart E q) (D : RayChart E p)

/-- The derivative of the transition map intertwines the curvature tensors. -/
theorem toChart_curv (hg : IsForm q C.g) (hG : IsForm p D.g)
    (hx : x ∈ ball q C.r) (hy : x ∈ ball p D.r) (u v w : E) :
    fderiv ℝ (C.toChart D) (C.coord x) (curv (christoffel C.g) (C.coord x) u v w) =
      curv (christoffel D.g) (D.coord x) (fderiv ℝ (C.toChart D) (C.coord x) u)
        (fderiv ℝ (C.toChart D) (C.coord x) v) (fderiv ℝ (C.toChart D) (C.coord x) w) := by
  have hv : C.toChart D (C.coord x) ∈ ball (D.coord p) D.R := by
    rw [C.toChart_coord D hx]
    exact (D.near x hy).2
  have t := curv_transport (F := C.toChart D) (x := C.coord x)
    (isOpen_ball.mem_nhds (C.near x hx).2) (isOpen_ball.mem_nhds hv)
    (C.leviCivita hg) (D.leviCivita hG)
    (C.differentiableAt_christoffel hg (C.near x hx).2)
    (D.differentiableAt_christoffel hG hv)
    (C.toChart_smooth D hx hy) (C.toChart_pullback D hx hy) u v w
  rwa [C.toChart_coord D hx] at t

end RayChart

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- The sign in any chart at every point of its metric ball. -/
theorem SectionalCurvature.nonpositive_at (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) {q p : X}
    (C : RayChart (EuclideanSpace ℝ (Fin d)) q) (hg : IsForm q C.g)
    (hp : p ∈ ball q C.r) (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ C.g (C.coord p) (curv (christoffel C.g) (C.coord p) u v u) v := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  obtain ⟨D, hD⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  rw [(C.toChart_pullback D hp D.center_mem).self_of_nhds,
    C.toChart_curv D hg hD hp D.center_mem, C.toChart_coord D hp]
  exact nonpositive_center hX hk D hD _ _

/-- The curvature sign holds on an open neighbourhood in coordinates. -/
theorem SectionalCurvature.nonpositive_chart (hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) {q : X}
    (C : RayChart (EuclideanSpace ℝ (Fin d)) q) (hg : IsForm q C.g) :
    ∀ᶠ x in 𝓝 (C.coord q), ∀ u v, C.g x (curv (christoffel C.g) x u v u) v ≥ 0 := by
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds (C.coord_target C.center_mem),
    (C.inverse_tendsto C.center_mem).eventually_mem (isOpen_ball.mem_nhds C.center_mem)] with x hxt hx u v
  have he : C.coord ((extChartAt (𝓡 d) q).symm x) = x := (extChartAt (𝓡 d) q).right_inv hxt
  rw [← he]
  exact nonpositive_at hX hk C hg hx u v

end PhysicalMemory
