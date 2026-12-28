module

public import PhysicalMemory.Crown
public import PhysicalMemory.Geometry.ThickMetric

/-!
# Outcomes over the round sphere

The remark after Corollary 7.5 of the memory paper: some other metric on the sphere allows all outcomes that are
possible over the round sphere, and more.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle Metric
open scoped ContDiff

theorem exists_more_outcomes {d : ℕ} :
    ∃ g : SmoothMetric (d + 2) (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1),
      haveI := connectedSpace_sphere (d := d + 2) (by omega)
      letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) := metricSpaceOf g
      (∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving (UnitSphere (EuclideanSpace ℝ (Fin (d + 3))))) P v →
        Possible (World.moving (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)) P v) ∧
      ∃ (P : Program) (v : P.Op → ℕ), Possible (World.moving (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)) P v ∧
        ¬ Possible (World.moving (UnitSphere (EuclideanSpace ℝ (Fin (d + 3))))) P v := by
  obtain ⟨f, -, -, h⟩ := exists_analytic_ordersSubset (d := d)
  obtain ⟨g, -, -, h1, h2⟩ := h 1 one_pos
  have := connectedSpace_sphere (d := d + 2) (by omega)
  refine ⟨smoothOfAnalytic g, ?_⟩
  let : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x) :=
    ⟨(smoothOfAnalytic g).toRiemannianMetric⟩
  let : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) := metricSpaceOf (smoothOfAnalytic g)
  have hX : ShortestPaths (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) :=
    (isClosedRiemannian_of_metric (smoothOfAnalytic g)).shortestPaths
  have hS : ShortestPaths (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) :=
    UnitSphere.shortestPaths fun v => UnitSphere.exists_orthogonal (by rw [finrank_euclideanSpace_fin]; omega) v
  refine ⟨(possible_imp_iff_ordersSubset hS hX).2 h1, ?_⟩
  by_contra hn
  push Not at hn
  exact h2 ((possible_imp_iff_ordersSubset hX hS).1 hn)

end PhysicalMemory
