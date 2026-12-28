module

public import PhysicalMemory.Geometry.Through

/-!
# An isometric embedding into Euclidean space of the same dimension is onto

Invariance of domain in each chart gives an open image. Completeness
gives a closed image. Euclidean space is connected.
-/

namespace PhysicalMemory

open Set Filter Topology

/-- A complete nonempty manifold isometric to a subset of Euclidean
space of the same dimension fills that space. -/
public theorem surjective_of_isometry_euclidean {d : ℕ} {X : Type} [MetricSpace X]
    [Nonempty X] [CompleteSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    {f : X → EuclideanSpace ℝ (Fin d)} (h : Isometry f) : Function.Surjective f := by
  have ho : IsOpen (range f) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, rfl⟩
    let e := chartAt (EuclideanSpace ℝ (Fin d)) x
    have hx : x ∈ e.source := mem_chart_source _ _
    have hm := image_mem_nhds_of_injOn (f := f ∘ e.symm) rfl
      (e.open_target.mem_nhds (e.map_source hx))
      (h.continuous.comp_continuousOn e.continuousOn_symm)
      (fun _ ha _ hb he => e.symm.injOn ha hb (h.injective he))
    rw [Function.comp_apply, e.left_inv hx] at hm
    exact mem_of_superset hm (by rintro _ ⟨y, _, rfl⟩; exact ⟨e.symm y, rfl⟩)
  have hc : IsClopen (range f) := ⟨h.isClosedEmbedding.isClosed_range, ho⟩
  exact range_eq_univ.mp (hc.eq_univ (range_nonempty f))

end PhysicalMemory
