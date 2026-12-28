module

public import PhysicalMemory.Geometry.Transport

/-!
# The metric on the overlap of two geodesic charts

Measure the speed of one curve in the two charts by taking the same
limit of squared distances. This gives the transformation rule at
every point of the overlap, including points off both centres.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.RayChart

open Filter Topology Metric Manifold
open scoped ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  [ChartedSpace E X] {p q x : X} (C : RayChart E q) (D : RayChart E p)

/-- Express a point of C in the coordinates of D. -/
noncomputable def toChart (_ : RayChart E q) (D : RayChart E p) (z : E) := D.coord ((extChartAt 𝓘(ℝ, E) q).symm z)

theorem toChart_coord (hx : x ∈ ball q C.r) : C.toChart D (C.coord x) = D.coord x := by
  rw [toChart, C.symm_coord hx]

/-- The inverse chart takes a neighbourhood in coordinates to a
neighbourhood of x. -/
theorem inverse_tendsto (hx : x ∈ ball q C.r) :
    Tendsto (extChartAt 𝓘(ℝ, E) q).symm (𝓝 (C.coord x)) (𝓝 x) := by
  have h := ((continuousOn_extChartAt_symm q).continuousAt
    ((isOpen_extChartAt_target q).mem_nhds (C.coord_target hx))).tendsto
  rwa [C.symm_coord hx] at h

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Three derivatives suffice to transform the curvature tensor. -/
theorem toChart_smooth (hx : x ∈ ball q C.r) (hy : x ∈ ball p D.r) :
    ContDiffAt ℝ 3 (C.toChart D) (C.coord x) := by
  have k : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) q).symm (C.coord x) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (C.coord_target hx))
  have l : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.coord ∘ (extChartAt 𝓘(ℝ, E) q).symm) (C.coord x) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) _ ?_ k
    rw [C.symm_coord hx]
    exact contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (D.near x hy).1)
  exact l.contDiffAt.of_le (by simp)

/-- Compute the squared speed of a line in C using the two metrics. -/
theorem toChart_sq (hx : x ∈ ball q C.r) (hy : x ∈ ball p D.r) (v : E) :
    C.g (C.coord x) v v =
      D.g (D.coord x) (fderiv ℝ (C.toChart D) (C.coord x) v) (fderiv ℝ (C.toChart D) (C.coord x) v) := by
  let c (s : ℝ) := C.coord x + s • v
  have hc : HasDerivAt c v 0 := by
    simpa only [c, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (C.coord x)
  have h0 : c 0 = C.coord x := by simp [c]
  have hf := (C.toChart_smooth D hx hy).differentiableAt (by norm_num)
  have ht : HasDerivAt (C.toChart D ∘ c) (fderiv ℝ (C.toChart D) (C.coord x) v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (f := c) (l := C.toChart D) (by rw [h0]; exact hf.hasFDerivAt) hc
  have h := D.tendsto_sq_dist hy (by rw [Function.comp_apply, h0, C.toChart_coord D hx]) ht
  refine tendsto_nhds_unique (C.tendsto_sq_dist hx h0 hc) (h.congr' ?_)
  have ht₀ := hc.continuousAt.tendsto
  rw [h0] at ht₀
  have hnear := (C.inverse_tendsto hx).comp ht₀
  filter_upwards [(hnear.eventually_mem (isOpen_ball.mem_nhds hy)).filter_mono
    nhdsWithin_le_nhds] with t ht'
  exact congrArg (fun y => dist x y ^ 2 / t ^ 2) (D.symm_coord ht')

/-- Polarizing the squared speed identity gives the metric transformation rule. -/
theorem toChart_pullback (hx : x ∈ ball q C.r) (hy : x ∈ ball p D.r) :
    ∀ᶠ y in 𝓝 (C.coord x), ∀ u v, C.g y u v =
      D.g (C.toChart D y) (fderiv ℝ (C.toChart D) y u) (fderiv ℝ (C.toChart D) y v) := by
  have h := C.inverse_tendsto hx
  filter_upwards [(isOpen_extChartAt_target q).mem_nhds (C.coord_target hx),
    h.eventually_mem (isOpen_ball.mem_nhds hx),
    h.eventually_mem (isOpen_ball.mem_nhds hy)] with y hyt h₁ h₂ u v
  set z := (extChartAt 𝓘(ℝ, E) q).symm y
  have he : C.coord z = y := (extChartAt 𝓘(ℝ, E) q).right_inv hyt
  rw [← he, C.toChart_coord D h₁]
  let A := fderiv ℝ (C.toChart D) (C.coord z)
  have hu := C.toChart_sq D h₁ h₂ u
  have hv := C.toChart_sq D h₁ h₂ v
  have huv := C.toChart_sq D h₁ h₂ (u + v)
  have hs := C.metric.symm (C.coord z) (C.near _ h₁).2 v u
  have hs' := D.metric.symm (D.coord z) (D.near _ h₂).2 (A v) (A u)
  simp only [map_add, add_apply] at huv
  unfold A at hs'
  rw [hs, hs'] at huv
  linarith

end PhysicalMemory.RayChart
