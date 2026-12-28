module

public import PhysicalMemory.NormalChart
public import PhysicalMemory.NormalExpansion
import PhysicalMemory.Geometry.Transport

/-!
# Transverse metric in normal coordinates

Move out a distance r in the first direction and vary the second
coordinate by s. The coefficient of s² in squared distance is the
squared speed in the pulled-back metric. Dividing the excess by r²s²
identifies the second-order change in that metric with curvature.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]

/-- The two-variable limit controls the iterated limit. For a fixed small
nonzero r we can first let s tend to zero in any closed error bound. -/
private theorem transverse_limit {F : PlaneCoord → X} {g : ℝ → ℝ}
    {c : (ℝ × ℝ) × ℝ × ℝ → ℝ} (hc : ContinuousAt c 0)
    (he : ∀ᶠ z in 𝓝 0, excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) =
      z.2.1^2*z.2.2^2*c z)
    (hg : ∀ᶠ r : ℝ in 𝓝 0, Tendsto (fun s : ℝ => dist (F (r,0)) (F (r,s)) ^ 2 / s ^ 2)
      (𝓝[≠] 0) (𝓝 (g r))) :
    Tendsto (fun r => (g r - 1) / r^2) (𝓝[≠] 0) (𝓝 (c 0)) := by
  let L := 𝓝[≠] (0 : ℝ)
  have hr : Tendsto Prod.fst (L ×ˢ L) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hs : Tendsto Prod.snd (L ×ˢ L) (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hw : Tendsto (fun z : ℝ × ℝ => (((0 : ℝ), z.1), z.1, z.2)) (L ×ˢ L) (𝓝 0) :=
    (tendsto_const_nhds.prodMk_nhds hr).prodMk_nhds (hr.prodMk_nhds hs)
  have hq : Tendsto (fun z : ℝ × ℝ =>
      (dist (F (z.1,0)) (F (z.1,z.2)) ^ 2 / z.2 ^ 2 - 1) / z.1 ^ 2) (L ×ˢ L) (𝓝 (c 0)) := by
    refine (hc.tendsto.comp hw).congr' ?_
    have hn : ∀ᶠ s in L, s ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hw.eventually he, hn.prod_mk hn] with ⟨r,s⟩ h ⟨hr,hs⟩
    simp [excess, PlaneCoord.sq] at h
    change c ((0,r),r,s) = (dist (F (r,0)) (F (r,s)) ^ 2 / s ^ 2 - 1) / r ^ 2
    field_simp
    linarith
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hnear := (Metric.tendsto_nhds.mp hq (ε / 2) (half_pos hε)).curry
  filter_upwards [hg.filter_mono nhdsWithin_le_nhds, hnear] with r hlim hbound
  have ht := ((hlim.sub_const 1).div_const (r ^ 2)).dist (tendsto_const_nhds (x := c 0))
  exact lt_of_le_of_lt (le_of_tendsto ht (hbound.mono fun _ h => h.le)) (half_lt_self hε)

namespace RayChart

variable [ChartedSpace E X] {q : X} (C : RayChart E q)

/-- At each sufficiently small radius, varying the second normal coordinate
recovers the tangent metric by taking the limit of squared chord speeds. -/
theorem tendsto_transverse (u v : E) :
    ∀ᶠ r : ℝ in 𝓝 0, Tendsto
      (fun s : ℝ => dist (C.disk u v (r,0)) (C.disk u v (r,s)) ^ 2 / s ^ 2)
      (𝓝[≠] 0) (𝓝 (C.g (C.expMap (r • u))
        (fderiv ℝ C.expMap (r • u) v) (fderiv ℝ C.expMap (r • u) v))) := by
  have hu : Tendsto (fun r : ℝ => r • u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).smul_const u
  have he : Tendsto (fun r : ℝ => C.expMap (r • u)) (𝓝 0) (𝓝 (C.coord q)) := by
    rw [← C.expMap_zero]
    exact C.contDiffAt_expMap.continuousAt.tendsto.comp hu
  have hd : Tendsto (fun r : ℝ => C.disk u v (r,0)) (𝓝 0) (𝓝 q) := by
    have h := ((continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) q).tendsto.comp he)
    have hq : (extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q q) = q :=
      C.symm_coord C.center_mem
    simpa only [disk, Function.comp_def, zero_smul, add_zero, hq] using h
  filter_upwards [hu.eventually (C.contDiffAt_expMap.eventually (by simp)),
    he.eventually (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) q),
    hd.eventually (ball_mem_nhds q C.r_pos)] with r hr ht hx
  have h0 : C.coord (C.disk u v (r,0)) = C.expMap (r • u) := by
    simp only [coord, disk, zero_smul, add_zero]
    exact (extChartAt 𝓘(ℝ, E) q).right_inv ht
  let c (s : ℝ) := C.expMap (r • u + s • v)
  have hc : HasDerivAt c (fderiv ℝ C.expMap (r • u) v) 0 := by
    have ha : HasDerivAt (fun s : ℝ => r • u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (r • u)
    have hb : HasFDerivAt C.expMap (fderiv ℝ C.expMap (r • u)) (r • u + (0 : ℝ) • v) := by
      simpa using (hr.differentiableAt (by norm_num)).hasFDerivAt
    exact hb.comp_hasDerivAt 0 ha
  have hv := C.tendsto_sq_dist hx (by simp [c, h0]) hc
  rw [h0] at hv
  exact hv

/-- The transverse metric coefficient in geodesic normal coordinates.
The two directions are orthonormal in the metric at the centre. -/
theorem tendsto_normal_metric [FiniteDimensional ℝ E] (u v : E)
    (hu : C.g (C.coord q) u u = 1) (hv : C.g (C.coord q) v v = 1)
    (huv : C.g (C.coord q) u v = 0) {K : ℝ} (hK : Section (C.disk u v) K) :
    Tendsto (fun r : ℝ => (C.g (C.expMap (r • u))
      (fderiv ℝ C.expMap (r • u) v) (fderiv ℝ C.expMap (r • u) v) - 1) / r^2)
      (𝓝[>] 0) (𝓝 (-K/3)) := by
  obtain ⟨c, hc, h0, he⟩ := (C.normalDisk u v hu hv huv).expand hK
  rw [← h0]
  exact (transverse_limit hc he (C.tendsto_transverse u v)).mono_left (nhdsGT_le_nhdsNE _)

end RayChart

end PhysicalMemory
