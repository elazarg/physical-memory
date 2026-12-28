module

public import PhysicalMemory.NormalDisk
public import PhysicalMemory.Geometry.Adapted

/-!
# Tangent planes in a geodesic chart

The endpoint map sends each unit direction through the centre to a
unit-speed geodesic on a common interval. Restricting to a pair of
orthonormal directions gives the local metric data of a normal disk.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory.RayChart

open Set Filter Topology Metric Manifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  [ChartedSpace E X] {q : X} (C : RayChart E q)

/-- Exponential map at q, with the endpoint expressed in chart coordinates. -/
noncomputable def expMap (w : E) : E := (C.e (C.coord q, w)).2

noncomputable def disk (u v : E) (x : PlaneCoord) : X :=
  (extChartAt 𝓘(ℝ, E) q).symm (C.expMap (x.1 • u + x.2 • v))

theorem expMap_zero : C.expMap 0 = C.coord q := congrArg Prod.snd C.segments.apply_rest

theorem disk_zero (u v : E) : C.disk u v 0 = q := by
  simp only [disk, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_add, expMap_zero]
  exact C.symm_coord C.center_mem

theorem contDiffAt_expMap : ContDiffAt ℝ 4 C.expMap 0 := by
  have h : ContDiffAt ℝ 4 C.e (C.coord q, 0) :=
    (C.segments_high.contDiffOn.contDiffAt
      (C.e.open_source.mem_nhds C.segments.mem_source)).of_le (by norm_num)
  exact contDiffAt_snd.comp _ (h.comp (f := fun w => (C.coord q, w)) 0 (by fun_prop))

theorem contDiffAt_excess (u v : E) : ContDiffAt ℝ 4 (excess (C.disk u v)) 0 := by
  let f : PlaneCoord → E := fun x => C.expMap (x.1 • u + x.2 • v)
  have h : ContDiffAt ℝ 4 f 0 := by
    refine ContDiffAt.comp (g := C.expMap) (f := fun x : PlaneCoord => x.1 • u + x.2 • v) 0 ?_ (by fun_prop)
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, zero_add]
    exact C.contDiffAt_expMap
  have H : ContDiffAt ℝ 4 C.sqDist (f 0, f 0) := by
    simp only [f, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_add, expMap_zero]
    exact C.contDiffAt_sqDist
  have k := ContDiffAt.comp (g := C.sqDist) (f := fun z : PlaneCoord × PlaneCoord => (f z.1, f z.2)) 0 H
    ((h.comp (f := Prod.fst) (0 : PlaneCoord × PlaneCoord) contDiffAt_fst).prodMk
      (h.comp (f := Prod.snd) (0 : PlaneCoord × PlaneCoord) contDiffAt_snd))
  exact k.sub (show ContDiffAt ℝ 4 (fun z : PlaneCoord × PlaneCoord => PlaneCoord.sq (z.1 - z.2)) 0 by
    unfold PlaneCoord.sq
    fun_prop)

variable [FiniteDimensional ℝ E]

theorem fderiv_expMap : fderiv ℝ C.expMap 0 = ContinuousLinearMap.id ℝ E := by
  have unit (w : E) (hw : C.g (C.coord q) w w = 1) : fderiv ℝ C.expMap 0 w = w := by
    have h := (C.contDiffAt_expMap.differentiableAt (by norm_num)).hasFDerivAt
    have hs : HasDerivAt (fun t : ℝ => t • w) w 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h₁ : HasDerivAt (C.axis (C.coord q, w)) (fderiv ℝ C.expMap 0 w) 0 := by
      have hc : HasFDerivAt C.expMap (fderiv ℝ C.expMap 0) ((0 : ℝ) • w) := by simpa using h
      exact hc.comp_hasDerivAt 0 hs
    have h₂ := C.hasDerivAt_axis (θ := (C.coord q, w)) (s := 0) C.rest_mem
    exact (h₁.unique h₂).trans (C.axis_start hw)
  refine ContinuousLinearMap.ext fun w => ?_
  change fderiv ℝ C.expMap 0 w = w
  by_cases hw : w = 0
  · simp [hw]
  have hp : 0 < C.g (C.coord q) w w := by
    have h := C.metric.lower _ C.center_mem_ball w
    have h1 : 0 < C.K := zero_lt_one.trans_le C.metric.one_le
    exact pos_of_mul_pos_right ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw)).trans_le h) h1.le
  let r := Real.sqrt (C.g (C.coord q) w w)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hw' : C.g (C.coord q) (r⁻¹ • w) (r⁻¹ • w) = 1 := by
    have hr' : r^2 = C.g (C.coord q) w w := Real.sq_sqrt hp.le
    simp only [map_smul, smul_apply, smul_eq_mul, ← hr']
    field_simp
  have h := unit _ hw'
  rw [map_smul] at h
  exact (smul_right_injective E (inv_ne_zero hr.ne')) h

private theorem direction_of_ne {x y : PlaneCoord} (hx : x ≠ 0) (h : x.det y = 0) :
    ∃ (w : PlaneCoord) (a b : ℝ), w.sq = 1 ∧ x = a • w ∧ y = b • w := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  change x₁*y₂ - x₂*y₁ = 0 at h
  have hp : 0 < x₁^2 + x₂^2 := by
    by_cases h₁ : x₁ = 0
    · have h₂ : x₂ ≠ 0 := fun e => hx (Prod.ext h₁ e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
  let r := Real.sqrt (x₁^2 + x₂^2)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hr' : r^2 = x₁^2 + x₂^2 := Real.sq_sqrt hp.le
  refine ⟨(x₁ / r, x₂ / r), r, (x₁*y₁+x₂*y₂)/r, ?_, ?_, ?_⟩
  · change (x₁ / r)^2 + (x₂ / r)^2 = 1
    rw [div_pow, div_pow, ← add_div, hr', div_self hp.ne']
  · ext <;> simp [mul_div_cancel₀ _ hr.ne']
  · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
    · rw [hr']
      linear_combination -x₂ * h
    · rw [hr']
      linear_combination x₁ * h

private theorem direction {x y : PlaneCoord} (h : x.det y = 0) :
    ∃ (w : PlaneCoord) (a b : ℝ), w.sq = 1 ∧ x = a • w ∧ y = b • w := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · exact ⟨(1,0), 0, 0, by simp [PlaneCoord.sq], by simp [hx], by simp [hy]⟩
    · obtain ⟨w,b,a,hw,hb,ha⟩ := direction_of_ne (y := x) hy (by simp [hx,PlaneCoord.det])
      exact ⟨w,a,b,hw,ha,hb⟩
  · exact direction_of_ne hx h

private theorem unit_sq {w : PlaneCoord} (hw : w.sq = 1) (a : ℝ) : (a • w).sq = a^2 := by
  simp only [PlaneCoord.sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add] at *
  rw [hw, mul_one]

theorem normalDisk (u v : E) (hu : C.g (C.coord q) u u = 1)
    (hv : C.g (C.coord q) v v = 1) (huv : C.g (C.coord q) u v = 0) : NormalDisk (C.disk u v) := by
  refine ⟨C.contDiffAt_excess u v, ?_⟩
  obtain ⟨r,hr,haxis⟩ := C.exists_axis
  have near : ∀ᶠ x : PlaneCoord in 𝓝 0, x.sq < r^2 :=
    (show Continuous PlaneCoord.sq by unfold PlaneCoord.sq; fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [PlaneCoord.sq] using sq_pos_of_pos hr))
  have bound {w : PlaneCoord} (hw : w.sq = 1) (a : ℝ) (ha : (a • w).sq < r^2) :
      a ∈ Ioo (-r) r := by
    rw [unit_sq hw] at ha
    exact abs_lt.mp ((sq_lt_sq.mp ha).trans_eq (abs_of_pos hr))
  filter_upwards [near.prod_nhds near] with ⟨x,y⟩ ⟨hx,hy⟩ h
  obtain ⟨w,a,b,hw,rfl,rfl⟩ := direction (x := x) (y := y) h
  let z := w.1 • u + w.2 • v
  have hvu : C.g (C.coord q) v u = 0 := (C.metric.symm _ C.center_mem_ball v u).trans huv
  have hz : C.g (C.coord q) z z = 1 := by
    unfold z
    simp only [map_add, map_smul, add_apply, smul_apply, hu, hv, huv, hvu, smul_eq_mul]
    simpa [PlaneCoord.sq, sq] using hw
  have he := ((haxis q (mem_ball_self hr) z hz).2 a (bound hw a hx) b (bound hw b hy)).1
  have same (t : ℝ) : C.disk u v (t • w) =
      (extChartAt 𝓘(ℝ, E) q).symm (C.axis (C.coord q,z) t) := by
    simp only [disk, expMap, axis, z, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add,
      smul_smul]
  change dist (C.disk u v (a • w)) (C.disk u v (b • w)) ^ 2 - (a • w - b • w).sq = 0
  rw [same, same, ← sub_smul, unit_sq hw, sub_eq_zero]
  exact he

end PhysicalMemory.RayChart
