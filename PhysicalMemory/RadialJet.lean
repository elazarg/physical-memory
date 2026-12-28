module

public import PhysicalMemory.NormalChart
public import PhysicalMemory.Geometry.Cosines

/-!
# The second and third derivatives of the exponential map on a radius

Restrict the chart exponential to a line through zero. For a unit
direction this is a unit-speed geodesic near zero. Its equation gives
the second derivative, and differentiating that equation once gives
the third. Homogeneity then removes the normalization.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.RayChart

open Set Filter Topology Metric Manifold Bundle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q)

omit [FiniteDimensional ℝ E] in
private theorem along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {v : E} {t : ℝ} (hf : DifferentiableAt ℝ f (t • v)) :
    HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f (t • v) v) t := by
  have hs : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  exact hf.hasFDerivAt.comp_hasDerivAt t hs

omit [FiniteDimensional ℝ E] in
private theorem along_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → E →L[ℝ] F} {v : E} {t : ℝ} (hf : DifferentiableAt ℝ f (t • v)) :
    HasDerivAt (fun s : ℝ => f (s • v) v) (fderiv ℝ f (t • v) v v) t := by
  simpa using (along hf).clm_apply (hasDerivAt_const t v)

/-- The equation of geodesics with the acceleration written as a derivative
of the chart exponential. -/
private theorem expMap_accel {v : E} (hv : C.g (C.coord q) v v = 1) :
    ∀ᶠ t : ℝ in 𝓝 0, fderiv ℝ (fderiv ℝ C.expMap) (t • v) v v =
      -christoffel C.g (C.expMap (t • v)) (fderiv ℝ C.expMap (t • v) v)
        (fderiv ℝ C.expMap (t • v) v) := by
  obtain ⟨r, hr, h⟩ := C.exists_ray
  obtain ⟨hσ, hm, hx, hw, -⟩ := h r hr le_rfl v hv
  let σ := C.ray r v
  have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
  have hmem : (C.coord (σ 0), (0 : E)) ∈ C.e.source := by
    rw [show σ 0 = q from hx]
    exact C.segments.mem_source
  have heq : (fun t : ℝ => C.expMap (t • v)) =ᶠ[𝓝 0] fun t => C.coord (σ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    have h' := C.coord_eq_axis hσ hm hmem ht
    rw [hx, hw] at h'
    exact h'.symm
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 4 C.expMap (t • v) := by
    have hlim : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have ht : ContinuousAt (fun t : ℝ => t • v) 0 := by fun_prop
      simpa only [zero_smul] using ht.tendsto
    exact hlim.eventually (C.contDiffAt_expMap.eventually (by simp))
  have heq' : (fun t : ℝ => fderiv ℝ C.expMap (t • v) v) =ᶠ[𝓝 0] C.velocity σ := by
    filter_upwards [isOpen_Ioo.mem_nhds hz, heq.eventuallyEq_nhds, hc] with t ht he ht'
    exact (along (ht'.differentiableAt (by norm_num))).unique
      ((C.hasDerivAt_ray hσ hm ht).congr_of_eventuallyEq he)
  filter_upwards [isOpen_Ioo.mem_nhds hz, heq, heq', heq'.eventuallyEq_nhds, hc] with t ht he hw' hed ht'
  have hd : DifferentiableAt ℝ (fderiv ℝ C.expMap) (t • v) :=
    (ht'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show C.expMap (t • v) = _ from he, show fderiv ℝ C.expMap (t • v) v = _ from hw']
  exact (along_apply hd).unique ((C.hasDerivAt_velocity hσ hm ht).congr_of_eventuallyEq hed)

omit [FiniteDimensional ℝ E] in
private theorem unit_direction {v : E} (hv : v ≠ 0) :
    ∃ (s : ℝ) (u : E), C.g (C.coord q) u u = 1 ∧ v = s • u := by
  let s := Real.sqrt (C.g (C.coord q) v v)
  have hp : 0 < C.g (C.coord q) v v := C.form_pos C.center_mem_ball hv
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs' : s^2 = C.g (C.coord q) v v := Real.sq_sqrt hp.le
  refine ⟨s, s⁻¹ • v, ?_, (smul_inv_smul₀ hs v).symm⟩
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← hs']
  field_simp

/-- The acceleration in chart coordinates of a geodesic starting at q. -/
theorem expMap_second (v : E) :
    fderiv ℝ (fderiv ℝ C.expMap) 0 v v = -christoffel C.g (C.coord q) v v := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨s, u, hu, rfl⟩ := C.unit_direction hv
  have h : fderiv ℝ (fderiv ℝ C.expMap) 0 u u = -christoffel C.g (C.coord q) u u := by
    simpa only [zero_smul, C.expMap_zero, C.fderiv_expMap, ContinuousLinearMap.id_apply]
      using (C.expMap_accel hu).self_of_nhds
  simp only [map_smul, smul_apply, h, smul_neg]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

private theorem expMap_third_unit (hg : IsForm q C.g) {v : E} (hv : C.g (C.coord q) v v = 1) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ C.expMap)) 0 v v v =
    -fderiv ℝ (christoffel C.g) (C.coord q) v v v +
      (2 : ℝ) • christoffel C.g (C.coord q) v (christoffel C.g (C.coord q) v v) := by
  let F := C.expMap
  let Γ := christoffel C.g
  let x := C.coord q
  have h4 : ContDiffAt ℝ 4 F ((0 : ℝ) • v) := by rw [zero_smul]; exact C.contDiffAt_expMap
  have h3 := h4.fderiv_right (m := 3) (by norm_num)
  have h2 := h3.fderiv_right (m := 2) (by norm_num)
  have hpos : HasDerivAt (fun t : ℝ => F (t • v)) v 0 := by
    simpa only [zero_smul, F, C.fderiv_expMap, ContinuousLinearMap.id_apply]
      using along (h4.differentiableAt (by norm_num))
  have hΓ : HasDerivAt (fun t : ℝ => Γ (F (t • v))) (fderiv ℝ Γ x v) 0 := by
    have he : F ((0 : ℝ) • v) = x := by rw [zero_smul]; exact C.expMap_zero
    have hd : DifferentiableAt ℝ Γ (F ((0 : ℝ) • v)) := by
      rw [he]
      exact C.differentiableAt_christoffel hg C.center_mem_ball
    simpa only [Function.comp_def, he] using hd.hasFDerivAt.comp_hasDerivAt 0 hpos
  have hvel : HasDerivAt (fun t : ℝ => fderiv ℝ F (t • v) v) (-Γ x v v) 0 := by
    simpa only [zero_smul, F, C.expMap_second] using along_apply (h3.differentiableAt (by norm_num))
  have hleft := (along_apply (h2.differentiableAt (by norm_num))).clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hright := ((hΓ.clm_apply hvel).clm_apply hvel).neg
  have hh := hleft.unique (hright.congr_of_eventuallyEq (C.expMap_accel hv))
  simp only [zero_smul, F, x, Γ, C.expMap_zero, C.fderiv_expMap, ContinuousLinearMap.id_apply,
    add_apply, map_zero, add_zero, map_neg, neg_apply] at hh
  rw [hh, (C.leviCivita hg).torsion (C.coord q) C.center_mem_ball (christoffel C.g (C.coord q) v v) v, two_smul]
  abel

/-- Differentiating the geodesic equation in a fixed initial direction. -/
theorem expMap_third (hg : IsForm q C.g) (v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ C.expMap)) 0 v v v =
    -fderiv ℝ (christoffel C.g) (C.coord q) v v v +
      (2 : ℝ) • christoffel C.g (C.coord q) v (christoffel C.g (C.coord q) v v) := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨s, u, hu, rfl⟩ := C.unit_direction hv
  simp only [map_smul, smul_apply, C.expMap_third_unit hg hu, smul_neg, smul_add,
    smul_comm s (2 : ℝ)]

end PhysicalMemory.RayChart
