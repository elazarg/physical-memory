module

public import PhysicalMemory.Geometry.Transport

/-!
# Fields that vanish at the ends of a light segment

If the velocity of a family vanishes at the two ends of a short light segment, it is tangent to the segment: the family
moves the segment along itself, to first order.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem norm_extend_le (φ : C(Times, E)) (t : ℝ) : ‖extend φ t‖ ≤ ‖φ‖ := φ.norm_coe_le_norm _

/-- The place on a path whose velocity `w` is stationary, at a varying time `f`. -/
theorem hasDerivAt_position [CompleteSpace E] {w : ℝ → C(Times, E)} {x : ℝ → E} {f : ℝ → ℝ} {f' : ℝ}
    (hw : HasDerivAt w 0 0) (hx : HasDerivAt x 0 0) (hf : HasDerivAt f f' 0) (hf0 : f 0 ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u => x u + ∫ t in (0)..f u, extend (w u) t) (f' • extend (w 0) (f 0)) 0 := by
  have h1 : HasDerivAt (fun u => ∫ t in (0)..f u, extend (w 0) t) (f' • extend (w 0) (f 0)) 0 :=
    HasDerivAt.scomp (g₁ := fun y => ∫ t in (0)..y, extend (w 0) t) 0
      ((continuous_extend (w 0)).integral_hasStrictDerivAt 0 (f 0)).hasDerivAt hf
  have h2 : HasDerivAt (fun u => ∫ t in (0)..f u, extend (w u - w 0) t) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have k1 := hasDerivAt_iff_isLittleO.1 hw
    simp only [smul_zero, sub_zero, sub_self] at k1 ⊢
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound 1 ?_) k1
    filter_upwards [hf.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hf0)] with u hu
    have k2 : ∫ t in (0)..f 0, extend (0 : C(Times, E)) t = 0 := by
      simp only [show ∀ t, extend (0 : C(Times, E)) t = 0 from fun _ => rfl, intervalIntegral.integral_zero]
    rw [k2, sub_zero, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w u - w 0‖)
      fun t _ => norm_extend_le _ t).trans ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.2 ⟨hu.1.le, hu.2.le⟩)
  have h3 := hasDerivAt_add' hx (hasDerivAt_add' h2 h1)
  rw [zero_add, zero_add] at h3
  refine h3.congr_of_eventuallyEq (.of_forall fun u => ?_)
  beta_reduce
  congr 1
  rw [← intervalIntegral.integral_add ((continuous_extend _).intervalIntegrable _ _)
    ((continuous_extend _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (sub_add_cancel (extend (w u) t) (extend (w 0) t)).symm

variable {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 2 X] [FiniteDimensional ℝ E] {q : X}

namespace RayChart

variable (C : RayChart E q)

omit [IsManifold 𝓘(ℝ, E) 2 X] in
/-- A place on a ray, in the coordinates given by the ends. -/
theorem coord_eq_position {σ : ℝ → X} {s₀ s₁ s : ℝ} (hσ : IsRay σ s₀ s₁) (h01 : s₀ < s₁)
    (hm : ∀ t ∈ Icc s₀ s₁, σ t ∈ ball q C.r) (hs : s ∈ Icc s₀ s₁) :
    C.coord (σ s) = position C.S (C.e.symm (C.coord (σ s₀), C.coord (σ s₁))) (2 * ((s - s₀) / (s₁ - s₀)) - 1) ∧
      ∀ v, HasDerivAt (fun t => C.coord (σ t)) v s → C.velocity σ s = v →
        extend (C.S (C.e.symm (C.coord (σ s₀), C.coord (σ s₁)))) (2 * ((s - s₀) / (s₁ - s₀)) - 1) =
          ((s₁ - s₀) / 2) • v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hℓ : 0 < s₁ - s₀ := sub_pos.2 h01
  have m0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, h01.le⟩
  have m1 : s₁ ∈ Icc s₀ s₁ := ⟨h01.le, le_rfl⟩
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path hσ h01 hm
  have e0 := h4 s₀ m0
  have e1 := h4 s₁ m1
  rw [sub_self] at e0
  obtain ⟨u1, u2⟩ := C.segments.unique h1 h2 h3 (by
    rw [← e0, ← e1]; exact C.near₂ _ (hm _ m0) _ (hm _ m1))
  rw [← e0, ← e1] at u1 u2
  have ht : 2 * ((s - s₀) / (s₁ - s₀)) - 1 ∈ Icc (-1 : ℝ) 1 := by
    have k1 : 0 ≤ (s - s₀) / (s₁ - s₀) := div_nonneg (by linarith [hs.1]) hℓ.le
    have k2 : (s - s₀) / (s₁ - s₀) ≤ 1 := (div_le_one hℓ).2 (by linarith [hs.2])
    constructor <;> linarith
  have hst : (s₁ - s₀) / 2 * (2 * ((s - s₀) / (s₁ - s₀)) - 1) + (s₁ - s₀) / 2 = s - s₀ := by field_simp; ring
  refine ⟨?_, fun v hv hv' => ?_⟩
  · rw [position, u2, u1, integral_rescale h2 h3 _ ht, hst]
    exact h4 s hs
  · rw [u2, extend_rescale h2 _ ht, hst, ← C.velocity_eq h01 h3 h4 hs (by rw [hv']; exact hv), hv']

/-- A field that vanishes at the ends of a light segment is tangent to it. -/
theorem tangent {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) {σ : ℝ → X} {a b : ℝ} (hσ : IsRay σ a b)
    (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) {s₀ s₁ s T : ℝ} (hs₀ : s₀ ∈ Ioo a b) (hs₁ : s₁ ∈ Ioo a b)
    (hs : s ∈ Ioo s₀ s₁) (h0 : inChart q K (T + s₀, C.coord (σ s₀)) = 0)
    (h1 : inChart q K (T + s₁, C.coord (σ s₁)) = 0) :
    (inChart q K (T + s, C.coord (σ s))).2 = (inChart q K (T + s, C.coord (σ s))).1 • C.velocity σ s := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hK' := hK
  obtain ⟨F, rfl⟩ := hK'
  have h01 : s₀ < s₁ := hs.1.trans hs.2
  have hsub : ∀ t ∈ Icc s₀ s₁, t ∈ Icc a b := fun t ht => ⟨hs₀.1.le.trans ht.1, ht.2.trans hs₁.2.le⟩
  have hs' : s ∈ Ioo a b := ⟨hs₀.1.trans hs.1, hs.2.trans hs₁.2⟩
  have m0 := hm _ (Ioo_subset_Icc_self hs₀)
  have m1 := hm _ (Ioo_subset_Icc_self hs₁)
  have ms := hm _ (Ioo_subset_Icc_self hs')
  -- the motion of the three events
  have d0 := F.hasDerivAt_field (q := q) (z := (T + s₀, C.coord (σ s₀))) (C.coord_target m0)
  have d1 := F.hasDerivAt_field (q := q) (z := (T + s₁, C.coord (σ s₁))) (C.coord_target m1)
  have ds := F.hasDerivAt_field (q := q) (z := (T + s, C.coord (σ s))) (C.coord_target ms)
  rw [F.field_eq (z := (T + s₀, C.coord (σ s₀))) (C.coord_target m0), h0] at d0
  rw [F.field_eq (z := (T + s₁, C.coord (σ s₁))) (C.coord_target m1), h1] at d1
  rw [F.field_eq (z := (T + s, C.coord (σ s))) (C.coord_target ms)] at ds
  set k := inChart q F.velocity (T + s, C.coord (σ s))
  have z0 : F.local' q (0, (T + s₀, C.coord (σ s₀))) = (T + s₀, C.coord (σ s₀)) := F.local'_zero (C.coord_target m0)
  have z1 : F.local' q (0, (T + s₁, C.coord (σ s₁))) = (T + s₁, C.coord (σ s₁)) := F.local'_zero (C.coord_target m1)
  have zs : F.local' q (0, (T + s, C.coord (σ s))) = (T + s, C.coord (σ s)) := F.local'_zero (C.coord_target ms)
  let v (u : ℝ) : E × E :=
    C.e.symm ((F.local' q (u, (T + s₀, C.coord (σ s₀)))).2, (F.local' q (u, (T + s₁, C.coord (σ s₁)))).2)
  have htgt := C.near₂ _ m0 _ m1
  have hv0 : v 0 = C.e.symm (C.coord (σ s₀), C.coord (σ s₁)) := by simp only [v, z0, z1]
  have hv : HasDerivAt v 0 0 := by
    have k1 : DifferentiableAt ℝ C.e.symm (C.coord (σ s₀), C.coord (σ s₁)) :=
      ((C.segments.contDiffOn_symm _ htgt).contDiffAt (C.e.open_target.mem_nhds htgt)).differentiableAt one_ne_zero
    have k1' : HasFDerivAt C.e.symm (fderiv ℝ C.e.symm (C.coord (σ s₀), C.coord (σ s₁)))
        ((F.local' q (0, (T + s₀, C.coord (σ s₀)))).2, (F.local' q (0, (T + s₁, C.coord (σ s₁)))).2) := by
      rw [z0, z1]; exact k1.hasFDerivAt
    have k2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := C.e.symm)
      (f := fun u => ((F.local' q (u, (T + s₀, C.coord (σ s₀)))).2, (F.local' q (u, (T + s₁, C.coord (σ s₁)))).2))
      k1' (hasDerivAt_pair (hasDerivAt_snd' d0) (hasDerivAt_snd' d1))
    rw [show (((0 : ℝ × E).2, (0 : ℝ × E).2) : E × E) = 0 from rfl, map_zero] at k2
    exact k2
  have hw : HasDerivAt (fun u => C.S (v u)) 0 0 := by
    have k0 : v 0 ∈ C.e.source := by rw [hv0]; exact C.e.map_target htgt
    have k1 : DifferentiableAt ℝ C.S (v 0) :=
      ((C.segments.contDiffOn_velocity _ k0).contDiffAt (C.e.open_source.mem_nhds k0)).differentiableAt one_ne_zero
    have k2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) k1.hasFDerivAt hv
    rw [map_zero] at k2
    exact k2
  let f (u : ℝ) : ℝ :=
    2 * (((F.local' q (u, (T + s, C.coord (σ s)))).1 - (F.local' q (u, (T + s₀, C.coord (σ s₀)))).1) /
    ((F.local' q (u, (T + s₁, C.coord (σ s₁)))).1 - (F.local' q (u, (T + s₀, C.coord (σ s₀)))).1)) - 1
  have hf0 : f 0 = 2 * ((s - s₀) / (s₁ - s₀)) - 1 := by
    simp only [f, z0, z1, zs, add_sub_add_left_eq_sub]
  have hf : DifferentiableAt ℝ f 0 := by
    have e0 := (hasDerivAt_fst' d0).differentiableAt
    have e1 := (hasDerivAt_fst' d1).differentiableAt
    have es := (hasDerivAt_fst' ds).differentiableAt
    refine (((es.sub e0).div (e1.sub e0) ?_).const_mul 2).sub_const 1
    change (F.local' q (0, (T + s₁, C.coord (σ s₁)))).1 - (F.local' q (0, (T + s₀, C.coord (σ s₀)))).1 ≠ 0
    simp only [z0, z1, add_sub_add_left_eq_sub]
    exact (sub_pos.2 h01).ne'
  have hℓ : 0 < s₁ - s₀ := sub_pos.2 h01
  have hf1 : f 0 ∈ Ioo (-1 : ℝ) 1 := by
    rw [hf0]
    have k1 : 0 < (s - s₀) / (s₁ - s₀) := div_pos (by linarith [hs.1]) hℓ
    have k2 : (s - s₀) / (s₁ - s₀) < 1 := (div_lt_one hℓ).2 (by linarith [hs.2])
    constructor <;> linarith
  have hR := hasDerivAt_position hw (hasDerivAt_fst' hv) hf.hasDerivAt hf1
  -- the moved segment
  have hall : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc s₀ s₁, (F.map u (T + t, σ t)).2 ∈ ball q C.r := by
    have hsm : ContinuousOn (fun w : ℝ × ℝ => (F.map w.1 (T + w.2, σ w.2)).2) (univ ×ˢ Icc s₀ s₁) := by
      refine (continuous_snd.comp F.smooth.continuous).comp_continuousOn (continuousOn_fst.prodMk
        ((continuousOn_const.add continuousOn_snd).prodMk ?_))
      exact (hσ.mono hs₀.1.le hs₁.2.le).continuousOn.comp continuousOn_snd fun w hw => hw.2
    have k1 := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (K := Icc s₀ s₁)
      (P := fun u t => t ∈ Icc s₀ s₁ → (F.map u (T + t, σ t)).2 ∈ ball q C.r) fun t ht => by
        have k2 := (hsm (0, t) ⟨mem_univ _, ht⟩).eventually_mem (isOpen_ball.mem_nhds (by
          simp only [F.zero]; exact hm t (hsub t ht)))
        exact (eventually_nhdsWithin_iff.1 k2).mono fun w hw hw' => hw ⟨mem_univ _, hw'⟩
    filter_upwards [k1] with u hu t ht using hu t ht ht
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), (F.local' q (u, (T + s, C.coord (σ s)))).2 =
      (v u).1 + ∫ t in (0)..f u, extend (C.S (v u)) t := by
    filter_upwards [hall] with u hu
    have hρ : IsRay (fun τ => σ (τ - T)) (T + s₀) (T + s₁) := fun x hx y hy => by
      rw [hσ _ (hsub _ ⟨by linarith [hx.1], by linarith [hx.2]⟩) _ (hsub _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
      congr 1; ring
    obtain ⟨θ, σ', a1, a2, a3, a4⟩ := (F.map u).exists_image (by linarith) hρ
    have b4 : ∀ t ∈ Icc s₀ s₁, F.map u (T + t, σ t) = (θ (T + t), σ' (θ (T + t))) := fun t ht => by
      have := a4 (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [add_sub_cancel_left] at this
    have b5 : ∀ x ∈ Icc (θ (T + s₀)) (θ (T + s₁)), σ' x ∈ ball q C.r := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by linarith) a2 hx
      have k1 : y - T ∈ Icc s₀ s₁ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have k2 := hu _ k1
      rwa [b4 _ k1, add_sub_cancel] at k2
    have c0 : T + s₀ ∈ Icc (T + s₀) (T + s₁) := ⟨le_rfl, by linarith⟩
    have c1 : T + s₁ ∈ Icc (T + s₀) (T + s₁) := ⟨by linarith, le_rfl⟩
    have cs : T + s ∈ Icc (T + s₀) (T + s₁) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have k1 := (C.coord_eq_position a3 (a1 c0 c1 (by linarith)) b5
      ⟨a1.monotoneOn c0 cs cs.1, a1.monotoneOn cs c1 cs.2⟩).1
    have loc : ∀ t ∈ Icc s₀ s₁, F.local' q (u, (T + t, C.coord (σ t))) = (θ (T + t), C.coord (σ' (θ (T + t)))) :=
      fun t ht => by
        simp only [Family.local', inCharts, C.symm_coord (hm t (hsub t ht)), b4 t ht]; rfl
    simp only [v, f, loc s₀ ⟨le_rfl, h01.le⟩, loc s₁ ⟨h01.le, le_rfl⟩, loc s ⟨hs.1.le, hs.2.le⟩]
    exact k1
  have h2 := (hasDerivAt_snd' ds).unique (hR.congr_of_eventuallyEq hev)
  have h3 := (C.coord_eq_position (hσ.mono hs₀.1.le hs₁.2.le) h01 (fun t ht => hm t (hsub t ht))
    ⟨hs.1.le, hs.2.le⟩).2 _ (C.hasDerivAt_ray hσ hm hs') rfl
  rw [hf0, hv0, h3, smul_smul] at h2
  -- the factor is the time component
  have h4 := C.pairing_eq hK hσ hm hs' hs₀ T
  rw [RayChart.pairing, RayChart.pairing, h0] at h4
  change k.1 - C.g (C.coord (σ s)) (C.velocity σ s) k.2 = _ at h4
  rw [h2, map_smul, smul_eq_mul, C.speed_ray hσ hm hs', mul_one, Prod.fst_zero, Prod.snd_zero, map_zero, sub_zero,
    sub_eq_zero] at h4
  rw [h4]; exact h2

end RayChart

end PhysicalMemory
