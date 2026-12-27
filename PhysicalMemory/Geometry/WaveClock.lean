module

public import PhysicalMemory.Geometry.WaveMap

/-!
# Clocks in a plane wave

The clocks are on the null lines on which only `u` changes. The differentials of the clocks that are read at one point
are in general position. Directions that depend injectively on as many parameters are also in general position.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

/-- A proper space of covectors vanishes on a vector. -/
theorem exists_annihilated {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p : Submodule ℝ (W →L[ℝ] ℝ)} (hp : p ≠ ⊤) : ∃ w : W, w ≠ 0 ∧ ∀ a ∈ p, a w = 0 := by
  let L := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).symm
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (p.map L.toLinearMap)
  have h2 : finrank ℝ (p.map L.toLinearMap) < finrank ℝ W := by
    rw [LinearEquiv.finrank_map_eq L p, ← Subspace.dual_finrank_eq (K := ℝ) (V := W), ← L.finrank_eq]
    exact Submodule.finrank_lt hp
  have h3 : (p.map L.toLinearMap).dualCoannihilator ≠ ⊥ := fun h => by
    rw [h, finrank_bot, add_zero] at h1; exact h2.ne h1
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨w, hw0, fun a ha => (Submodule.mem_dualCoannihilator _).1 hw (L a) (Submodule.mem_map_of_mem ha)⟩

theorem eq_zero_of_polynomial {a b : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, t * a + t ^ 2 * b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  have h1 := h (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have h2 := h (y := -(ε / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
  have h3 : ε * a = 0 := by linarith
  have h4 : ε ^ 2 * b = 0 := by linarith
  exact ⟨(mul_eq_zero.1 h3).resolve_left hε.ne', (mul_eq_zero.1 h4).resolve_left (by positivity)⟩

/-- Unit vectors that depend injectively on enough parameters are in general position. -/
theorem generic_of_injOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {g : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : ∀ v w, g v w = g w v) (hpos : ∀ v ≠ 0, 0 < g v v) (hd : finrank ℝ E = finrank ℝ F + 1)
    (h2 : 2 ≤ finrank ℝ E) {A : Set F} (hA : IsOpen A) {v : F → E} (hc : ContinuousOn v A) (hi : InjOn v A)
    (hu : ∀ ζ ∈ A, g (v ζ) (v ζ) = 1) : Generic fun ζ : A => covector g (v ζ) := by
  intro p hp
  have hc' : Continuous fun ζ : A => covector g (v ζ) := by
    have k : Continuous fun ζ : A => v ζ := continuousOn_iff_continuous_domRestrict.1 hc
    exact continuous_const.sub ((g.continuous.comp k).clm_comp continuous_const)
  refine ⟨((Submodule.isClosed_of_finiteDimensional p).preimage hc').isOpen_compl, ?_⟩
  refine dense_iff_inter_open.2 fun U hU ⟨ζ, hζ⟩ => ?_
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  have hV : Ioi (0 : ℝ) ×ˢ (U' ∩ A) ∈ 𝓝 ((1 : ℝ), (ζ : F)) :=
    prod_mem_nhds (Ioi_mem_nhds one_pos) ((hU'.inter hA).mem_nhds ⟨hζ, ζ.2⟩)
  have key : ∀ z ∈ Ioi (0 : ℝ) ×ˢ (U' ∩ A), g (z.1 • v z.2) (z.1 • v z.2) = z.1 ^ 2 := fun z hz => by
    simp only [map_smul, smul_apply, smul_eq_mul, hu _ hz.2.2]; ring
  have h1 := image_mem_nhds_of_injOn (f := fun z : ℝ × F => z.1 • v z.2) (by simp [finrank_prod, hd]; ring) hV
    (continuousOn_fst.smul (hc.comp continuousOn_snd fun z hz => hz.2.2)) (fun z hz w hw e => by
      have e1 := key z hz
      have e : z.1 • v z.2 = w.1 • v w.2 := e
      rw [e, key w hw] at e1
      have e2 : z.1 = w.1 := ((sq_eq_sq₀ hw.1.le hz.1.le).1 e1).symm
      rw [e2] at e
      exact Prod.ext e2 (hi hz.2.2 hw.2.2 (smul_right_injective _ (ne_of_gt hw.1) e)))
  simp only [one_smul] at h1
  have h3 : (Subtype.val : UnitVector g → E) ⁻¹' ((fun z : ℝ × F => z.1 • v z.2) '' Ioi (0 : ℝ) ×ˢ (U' ∩ A)) ∈
      𝓝 (⟨v ζ, hu _ ζ.2⟩ : UnitVector g) := continuous_subtypeVal.continuousAt.preimage_mem_nhds h1
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 ((generic_covector hsymm hpos h2 p hp).2 ⟨v ζ, hu _ ζ.2⟩) _ h3
  obtain ⟨z, hz, e⟩ := hw
  have e : z.1 • v z.2 = w.1 := e
  have e1 := key z hz
  rw [e, w.2] at e1
  have e2 : z.1 = 1 := by
    have : (0 : ℝ) < z.1 := hz.1
    nlinarith
  rw [e2, one_smul] at e
  refine ⟨⟨z.2, hz.2.2⟩, hz.2.1, ?_⟩
  have : covector g w.1 ∉ p := hw'
  rwa [← e] at this

namespace WaveForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WaveForm F}

/-- The last time at which light leaves the line of all `(r, v₁, ζ₁)` in order to arrive at `P`. -/
noncomputable def clock (m : WaveForm F) (v₁ : ℝ) (ζ₁ : F) (P : ℝ × ℝ × F) : ℝ := P.1 - m.cost v₁ P.2.1 ζ₁ P.2.2

theorem before_iff_cost {P Q : ℝ × ℝ × F} (h : P.2.1 < Q.2.1) :
    m.Before P Q ↔ m.cost P.2.1 Q.2.1 P.2.2 Q.2.2 < Q.1 - P.1 := by
  have h1 := sub_pos.2 h
  rw [cost, div_lt_iff₀ h1, Before, sep, sub_pos]
  exact and_iff_right h

theorem light_iff_clock {v₁ r : ℝ} {ζ₁ : F} {P : ℝ × ℝ × F} (h : v₁ < P.2.1) :
    m.Light (r, v₁, ζ₁) P ↔ m.clock v₁ ζ₁ P = r := by
  rw [Light, le_iff_cost (P := (r, v₁, ζ₁)) h, before_iff_cost (P := (r, v₁, ζ₁)) h, not_lt, clock]
  exact ⟨fun k => by linarith [k.1, k.2], fun k => ⟨by simp only; linarith, by simp only; linarith⟩⟩

/-- The form divided by the difference of the times. -/
noncomputable def quot (m : WaveForm F) (v₁ v : ℝ) : F × F →L[ℝ] F × F →L[ℝ] ℝ := (v - v₁)⁻¹ • m.form v₁ v

theorem cost_eq_quot (v₁ v : ℝ) (z z' : F) : m.cost v₁ v z z' = m.quot v₁ v (z, z') (z, z') := by
  rw [cost, quot, smul_apply, smul_apply, smul_eq_mul, div_eq_inv_mul]

variable (hC : ContDiffOn ℝ 2 (fun x : ℝ × ℝ => m.form x.1 x.2) (m.dom ×ˢ m.dom)) {v₁ : ℝ} (h1 : v₁ ∈ m.dom)
  {P : ℝ × ℝ × F} (hP : P.2.1 ∈ m.dom) (h : v₁ < P.2.1)
include hC h1 hP h

theorem contDiffAt_quot : ContDiffAt ℝ 2 (m.quot v₁) P.2.1 := by
  have k1 : ContDiffAt ℝ 2 (fun v => m.form v₁ v) P.2.1 :=
    ContDiffAt.comp (g := fun x : ℝ × ℝ => m.form x.1 x.2) (f := fun v : ℝ => (v₁, v)) _
      (hC.contDiffAt ((m.isOpen_dom.prod m.isOpen_dom).mem_nhds ⟨h1, hP⟩)) (by fun_prop)
  exact ((contDiffAt_id.sub contDiffAt_const).inv (sub_pos.2 h).ne').smul k1

theorem contDiffAt_clock (ζ₁ : F) : ContDiffAt ℝ 2 (m.clock v₁ ζ₁) P := by
  have k1 : ContDiffAt ℝ 2 (fun P : ℝ × ℝ × F => m.quot v₁ P.2.1) P :=
    ContDiffAt.comp (g := m.quot v₁) (f := fun P : ℝ × ℝ × F => P.2.1) P (contDiffAt_quot hC h1 hP h) (by fun_prop)
  have k2 : ContDiffAt ℝ 2 (fun P : ℝ × ℝ × F => (ζ₁, P.2.2)) P := by fun_prop
  have k3 := contDiffAt_fst.sub ((k1.clm_apply k2).clm_apply k2)
  exact k3.congr_of_eventuallyEq (.of_forall fun P => by rw [clock, cost_eq_quot])

theorem fderiv_clock (ζ₁ : F) (w : ℝ × ℝ × F) : fderiv ℝ (m.clock v₁ ζ₁) P w = w.1 -
    (w.2.1 * deriv (m.quot v₁) P.2.1 (ζ₁, P.2.2) (ζ₁, P.2.2) + (m.quot v₁ P.2.1 (0, w.2.2) (ζ₁, P.2.2) +
      m.quot v₁ P.2.1 (ζ₁, P.2.2) (0, w.2.2))) := by
  have k0 := ((contDiffAt_quot hC h1 hP h).differentiableAt two_ne_zero).hasDerivAt.hasFDerivAt
  have k1 : HasFDerivAt (fun P : ℝ × ℝ × F => m.quot v₁ P.2.1) _ P :=
    HasFDerivAt.comp (g := m.quot v₁) (f := fun P : ℝ × ℝ × F => P.2.1) P k0 (hasFDerivAt_snd.fst)
  have k5 : HasFDerivAt (fun P : ℝ × ℝ × F => P.2) (.snd ℝ ℝ (ℝ × F)) P := hasFDerivAt_snd
  have k2 : HasFDerivAt (fun P : ℝ × ℝ × F => (ζ₁, P.2.2)) _ P := (hasFDerivAt_const ζ₁ P).prodMk k5.snd
  have k3 := hasFDerivAt_fst.sub ((k1.clm_apply k2).clm_apply k2)
  have k4 : HasFDerivAt (m.clock v₁ ζ₁) _ P :=
    k3.congr_of_eventuallyEq (.of_forall fun P => by rw [clock, cost_eq_quot]; rfl)
  rw [k4.fderiv]
  simp
  ring

/-- The cost of a displacement at the start decreases. -/
theorem deriv_quot_neg (hm : m.IsOrder) {x : F} (hx : x ≠ 0) : deriv (m.quot v₁) P.2.1 (x, 0) (x, 0) < 0 := by
  let B := m.quot v₁ P.2.1
  let ℓ (w : F) : ℝ := B (x, 0) (0, w) + B (0, w) (x, 0)
  have hd : HasDerivAt (fun v => m.cost v₁ v x 0) (deriv (m.quot v₁) P.2.1 (x, 0) (x, 0)) P.2.1 := by
    have k0 := ((contDiffAt_quot hC h1 hP h).differentiableAt two_ne_zero).hasDerivAt
    have k1 := (k0.clm_apply (hasDerivAt_const P.2.1 ((x, 0) : F × F))).clm_apply
      (hasDerivAt_const P.2.1 ((x, 0) : F × F))
    simp only [map_zero, add_zero] at k1
    exact k1.congr_of_eventuallyEq (.of_forall fun v => cost_eq_quot _ _ _ _)
  have key : ∀ w : F, deriv (m.quot v₁) P.2.1 (x, 0) (x, 0) ≤ ℓ w + 9 / 8 * ‖w‖ ^ 2 := fun w => by
    have k1 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsGT_le_nhdsNE 0)
    have k2 : Tendsto (fun t : ℝ => ℓ w + t * B (0, w) (0, w) + 9 / 8 * ‖w‖ ^ 2) (𝓝[>] 0)
        (𝓝 (ℓ w + 9 / 8 * ‖w‖ ^ 2)) :=
      ((by fun_prop : Continuous fun t : ℝ => ℓ w + t * B (0, w) (0, w) + 9 / 8 * ‖w‖ ^ 2).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    have k3 : ∀ᶠ t : ℝ in 𝓝[>] 0, P.2.1 + t ∈ m.dom :=
      ((by fun_prop : Continuous fun t : ℝ => P.2.1 + t).tendsto' 0 P.2.1 (by simp)).mono_left nhdsWithin_le_nhds
        (m.isOpen_dom.mem_nhds hP)
    refine le_of_tendsto_of_tendsto k1 k2 ?_
    filter_upwards [k3, self_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have e1 := cost_le hm h1 hP ht h (by linarith : P.2.1 < P.2.1 + t) x (t • w) 0
    have e2 : m.cost v₁ P.2.1 x (t • w) = m.cost v₁ P.2.1 x 0 + (t * ℓ w + t ^ 2 * B (0, w) (0, w)) := by
      have k : ((x, t • w) : F × F) = (x, 0) + t • (0, w) := by simp
      rw [cost_eq_quot, cost_eq_quot, k]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ℓ, B]
      ring
    have e3 : m.cost P.2.1 (P.2.1 + t) (t • w) 0 ≤ t * (9 / 8 * ‖w‖ ^ 2) := by
      have k := (abs_le.1 (m.near _ hP _ ht (t • w, 0))).2
      simp only [sub_zero, norm_zero, norm_smul, Real.norm_of_nonneg ht0.le] at k
      rw [cost, add_sub_cancel_left, div_le_iff₀ ht0]
      linarith
    rw [smul_eq_mul, inv_mul_le_iff₀ ht0]
    linarith
  by_contra hq
  push Not at hq
  have hℓ : ℓ x = 0 := eq_zero_of_quadratic (b := 9 / 8 * ‖x‖ ^ 2) fun t => by
    have k := hq.trans (key (t • x))
    have k1 : ℓ (t • x) = t * ℓ x := by
      have e : ((0, t • x) : F × F) = t • (0, x) := by simp
      simp only [ℓ, e, map_smul, smul_apply, smul_eq_mul]; ring
    rw [k1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at k
    linarith
  refine hx (eq_zero_of_pol h1 hP ?_)
  have hv := (sub_pos.2 h).ne'
  have k : ℓ x = (P.2.1 - v₁)⁻¹ * m.pol v₁ P.2.1 (x, 0) (0, x) := by
    simp only [ℓ, B, quot, pol, smul_apply, smul_eq_mul]; ring
  rw [k] at hℓ
  exact (mul_eq_zero.1 hℓ).resolve_left (inv_ne_zero hv)

/-- The differentials of the clocks are in general position. -/
theorem generic_clock [FiniteDimensional ℝ F] [Nontrivial F] (hm : m.IsOrder) {A : Set F} (hA : IsOpen A) :
    Generic fun ζ : A => fderiv ℝ (m.clock v₁ ζ) P := by
  intro p hp
  have hc : Continuous fun ζ : A => fderiv ℝ (m.clock v₁ ζ) P := by
    refine continuous_clm_apply.2 fun w => ?_
    simp only [fderiv_clock hC h1 hP h]
    fun_prop
  refine ⟨((Submodule.isClosed_of_finiteDimensional p).preimage hc).isOpen_compl, ?_⟩
  refine dense_iff_inter_open.2 fun U hU ⟨ζ, hζ⟩ => ?_
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  by_contra hne
  have hall : ∀ ζ' ∈ U' ∩ A, fderiv ℝ (m.clock v₁ ζ') P ∈ p := fun ζ' hζ' => by
    by_contra k
    exact hne ⟨⟨ζ', hζ'.2⟩, hζ'.1, k⟩
  obtain ⟨⟨a, b, ξ⟩, hw0, hw⟩ := exists_annihilated hp
  set q := deriv (m.quot v₁) P.2.1
  set B := m.quot v₁ P.2.1
  -- the restriction to a line
  have line : ∀ x : F, (∀ᶠ t : ℝ in 𝓝 0, t * -(b * (q (x, 0) (ζ, P.2.2) + q (ζ, P.2.2) (x, 0)) +
      (B (0, ξ) (x, 0) + B (x, 0) (0, ξ))) + t ^ 2 * -(b * q (x, 0) (x, 0)) = 0) := fun x => by
    have k1 : ∀ᶠ t : ℝ in 𝓝 0, (ζ : F) + t • x ∈ U' ∩ A :=
      (by fun_prop : Continuous fun t : ℝ => (ζ : F) + t • x).tendsto' 0 (ζ : F) (by simp)
        ((hU'.inter hA).mem_nhds ⟨hζ, ζ.2⟩)
    filter_upwards [k1] with t ht
    have e1 := hw _ (hall _ ht)
    have e2 := hw _ (hall _ ⟨hζ, ζ.2⟩)
    rw [fderiv_clock hC h1 hP h] at e1 e2
    have k : (((ζ : F) + t • x, P.2.2) : F × F) = ((ζ : F), P.2.2) + t • (x, (0 : F)) := by simp
    rw [k] at e1
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at e1 e2
    linear_combination e1 - e2
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hb : b = 0 := by
    have k := (eq_zero_of_polynomial (line x)).2
    exact (mul_eq_zero.1 (neg_eq_zero.1 k)).resolve_right (deriv_quot_neg hC h1 hP h hm hx).ne
  have hξ : ξ = 0 := by
    have k := (eq_zero_of_polynomial (line ξ)).1
    rw [hb, zero_mul, zero_add, neg_eq_zero] at k
    refine eq_zero_of_pol h1 hP ?_
    have k1 : B (0, ξ) (ξ, 0) + B (ξ, 0) (0, ξ) = (P.2.1 - v₁)⁻¹ * m.pol v₁ P.2.1 (ξ, 0) (0, ξ) := by
      simp only [B, quot, pol, smul_apply, smul_eq_mul]; ring
    rw [k1] at k
    exact (mul_eq_zero.1 k).resolve_left (inv_ne_zero (sub_pos.2 h).ne')
  have ha : a = 0 := by
    have k := hw _ (hall _ ⟨hζ, ζ.2⟩)
    rw [fderiv_clock hC h1 hP h, hb, hξ] at k
    have e0 : ((0 : F), (0 : F)) = 0 := rfl
    simp only [e0, map_zero, zero_apply, zero_mul, add_zero, sub_zero] at k
    exact k
  exact hw0 (by rw [ha, hb, hξ]; rfl)

end WaveForm

end PhysicalMemory
