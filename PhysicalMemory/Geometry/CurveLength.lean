module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import PhysicalMemory.Geometry.LocalMetric

/-!
# Lengths of curves in a chart

A family of bilinear forms `g x` that is Lipschitz in `x` is compared with the single form at the start of a curve.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology MeasureTheory intervalIntegral Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sq_integral_le {f : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hf : ContinuousOn f (Icc 0 ℓ)) :
    (∫ t in (0)..ℓ, f t) ^ 2 ≤ ℓ * ∫ t in (0)..ℓ, f t ^ 2 := by
  let m := (∫ t in (0)..ℓ, f t) / ℓ
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 ℓ) → IntervalIntegrable f volume 0 ℓ := fun h =>
    h.intervalIntegrable_of_Icc hℓ.le
  have h1 : 0 ≤ ∫ t in (0)..ℓ, (f t - m) ^ 2 := integral_nonneg hℓ.le fun _ _ => sq_nonneg _
  have h2 : ∫ t in (0)..ℓ, (f t - m) ^ 2 = (∫ t in (0)..ℓ, f t ^ 2) - 2 * m * (∫ t in (0)..ℓ, f t) + ℓ * m ^ 2 := by
    have e : ∀ t, (f t - m) ^ 2 = f t ^ 2 - 2 * m * f t + m ^ 2 := fun t => by ring
    simp_rw [e]
    have i1 : IntervalIntegrable (fun t => f t ^ 2) volume 0 ℓ := hi (hf.pow 2)
    have i2 : IntervalIntegrable (fun t => 2 * m * f t) volume 0 ℓ := hi (continuousOn_const.mul hf)
    rw [integral_add (i1.sub i2) (hi continuousOn_const), integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h3 : m * ℓ = ∫ t in (0)..ℓ, f t := div_mul_cancel₀ _ hℓ.ne'
  rw [h2, ← h3] at h1
  rw [← h3]
  nlinarith [mul_nonneg hℓ.le h1]

/-- Bounds for the forms on a ball. -/
structure FormBounds (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x₀ : E) (R K : ℝ) : Prop where
  one_le : 1 ≤ K
  continuousOn : ContinuousOn g (ball x₀ R)
  bound : ∀ x ∈ ball x₀ R, ‖g x‖ ≤ K
  lipschitz : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖g x - g y‖ ≤ K * ‖x - y‖
  lower : ∀ x ∈ ball x₀ R, ∀ v, ‖v‖ ^ 2 ≤ K * g x v v
  nonneg : ∀ x v, 0 ≤ g x v v
  le_sqrt : ∀ x v w, g x v w ≤ √(g x v v) * √(g x w w)

set_option maxSynthPendingDepth 5 in
/-- A twice differentiable family of positive forms has bounds as in `LocalMetric` close to a point. -/
theorem exists_bounds [ProperSpace E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x₀ : E} {T : Set E} (hT : IsOpen T) (hx : x₀ ∈ T)
    (hg : ContDiffOn ℝ 2 g T) (hpos : ∀ x ∈ T, ∀ v ≠ 0, 0 < g x v v) : ∃ R > 0, ∃ K, 1 ≤ K ∧ ball x₀ R ⊆ T ∧
      (∀ x ∈ ball x₀ R, ‖g x‖ ≤ K) ∧ (∀ x ∈ ball x₀ R, HasFDerivAt g (fderiv ℝ g x) x) ∧
      (∀ x ∈ ball x₀ R, ‖fderiv ℝ g x‖ ≤ K) ∧
      (∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ K * ‖x - y‖) ∧
      ∀ x ∈ ball x₀ R, ∀ v, ‖v‖ ^ 2 ≤ K * g x v v := by
  obtain ⟨R, hR, hRT⟩ := nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hx)
  have hsub : ball x₀ R ⊆ closedBall x₀ R := ball_subset_closedBall
  have hc : IsCompact (closedBall x₀ R) := isCompact_closedBall _ _
  have hd : ContDiffOn ℝ 1 (fderiv ℝ g) T := hg.fderiv_of_isOpen hT (by norm_num)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ g)) T := hd.continuousOn_fderiv_of_isOpen hT le_rfl
  obtain ⟨C₁, h1⟩ := hc.exists_bound_of_continuousOn (hg.continuousOn.mono hRT)
  obtain ⟨C₂, h2⟩ := hc.exists_bound_of_continuousOn (hd.continuousOn.mono hRT)
  obtain ⟨C₃, h3⟩ := hc.exists_bound_of_continuousOn (hdd.mono hRT)
  obtain ⟨m, hm, hm'⟩ : ∃ m, 0 < m ∧ ∀ z ∈ closedBall x₀ R ×ˢ sphere (0 : E) 1, m ≤ g z.1 z.2 z.2 := by
    refine (hc.prod (isCompact_sphere _ _)).exists_forall_le' ?_ fun z hz => hpos z.1 (hRT hz.1) z.2 ?_
    · have h4 : ContinuousOn (fun z : E × E => g z.1) (closedBall x₀ R ×ˢ sphere (0 : E) 1) :=
        (hg.continuousOn.mono hRT).comp continuousOn_fst fun z hz => hz.1
      exact (h4.clm_apply continuousOn_snd).clm_apply continuousOn_snd
    · exact ne_zero_of_mem_unit_sphere (⟨z.2, hz.2⟩ : sphere (0 : E) 1)
  let K := max 1 (max C₁ (max C₂ (max C₃ m⁻¹)))
  have k1 : C₁ ≤ K := by simp [K]
  have k2 : C₂ ≤ K := by simp [K]
  have k3 : C₃ ≤ K := by simp [K]
  have k4 : m⁻¹ ≤ K := by simp [K]
  refine ⟨R, hR, K, le_max_left _ _, hsub.trans hRT, fun x hx => (h1 x (hsub hx)).trans k1, fun x hx => ?_,
    fun x hx => (h2 x (hsub hx)).trans k2, fun x hx y hy => ?_, fun x hx v => ?_⟩
  · exact ((hg.contDiffAt (hT.mem_nhds (hRT (hsub hx)))).differentiableAt two_ne_zero).hasFDerivAt
  · refine (convex_ball x₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le (f' := fderiv ℝ (fderiv ℝ g))
      (fun z hz => ?_) (fun z hz => (h3 z (hsub hz)).trans k3) hy hx
    exact ((hd.contDiffAt (hT.mem_nhds (hRT (hsub hz)))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h4 := hm' (x, ‖v‖⁻¹ • v) ⟨hsub hx, by simp [norm_smul, hn.ne']⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at h4
    have h5 : m * ‖v‖ ^ 2 ≤ g x v v := by
      calc m * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * g x v v)) * ‖v‖ ^ 2 := by gcongr
        _ = g x v v := by field_simp
    have h6 : 0 ≤ g x v v := le_trans (by positivity) h5
    calc ‖v‖ ^ 2 = m⁻¹ * (m * ‖v‖ ^ 2) := by field_simp
      _ ≤ K * g x v v := by gcongr

namespace FormBounds

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {x₀ : E} {R K : ℝ} (B : FormBounds g x₀ R K)

include B

theorem norm_le {x : E} (hx : x ∈ ball x₀ R) (v : E) : ‖v‖ ≤ K * √(g x v v) := by
  have hK := B.one_le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (B.nonneg x v)]
  have h1 := B.nonneg x v
  have h2 : K * g x v v ≤ K ^ 2 * g x v v := by gcongr; nlinarith
  exact (B.lower x hx v).trans h2

/-- The form at another point is larger by a factor close to one. -/
theorem sqrt_le {x y : E} (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ R) (v : E) {r : ℝ} (hr : ‖y - x‖ ≤ r) :
    √(g y v v) ≤ (1 + K ^ 2 * r) * √(g x v v) := by
  have hK := B.one_le
  have hK0 : 0 ≤ K := by linarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  have h0 := B.nonneg x v
  have h1 := (abs_le.1 (abs_apply_le_of_le ((B.lipschitz y hy x hx).trans (mul_le_mul_of_nonneg_left hr hK0))
    (le_refl ‖v‖) (le_refl ‖v‖))).2
  simp only [sub_apply] at h1
  have h2 : K * r * ‖v‖ * ‖v‖ ≤ K ^ 2 * r * g x v v := by
    calc K * r * ‖v‖ * ‖v‖ = K * r * ‖v‖ ^ 2 := by ring
      _ ≤ K * r * (K * g x v v) := by gcongr; exact B.lower x hx v
      _ = _ := by ring
  have h3 : 0 ≤ K ^ 2 * r := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h0]
  nlinarith [mul_nonneg h3 h0, mul_nonneg (mul_nonneg h3 h3) h0]

variable {c : ℝ → E}

theorem continuousOn_speed (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball x₀ R) :
    ContinuousOn (fun t => √(g (c t) (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t))) (Icc 0 1) := by
  have hd := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  exact (((B.continuousOn.comp hc.continuousOn hm).clm_apply hd).clm_apply hd).sqrt

theorem norm_sub_le (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball x₀ R) {L : ℝ}
    (hL : ∫ t in (0)..1, √(g (c t) (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t)) ≤ L) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖c t - c 0‖ ≤ K * L := by
  have hK0 : 0 ≤ K := zero_le_one.trans B.one_le
  have hd := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hs := B.continuousOn_speed hc hm
  have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
  let s (t : ℝ) : ℝ := √(g (c t) (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t))
  have hs : ContinuousOn s (Icc 0 1) := hs
  have h1 : ‖c t - c 0‖ ≤ ∫ u in (0)..t, K * s u := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 (hc.continuousOn.mono hsub) (fun u hu => ?_)
      (Eventually.of_forall fun u hu => ?_) ((continuousOn_const.mul (hs.mono hsub)).intervalIntegrable_of_Icc ht.1)
    · have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le ht.2⟩
      exact ((hc.differentiableOn one_ne_zero u (Ioo_subset_Icc_self hu')).differentiableAt
        (Icc_mem_nhds hu'.1 hu'.2)).differentiableWithinAt
    · have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le ht.2⟩
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu'.1 hu'.2)]
      exact B.norm_le (hm u (Ioo_subset_Icc_self hu')) _
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  gcongr
  refine le_trans ?_ hL
  exact integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (hs.intervalIntegrable_of_Icc zero_le_one)

/-- A curve of length `L` joins only points that are at most a little further apart in the form at its start. -/
theorem sqrt_le_length (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball x₀ R) {L : ℝ}
    (hL : ∫ t in (0)..1, √(g (c t) (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t)) ≤ L) :
    √(g (c 0) (c 1 - c 0) (c 1 - c 0)) ≤ (1 + K ^ 3 * L) * L := by
  have hK0 : 0 ≤ K := zero_le_one.trans B.one_le
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let s (t : ℝ) : ℝ := √(g (c t) (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t))
  have hs : ContinuousOn s (Icc 0 1) := B.continuousOn_speed hc hm
  have hL0 : 0 ≤ L := (integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _).trans hL
  set N := √(g (c 0) (c 1 - c 0) (c 1 - c 0)) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  let T : E → ℝ := fun v => g (c 0) v (c 1 - c 0)
  have h1 : N ^ 2 = ∫ t in (0)..1, T (derivWithin c (Icc 0 1) t) := by
    rw [hN, Real.sq_sqrt (B.nonneg _ _)]
    symm
    refine integral_eq_sub_of_hasDeriv_right_of_le (f := fun t => T (c t)) zero_le_one ?_ (fun u hu => ?_) ?_
      |>.trans ?_
    · exact (continuousOn_const.clm_apply hc.continuousOn).clm_apply continuousOn_const
    · have h2 := ((hc.differentiableOn one_ne_zero u (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)
      exact ((((g (c 0)).flip (c 1 - c 0)).hasFDerivAt.comp_hasDerivAt u h2)).hasDerivWithinAt
    · exact ((continuousOn_const.clm_apply hd).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    · simp only [T, map_sub, sub_apply]; ring
  have h2 : ∫ t in (0)..1, T (derivWithin c (Icc 0 1) t) ≤ ∫ t in (0)..1, ((1 + K ^ 3 * L) * N) * s t := by
    refine integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
    · exact ((continuousOn_const.clm_apply hd).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    · exact (continuousOn_const.mul hs).intervalIntegrable_of_Icc zero_le_one
    · refine (B.le_sqrt _ _ _).trans ?_
      have h3 := B.sqrt_le (hm t ht) (hm 0 m0) (derivWithin c (Icc 0 1) t) (r := K * L)
        (by rw [norm_sub_rev]; exact B.norm_sub_le hc hm hL ht)
      calc _ ≤ ((1 + K ^ 2 * (K * L)) * s t) * N := by gcongr
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 : N * N ≤ N * ((1 + K ^ 3 * L) * L) := by
    have : ((1 + K ^ 3 * L) * N) * (∫ t in (0)..1, s t) ≤ ((1 + K ^ 3 * L) * N) * L := by gcongr
    linarith
  rcases hN0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left h3 h

end FormBounds

end PhysicalMemory
