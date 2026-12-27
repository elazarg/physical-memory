module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two lemmas from calculus

A curve with small second differences has a continuous derivative, and the fundamental lemma of the calculus of
variations for one real function.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The difference quotients with steps `δ / 2 ^ n` converge uniformly on `[0, b]`. -/
theorem exists_deriv_of_second_difference {c : ℝ → E} (hc : Continuous c) {b δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc 0 b, ∀ h ∈ Icc 0 (δ / 2), ‖c (s + 2 * h) - (2 : ℝ) • c (s + h) + c s‖ ≤ C * (h * √h)) :
    ∃ p : ℝ → E, ContinuousOn p (Icc 0 b) ∧ ∀ t ∈ Icc 0 b, c t = c 0 + ∫ u in (0)..t, p u := by
  let d (n : ℕ) : ℝ := δ / 2 ^ n
  have hd : ∀ n, 0 < d n := fun n => by positivity
  have hd2 : ∀ n, d n = 2 * d (n + 1) := fun n => by simp only [d, pow_succ]; field_simp
  have hdle : ∀ n, d (n + 1) ≤ δ / 2 := fun n => by
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    simp only [d, pow_succ]
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  let q (n : ℕ) (s : ℝ) : E := (d n)⁻¹ • (c (s + d n) - c s)
  let r : ℝ := √(1 / 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := (Real.sqrt_lt' one_pos).2 (by norm_num)
  have hsq : ∀ n, √(d n) = √δ * r ^ n := fun n => by
    rw [show d n = δ * (1 / 2) ^ n by simp only [d, one_div, inv_pow]; rfl, Real.sqrt_mul hδ.le]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hstep : ∀ s ∈ Icc 0 b, ∀ n, dist (q n s) (q (n + 1) s) ≤ C * √δ * r ^ n := by
    intro s hs n
    have h1 := h s hs (d (n + 1)) ⟨(hd _).le, hdle n⟩
    have e1 : q n s - q (n + 1) s = (d n)⁻¹ • (c (s + 2 * d (n + 1)) - (2 : ℝ) • c (s + d (n + 1)) + c s) := by
      have e2 : (d (n + 1))⁻¹ = (d n)⁻¹ * 2 := by rw [hd2 n]; field_simp
      simp only [q]
      rw [e2, ← hd2 n]; module
    rw [dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hd n).le), inv_mul_le_iff₀ (hd n)]
    refine h1.trans ?_
    have h2 : √(d (n + 1)) ≤ √(d n) := Real.sqrt_le_sqrt (by linarith [hd2 n, hd (n + 1)])
    have h3 : d (n + 1) * √(d (n + 1)) ≤ d n * √(d n) :=
      mul_le_mul (by linarith [hd2 n, hd (n + 1)]) h2 (Real.sqrt_nonneg _) (hd n).le
    calc C * (d (n + 1) * √(d (n + 1))) ≤ C * (d n * √(d n)) := mul_le_mul_of_nonneg_left h3 hC
      _ = d n * (C * √δ * r ^ n) := by rw [hsq]; ring
  have hlim : ∀ s ∈ Icc 0 b, ∃ p, Tendsto (fun n => q n s) atTop (𝓝 p) := fun s hs =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 (hstep s hs))
  choose! p hp using hlim
  have hbound : ∀ n, ∀ s ∈ Icc 0 b, dist (q n s) (p s) ≤ C * √δ * r ^ n / (1 - r) := fun n s hs =>
    dist_le_of_le_geometric_of_tendsto r _ hr1 (hstep s hs) (hp s hs) n
  have hzero : Tendsto (fun n : ℕ => C * √δ * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * √δ)).div_const (1 - r)
  have hq : ∀ n, Continuous (q n) := fun n => by fun_prop
  have hpc : ContinuousOn p (Icc 0 b) := by
    refine TendstoUniformlyOn.continuousOn (F := q) (p := atTop) (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
      (Eventually.of_forall fun n => (hq n).continuousOn).frequently
    filter_upwards [hzero.eventually_lt_const hε] with n hn s hs
    rw [dist_comm]; exact (hbound n s hs).trans_lt hn
  refine ⟨p, hpc, fun t ht => ?_⟩
  have hsub : uIoc 0 t ⊆ Icc 0 b := by
    rw [uIoc_of_le ht.1]; exact fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩
  have hpi : IntervalIntegrable p volume 0 t :=
    (hpc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  -- the integrals of the difference quotients converge in two ways
  have h1 : Tendsto (fun n => ∫ u in (0)..t, q n u) atTop (𝓝 (∫ u in (0)..t, p u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa only [zero_mul] using hzero.mul_const |t - 0|)
    rw [← integral_sub ((hq n).intervalIntegrable _ _) hpi]
    refine norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [← dist_eq_norm]; exact hbound n u (hsub hu)
  have hd0 : Tendsto d atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hd n).ne'⟩
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul δ
    simpa [d, div_eq_mul_inv] using this
  let I (x : ℝ) : E := ∫ u in (0)..x, c u
  have hI : ∀ x, Tendsto (fun n => (d n)⁻¹ • (I (x + d n) - I x)) atTop (𝓝 (c x)) := fun x =>
    (hasDerivAt_iff_tendsto_slope_zero.1 (hc.integral_hasStrictDerivAt 0 x).hasDerivAt).comp hd0
  have h2 : Tendsto (fun n => ∫ u in (0)..t, q n u) atTop (𝓝 (c t - c 0)) := by
    refine ((hI t).sub (hI 0)).congr fun n => ?_
    simp only [q, I]
    have hc' : Continuous fun u => c (u + d n) := by fun_prop
    rw [intervalIntegral.integral_smul, integral_sub (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      integral_comp_add_right (fun u => c u), ← smul_sub, zero_add, integral_same, sub_zero]
    congr 1
    have := integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 (d n))
      (hc.intervalIntegrable (μ := volume) (d n) (t + d n))
    rw [← this]; abel
  rw [tendsto_nhds_unique h1 h2]; abel

/-- A curve on `[0, ℓ]` with small second differences extends to a curve with a continuous derivative. -/
theorem exists_extension_of_second_difference {c : ℝ → E} {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (hc : ContinuousOn c (Icc 0 ℓ))
    (h : ∀ s h, 0 ≤ s → 0 ≤ h → s + 2 * h ≤ ℓ → ‖c (s + 2 * h) - (2 : ℝ) • c (s + h) + c s‖ ≤ C * (h * √h)) :
    ∃ γ p : ℝ → E, Continuous p ∧ (∀ t, HasDerivAt γ (p t) t) ∧ EqOn γ c (Icc 0 ℓ) := by
  -- the derivative on the first two thirds of the interval
  have key : ∀ {c : ℝ → E}, ContinuousOn c (Icc 0 ℓ) →
      (∀ s h, 0 ≤ s → 0 ≤ h → s + 2 * h ≤ ℓ → ‖c (s + 2 * h) - (2 : ℝ) • c (s + h) + c s‖ ≤ C * (h * √h)) →
      ContDiffOn ℝ 1 c (Icc 0 (2 * ℓ / 3)) := by
    intro c hc h
    let c₁ : ℝ → E := IccExtend hℓ.le (fun t : Icc 0 ℓ => c t)
    have h1 : Continuous c₁ := (continuousOn_iff_continuous_domRestrict.1 hc).Icc_extend'
    have e1 : ∀ t ∈ Icc 0 ℓ, c₁ t = c t := fun t ht => IccExtend_of_mem _ _ ht
    obtain ⟨p, hp, hp'⟩ := exists_deriv_of_second_difference h1 (b := 2 * ℓ / 3) (δ := ℓ / 3) (by positivity) hC
      fun s hs h' hh => by
        rw [e1 _ ⟨by linarith [hs.1, hh.1], by linarith [hs.2, hh.2]⟩, e1 _ ⟨by linarith [hs.1, hh.1],
          by linarith [hs.2, hh.2]⟩, e1 _ ⟨hs.1, by linarith [hs.2]⟩]
        exact h s h' hs.1 hh.1 (by linarith [hs.2, hh.2])
    have hb : (0 : ℝ) ≤ 2 * ℓ / 3 := by positivity
    let P : ℝ → E := IccExtend hb (fun t : Icc 0 (2 * ℓ / 3) => p t)
    have hP : Continuous P := (continuousOn_iff_continuous_domRestrict.1 hp).Icc_extend'
    have hd : ∀ t, HasDerivAt (fun t => c 0 + ∫ u in (0)..t, P u) (P t) t := fun t =>
      ((hP.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
    have h2 : ContDiff ℝ 1 fun t => c 0 + ∫ u in (0)..t, P u := by
      rw [contDiff_one_iff_deriv]
      exact ⟨fun t => (hd t).differentiableAt, by rw [funext fun t => (hd t).deriv]; exact hP⟩
    refine h2.contDiffOn.congr fun t ht => ?_
    rw [← e1 t ⟨ht.1, by linarith [ht.2]⟩, hp' t ht, e1 0 ⟨le_rfl, hℓ.le⟩]
    congr 1
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le ht.1] at hu
    exact (IccExtend_of_mem hb (fun t : Icc 0 (2 * ℓ / 3) => p t) ⟨hu.1, hu.2.trans ht.2⟩).symm
  have h1 := key hc h
  have h2 := key (c := fun t => c (ℓ - t)) (hc.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    fun s h' hs hh hsh => by
      have := h (ℓ - s - 2 * h') h' (by linarith) hh (by linarith)
      rw [show ℓ - s - 2 * h' + 2 * h' = ℓ - s by ring, show ℓ - s - 2 * h' + h' = ℓ - (s + h') by ring] at this
      rw [show ℓ - (s + 2 * h') = ℓ - s - 2 * h' by ring]
      convert this using 2; abel
  have h3 : ContDiffOn ℝ 1 c (Icc (ℓ / 3) ℓ) := by
    refine (h2.comp (f := fun t => ℓ - t) (s := Icc (ℓ / 3) ℓ) (by fun_prop) fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun t _ => ?_
    simp
  have h4 : ContDiffOn ℝ 1 c (Icc 0 ℓ) := by
    intro t ht
    rcases lt_or_ge t (2 * ℓ / 3) with h5 | h5
    · refine (h1 t ⟨ht.1, h5.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h5)] with u hu hu'
      exact ⟨hu.1, hu'.le⟩
    · have h6 : ℓ / 3 < t := by linarith
      refine (h3 t ⟨h6.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h6)] with u hu hu'
      exact ⟨hu'.le, hu.2⟩
  have hu := uniqueDiffOn_Icc hℓ
  have h5 : ContinuousOn (derivWithin c (Icc 0 ℓ)) (Icc 0 ℓ) := h4.continuousOn_derivWithin hu le_rfl
  let P : ℝ → E := IccExtend hℓ.le (fun t : Icc 0 ℓ => derivWithin c (Icc 0 ℓ) t)
  have hP : Continuous P := (continuousOn_iff_continuous_domRestrict.1 h5).Icc_extend'
  refine ⟨fun t => c 0 + ∫ u in (0)..t, P u, P, hP, fun t =>
    ((hP.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _, fun t ht => ?_⟩
  have h6 : ∫ u in (0)..t, P u = c t - c 0 := by
    refine integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) (fun u hu => ?_)
      (hP.intervalIntegrable _ _)
    have mu : u ∈ Icc 0 ℓ := ⟨hu.1.le, hu.2.le.trans ht.2⟩
    have h7 := ((h4.differentiableOn one_ne_zero) u mu).hasDerivWithinAt
    rw [show P u = derivWithin c (Icc 0 ℓ) u from IccExtend_of_mem _ _ mu]
    exact h7.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
  simp only [h6]; abel

/-- If `∫ (A ψ' + B ψ) = 0` for all `ψ` that vanish at the ends, then `B` is the derivative of `A`. -/
theorem sub_eq_integral_of_variation {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : ∀ ψ ψ' : ℝ → ℝ, Continuous ψ' → (∀ t, HasDerivAt ψ (ψ' t) t) → ψ 0 = 0 → ψ ℓ = 0 →
      ∫ t in (0)..ℓ, (A t * ψ' t + B t * ψ t) = 0) {s t : ℝ} (hs : s ∈ Icc 0 ℓ) (ht : t ∈ Icc 0 ℓ) :
    A t - A s = ∫ u in s..t, B u := by
  let β (t : ℝ) : ℝ := ∫ u in (0)..t, B u
  have hβ : ∀ t, HasDerivAt β (B t) t := fun t => (hB.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun t => (hβ t).continuousAt
  let Φ (t : ℝ) : ℝ := A t - β t
  have hΦ : Continuous Φ := hA.sub hβc
  let m : ℝ := (∫ u in (0)..ℓ, Φ u) / ℓ
  let ψ (t : ℝ) : ℝ := ∫ u in (0)..t, (Φ u - m)
  have hψ' : Continuous fun u => Φ u - m := hΦ.sub continuous_const
  have hψ : ∀ t, HasDerivAt ψ (Φ t - m) t := fun t => (hψ'.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have h0 : ψ 0 = 0 := integral_same
  have h1 : ψ ℓ = 0 := by
    simp only [ψ]
    rw [integral_sub (hΦ.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [m]; field_simp; ring
  have h2 := h ψ _ hψ' hψ h0 h1
  have h3 : ∫ t in (0)..ℓ, (β t * (Φ t - m) + B t * ψ t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => β t * ψ t) (fun t _ => ?_)
      ((by fun_prop : Continuous fun t => β t * (Φ t - m) + B t * ψ t).intervalIntegrable _ _), h0, h1]
    · ring
    · exact ((hβ t).mul (hψ t)).congr_deriv (by ring)
  have h4 : ∫ t in (0)..ℓ, (Φ t - m) = 0 := h1
  have h5 : ∫ t in (0)..ℓ, (Φ t - m) ^ 2 = 0 := by
    have e : ∀ t, (Φ t - m) ^ 2 = (A t * (Φ t - m) + B t * ψ t) - (β t * (Φ t - m) + B t * ψ t) - m * (Φ t - m) :=
      fun t => by simp only [Φ]; ring
    simp_rw [e]
    have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 ℓ := fun h => h.intervalIntegrable _ _
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      h2, h3, intervalIntegral.integral_const_mul, h4]
    ring
  have h6 : ∀ t ∈ Icc 0 ℓ, Φ t = m := by
    intro t ht
    by_contra hne
    refine (integral_pos hℓ (by fun_prop) (fun t _ => sq_nonneg _) ⟨t, ht, ?_⟩).ne' h5
    have := sub_ne_zero.2 hne
    positivity
  have h7 := h6 s hs
  have h8 := h6 t ht
  have h9 : β s + ∫ u in s..t, B u = β t :=
    integral_add_adjacent_intervals (hB.intervalIntegrable _ _) (hB.intervalIntegrable _ _)
  simp only [Φ] at h7 h8
  linarith

end PhysicalMemory
