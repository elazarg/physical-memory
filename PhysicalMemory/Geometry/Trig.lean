module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The functions of trigonometry in constant curvature

`sn k`, `cs k` and `vs k` are the sine, the cosine and `1 - cos` for the curvature `k`, with the scales that make them
continuous in `k`: `sn'' = -k sn`, `sn' = cs` and `vs' = sn`. For `k = 0` they are `t`, `1` and `t² / 2`.
-/

@[expose] public section

namespace PhysicalMemory

open Real Set

/-- The sine for the curvature `k`. -/
noncomputable def sn (k t : ℝ) : ℝ := if 0 < k then sin (√k * t) / √k else if k < 0 then sinh (√(-k) * t) / √(-k) else t

/-- The cosine for the curvature `k`. -/
noncomputable def cs (k t : ℝ) : ℝ := if 0 < k then cos (√k * t) else if k < 0 then cosh (√(-k) * t) else 1

/-- The integral of the sine, `(1 - cs k t) / k` if `k` is not zero. -/
noncomputable def vs (k t : ℝ) : ℝ := if k = 0 then t ^ 2 / 2 else (1 - cs k t) / k

variable (k : ℝ)

/-- To prove a statement for all curvatures. -/
theorem curvature_cases {p : ℝ → Prop} (h0 : p 0) (h1 : ∀ a > 0, p (a ^ 2)) (h2 : ∀ a > 0, p (-a ^ 2)) : p k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · have := h2 (√(-k)) (sqrt_pos.2 (by linarith))
    rwa [sq_sqrt (by linarith), neg_neg] at this
  · exact h0
  · have := h1 (√k) (sqrt_pos.2 h)
    rwa [sq_sqrt h.le] at this

variable {k}

@[simp] theorem sn_flat (t : ℝ) : sn 0 t = t := by simp [sn]
@[simp] theorem cs_flat (t : ℝ) : cs 0 t = 1 := by simp [cs]
@[simp] theorem vs_flat (t : ℝ) : vs 0 t = t ^ 2 / 2 := by simp [vs]

section
variable {a : ℝ} (ha : 0 < a) (t : ℝ)
include ha

theorem sn_sq : sn (a ^ 2) t = sin (a * t) / a := by simp [sn, ha.ne', sqrt_sq ha.le]
theorem cs_sq : cs (a ^ 2) t = cos (a * t) := by simp [cs, ha.ne', sqrt_sq ha.le]
theorem vs_sq : vs (a ^ 2) t = (1 - cos (a * t)) / a ^ 2 := by simp [vs, cs_sq ha, ha.ne']
theorem sn_neg_sq : sn (-a ^ 2) t = sinh (a * t) / a := by
  have h1 : ¬ 0 < -a ^ 2 := by nlinarith
  have h2 : -a ^ 2 < 0 := by nlinarith
  rw [sn, ite_eq_right h1, ite_eq_left h2, neg_neg, sqrt_sq ha.le]
theorem cs_neg_sq : cs (-a ^ 2) t = cosh (a * t) := by
  have h1 : ¬ 0 < -a ^ 2 := by nlinarith
  have h2 : -a ^ 2 < 0 := by nlinarith
  rw [cs, ite_eq_right h1, ite_eq_left h2, neg_neg, sqrt_sq ha.le]
theorem vs_neg_sq : vs (-a ^ 2) t = (cosh (a * t) - 1) / a ^ 2 := by
  rw [vs, ite_eq_right (by nlinarith), cs_neg_sq ha]; field_simp; ring
end

@[simp] theorem sn_zero : sn k 0 = 0 := by simp [sn]
@[simp] theorem cs_zero : cs k 0 = 1 := by simp [cs]
@[simp] theorem vs_zero : vs k 0 = 0 := by simp [vs]

theorem cs_eq (t : ℝ) : cs k t = 1 - k * vs k t := by
  by_cases h : k = 0
  · simp [h]
  · rw [vs, ite_eq_right h]; field_simp; ring

theorem sn_neg (t : ℝ) : sn k (-t) = -sn k t := by
  simp only [sn]; split_ifs <;> simp [neg_div]

theorem cs_neg (t : ℝ) : cs k (-t) = cs k t := by simp [cs]

theorem vs_neg (t : ℝ) : vs k (-t) = vs k t := by simp [vs, cs_neg]

theorem vs_abs (t : ℝ) : vs k |t| = vs k t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact vs_neg t

theorem sq_sn (t : ℝ) : sn k t ^ 2 = 2 * vs k t - k * vs k t ^ 2 := by
  refine curvature_cases k (p := fun k => sn k t ^ 2 = 2 * vs k t - k * vs k t ^ 2) ?_ (fun a ha => ?_) fun a ha => ?_
  · simp; ring
  · rw [sn_sq ha, vs_sq ha]; field_simp; linear_combination sin_sq_add_cos_sq (a * t)
  · rw [sn_neg_sq ha, vs_neg_sq ha]; field_simp; linear_combination (cosh_sq (a * t)) * (-1)

theorem sn_add (s t : ℝ) : sn k (s + t) = sn k s * cs k t + cs k s * sn k t := by
  refine curvature_cases k (p := fun k => sn k (s + t) = sn k s * cs k t + cs k s * sn k t) ?_ (fun a ha => ?_)
    fun a ha => ?_
  · simp
  · rw [sn_sq ha, sn_sq ha, sn_sq ha, cs_sq ha, cs_sq ha, mul_add, sin_add]; ring
  · rw [sn_neg_sq ha, sn_neg_sq ha, sn_neg_sq ha, cs_neg_sq ha, cs_neg_sq ha, mul_add, sinh_add]; ring

theorem vs_add (s t : ℝ) : vs k (s + t) = vs k s + vs k t - k * vs k s * vs k t + sn k s * sn k t := by
  refine curvature_cases k (p := fun k => vs k (s + t) = vs k s + vs k t - k * vs k s * vs k t + sn k s * sn k t) ?_
    (fun a ha => ?_) fun a ha => ?_
  · simp; ring
  · rw [vs_sq ha, vs_sq ha, vs_sq ha, sn_sq ha, sn_sq ha, mul_add, cos_add]; field_simp; ring
  · rw [vs_neg_sq ha, vs_neg_sq ha, vs_neg_sq ha, sn_neg_sq ha, sn_neg_sq ha, mul_add, cosh_add]; field_simp; ring

theorem vs_sub (s t : ℝ) : vs k (s - t) = vs k s + vs k t - k * vs k s * vs k t - sn k s * sn k t := by
  rw [sub_eq_add_neg, vs_add, vs_neg, sn_neg]; ring

theorem sn_sub (s t : ℝ) : sn k (s - t) = sn k s * cs k t - cs k s * sn k t := by
  rw [sub_eq_add_neg, sn_add, cs_neg, sn_neg]; ring

theorem hasDerivAt_sn (t : ℝ) : HasDerivAt (sn k) (cs k t) t := by
  refine curvature_cases k (p := fun k => HasDerivAt (sn k) (cs k t) t) ?_ (fun a ha => ?_) fun a ha => ?_
  · rw [cs_flat, funext sn_flat]; exact hasDerivAt_id t
  · rw [funext (sn_sq ha), cs_sq ha]
    have := (((hasDerivAt_id t).const_mul a).sin).div_const a
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  · rw [funext (sn_neg_sq ha), cs_neg_sq ha]
    have := (((hasDerivAt_id t).const_mul a).sinh).div_const a
    refine this.congr_deriv ?_
    simp only [id]; field_simp

theorem hasDerivAt_vs (t : ℝ) : HasDerivAt (vs k) (sn k t) t := by
  refine curvature_cases k (p := fun k => HasDerivAt (vs k) (sn k t) t) ?_ (fun a ha => ?_) fun a ha => ?_
  · rw [sn_flat, funext vs_flat]
    refine (((hasDerivAt_id t).pow 2).div_const 2).congr_deriv ?_
    simp
  · rw [funext (vs_sq ha), sn_sq ha]
    refine ((((hasDerivAt_id t).const_mul a).cos.const_sub 1).div_const (a ^ 2)).congr_deriv ?_
    simp only [id]; field_simp
  · rw [funext (vs_neg_sq ha), sn_neg_sq ha]
    refine ((((hasDerivAt_id t).const_mul a).cosh.sub_const 1).div_const (a ^ 2)).congr_deriv ?_
    simp only [id]; field_simp

theorem hasDerivAt_cs (t : ℝ) : HasDerivAt (cs k) (-k * sn k t) t := by
  rw [funext (cs_eq (k := k))]
  exact (((hasDerivAt_vs t).const_mul k).const_sub 1).congr_deriv (by ring)

theorem contDiff_vs : ContDiff ℝ ⊤ (vs k) := by
  refine curvature_cases k (p := fun k => ContDiff ℝ ⊤ (vs k)) ?_ (fun a ha => ?_) fun a ha => ?_
  · rw [funext vs_flat]; fun_prop
  · rw [funext (vs_sq ha)]; fun_prop
  · rw [funext (vs_neg_sq ha)]; fun_prop

theorem contDiff_sn : ContDiff ℝ ⊤ (sn k) := by
  refine curvature_cases k (p := fun k => ContDiff ℝ ⊤ (sn k)) ?_ (fun a ha => ?_) fun a ha => ?_
  · rw [funext sn_flat]; fun_prop
  · rw [funext (sn_sq ha)]; fun_prop
  · rw [funext (sn_neg_sq ha)]; fun_prop

theorem contDiff_cs : ContDiff ℝ ⊤ (cs k) := by
  rw [funext (cs_eq (k := k))]; exact contDiff_const.sub (contDiff_const.mul contDiff_vs)

/-- `t` is positive and smaller than `π / √k` if `k` is positive. -/
def Short (k t : ℝ) : Prop := 0 < t ∧ (0 < k → √k * t < π)

theorem Short.mono {s t : ℝ} (h : Short k t) (hs : 0 < s) (hst : s ≤ t) : Short k s :=
  ⟨hs, fun hk => (mul_le_mul_of_nonneg_left hst (sqrt_nonneg k)).trans_lt (h.2 hk)⟩

theorem sn_pos {t : ℝ} (h : Short k t) : 0 < sn k t := by
  revert h
  refine curvature_cases k (p := fun k => Short k t → 0 < sn k t) ?_ (fun a ha h => ?_) fun a ha h => ?_
  · intro h; rw [sn_flat]; exact h.1
  · have := h.2 (by positivity)
    rw [sqrt_sq ha.le] at this
    rw [sn_sq ha]
    exact div_pos (sin_pos_of_pos_of_lt_pi (mul_pos ha h.1) this) ha
  · rw [sn_neg_sq ha]
    exact div_pos (sinh_pos_iff.2 (mul_pos ha h.1)) ha

/-- `vs k` grows up to `π / √k`. -/
theorem vs_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : 0 < k → √k * t ≤ π) : vs k s < vs k t := by
  have h1 : StrictMonoOn (vs k) (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_vs.continuous.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_vs x).deriv]
    exact sn_pos ⟨hx.1, fun hk => (mul_lt_mul_of_pos_left hx.2 (sqrt_pos.2 hk)).trans_le (ht hk)⟩
  exact h1 ⟨hs, hst.le⟩ ⟨hs.trans hst.le, le_rfl⟩ hst

theorem vs_nonneg (t : ℝ) : 0 ≤ vs k t := by
  refine curvature_cases k (p := fun k => 0 ≤ vs k t) ?_ (fun a ha => ?_) fun a ha => ?_
  · rw [vs_flat]; positivity
  · rw [vs_sq ha]; exact div_nonneg (by linarith [cos_le_one (a * t)]) (by positivity)
  · rw [vs_neg_sq ha]; exact div_nonneg (by linarith [one_le_cosh (a * t)]) (by positivity)

theorem vs_pos {t : ℝ} (h : 0 < t) (ht : 0 < k → √k * t ≤ π) : 0 < vs k t := by
  have := vs_strictMono (k := k) le_rfl h ht
  rwa [vs_zero] at this

theorem eq_zero_of_vs {t : ℝ} (h0 : 0 ≤ t) (ht : 0 < k → √k * t ≤ π) (h : vs k t = 0) : t = 0 := by
  by_contra hne
  exact (vs_pos (lt_of_le_of_ne h0 (Ne.symm hne)) ht).ne' h

end PhysicalMemory
