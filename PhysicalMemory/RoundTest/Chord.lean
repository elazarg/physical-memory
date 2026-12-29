module

public import PhysicalMemory.RoundTest.Square
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PhysicalMemory.Geometry.Schur
import Mathlib.Tactic.Module

/-!
# Putting the square on the unit sphere

Use a prescribed chord as one diagonal. The other diagonal is parallel
to a common normal of the chord and its midpoint vector. This choice
also works for antipodal endpoints. The peak line is perpendicular to
the square and each height has smaller absolute value than its time.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Source Target
open scoped RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem normal (x y : E) {a : ℝ} (ha : 0 < a) :
    ∃ z : E, ‖z‖ = a ∧ ⟪x, z⟫ = 0 ∧ ⟪y, z⟫ = 0 := by
  obtain ⟨w, hw, hx, hy⟩ := exists_common_orthogonal (B := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
    (by rw [finrank_euclideanSpace_fin]) (fun _ h => real_inner_self_pos.mpr h) x y
  change ⟪w, w⟫ = 1 at hw
  change ⟪x, w⟫ = 0 at hx
  change ⟪y, w⟫ = 0 at hy
  have hw' : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [← real_inner_self_eq_norm_sq, hw, one_pow])
  exact ⟨a • w, by simp [norm_smul, abs_of_pos ha, hw'],
    by rw [real_inner_smul_right, hx, mul_zero], by rw [real_inner_smul_right, hy, mul_zero]⟩

private theorem height_lt_time (y : Target) : |height y| < time y := by
  cases y <;> norm_num [height, time, Real.lt_sqrt]

/-- A similarity placing the source square on the unit sphere with
u and v opposite. The other two vertices are both closer to u than v is. -/
theorem chord (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    ∃ (f : Vec → E) (a : ℝ), 0 < a ∧
      (∀ x y, dist (f x) (f y) ^ 2 = a^2 * normSq (y-x)) ∧
      f (foot x₁) = u ∧ (∀ b, f (foot (x₂ b)) = v) ∧
      (∀ b, ‖f (foot (x₃ b))‖ = 1 ∧ f (foot (x₃ b)) ≠ u ∧ ‖u-f (foot (x₃ b))‖ < ‖u-v‖) ∧
      (∀ b, ‖f (foot (x₄ b))‖ = 1 ∧ f (foot (x₄ b)) ≠ u ∧ ‖u-f (foot (x₄ b))‖ < ‖u-v‖) ∧
      ∀ y, ‖f (peak y)‖ < 1 + a * time y := by
  let m := (1/2 : ℝ) • (v + u)
  let d := (1/2 : ℝ) • (v - u)
  let a := ‖d‖
  have ha : 0 < a := norm_pos_iff.mpr
    (smul_ne_zero (by norm_num : (1/2 : ℝ) ≠ 0) (sub_ne_zero.mpr hne.symm))
  have hm : ‖m‖^2 + a^2 = 1 := by
    simp only [m, a, d, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
      norm_sub_sq_real, hu, hv]
    ring
  have huv : ‖u-v‖ = 2*a := by
    rw [norm_sub_rev]
    simp only [a, d, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  obtain ⟨p, hp, hdp, hmp⟩ := normal d m ha
  obtain ⟨q, hq, hdq, hpq⟩ := normal d p ha
  let f (x : Vec) := m + (x.1 • d + x.2.1 • p + x.2.2 • q)
  have hdist (x y : Vec) : dist (f x) (f y) ^ 2 = a^2 * normSq (y-x) := by
    rw [dist_comm, dist_eq_norm, show f y - f x =
      (y.1 - x.1) • d + (y.2.1 - x.2.1) • p + (y.2.2 - x.2.2) • q by unfold f; module]
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, hdp, hdq, hpq, hp, hq, show ‖d‖ = a from rfl,
      normSq, dot, Prod.fst_sub, Prod.snd_sub]
    ring
  have hf : f (foot x₁) = u := by
    simp [f, foot, m, d]
    module
  have side (b : ℝ) (hb : b^2 = 1) :
      ‖f (0,b,0)‖ = 1 ∧ f (0,b,0) ≠ u ∧ ‖u-f (0,b,0)‖ < ‖u-v‖ := by
    have hs : ‖u-f (0,b,0)‖^2 = a^2 * 2 := by
      rw [← dist_eq_norm, ← hf, hdist]
      norm_num [foot, normSq, dot, ← sq, hb]
    refine ⟨?_, ?_, ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simpa [f, norm_add_sq_real, real_inner_smul_right, hmp, norm_smul, mul_pow, hb, hp] using hm
    · intro he
      rw [he, sub_self, norm_zero] at hs
      nlinarith
    · rw [huv]
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)
  refine ⟨f, a, ha, hdist, hf, ?_, fun _ => side 1 (by norm_num), fun _ => side (-1) (by norm_num), ?_⟩
  · intro b
    simp [f, foot, m, d]
    module
  intro y
  have h₁ : ‖m‖ ≤ 1 := by nlinarith [sq_nonneg a]
  have h₂ := mul_lt_mul_of_pos_left (height_lt_time y) ha
  simp only [f, peak, zero_smul, zero_add]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h₁ ?_)
  rw [norm_smul, hq, Real.norm_eq_abs, mul_comm]
  exact h₂

end PhysicalMemory.RoundTest
