module

public import PhysicalMemory.Geometry.Extension
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The conditions on spaces hold in flat space

A check of the definitions `Wide` and `NonBranching`: they hold in every strictly convex normed space, for example a
Euclidean space, of dimension at least two for the first one.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

theorem nonBranching_of_strictConvexSpace : NonBranching V := by
  intro x y z z' hxy h h'
  have key : ∀ {z}, dist x z = dist x y + dist y z → SameRay ℝ (y - x) (z - y) := fun {z} h => by
    rw [sameRay_iff_norm_add, sub_add_sub_cancel', ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm z x, h,
      dist_comm y x, dist_comm z y]
  have h1 : SameRay ℝ (z - y) (z' - y) := (key h).symm.trans (key h') fun h0 => absurd (sub_eq_zero.1 h0).symm hxy
  rw [dist_comm y z, dist_comm y z', dist_eq_norm, dist_eq_norm, dist_eq_norm, ← SameRay.norm_sub h1,
    sub_sub_sub_cancel_right]

theorem wide_of_strictConvexSpace {u v : V} (huv : LinearIndependent ℝ ![u, v]) : Wide V := by
  have hu : u ≠ 0 := huv.ne_zero 0
  have hpair : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := LinearIndependent.pair_iff.1 huv
  intro x ρ hρ
  -- unit speed along `u`, and two points beside the line
  let e : V := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hu]
  obtain ⟨a, ha, h1, h2⟩ : ∃ a : ℝ, 0 < a ∧ ‖a • v‖ < ρ ∧ ‖a • v + a • u‖ < ρ := by
    have h1 : 0 < ‖v‖ + ‖u‖ + 1 := by positivity
    refine ⟨ρ / (‖v‖ + ‖u‖ + 1), by positivity, ?_, (norm_add_le _ _).trans_lt ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ h1]
      nlinarith [norm_nonneg u]
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_add, div_mul_eq_mul_div, div_lt_iff₀ h1]
      nlinarith
  -- two vectors with the same component along `v` are on one ray only if they are equal
  have hray : ∀ c d : ℝ, c ≠ d → |‖c • u - a • v‖ - ‖d • u - a • v‖| < ‖(c • u - a • v) - (d • u - a • v)‖ := by
    intro c d hcd
    refine abs_lt_norm_sub_of_not_sameRay fun h => ?_
    have h0 : ∀ c : ℝ, c • u - a • v ≠ 0 := fun c h => by
      have := (hpair c (-a) (by rw [neg_smul, ← sub_eq_add_neg, h])).2; linarith
    obtain ⟨m, n, hm, hn, h⟩ := h.exists_pos (h0 c) (h0 d)
    have h3 := hpair (m * c - n * d) (n * a - m * a) (by
      rw [← sub_eq_zero] at h; rw [← h]; module)
    have h4 : m = n := mul_right_cancel₀ ha.ne' (by linarith [h3.2])
    subst h4
    exact hcd (mul_left_cancel₀ hm.ne' (by linarith [h3.1]))
  have hrw : ∀ r c : ℝ, dist (x + r • e) (x + a • v + c • u) = ‖(r * ‖u‖⁻¹ - c) • u - a • v‖ := fun r c => by
    rw [dist_eq_norm]; congr 1; simp only [e]; module
  have hu' : ‖u‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hu)
  have hline : ∀ c r s : ℝ, r ≠ s → |dist (x + r • e) (x + a • v + c • u) - dist (x + s • e) (x + a • v + c • u)| <
      |r - s| := by
    intro c r s hrs
    rw [hrw, hrw]
    refine (hray _ _ fun h => hrs (mul_right_cancel₀ hu' (sub_left_injective h))).trans_eq ?_
    rw [show ((r * ‖u‖⁻¹ - c) • u - a • v) - ((s * ‖u‖⁻¹ - c) • u - a • v) = (r - s) • e by simp only [e]; module,
      norm_smul, he, mul_one, Real.norm_eq_abs]
  refine ⟨ρ / 2, by positivity, by linarith, fun r => x + r • e, x + a • v + (0 : ℝ) • u, x + a • v + a • u, by simp,
    ?_, ?_, fun r _ s _ => ?_, fun r _ => ?_, fun r _ s _ h => ⟨hline 0 r s h, hline a r s h⟩⟩
  · simpa [dist_eq_norm] using h1
  · rw [dist_eq_norm, show x - (x + a • v + a • u) = -(a • v + a • u) by module, norm_neg]; exact h2
  · rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  · rw [hrw, hrw]
    refine (hray _ _ fun h => ha.ne ?_).trans_eq ?_
    · linarith
    · rw [dist_eq_norm, ← norm_neg]; congr 1; module

theorem wide_euclidean {d : ℕ} (hd : 2 ≤ d) : Wide (EuclideanSpace ℝ (Fin d)) := by
  have h : LinearIndependent ℝ fun i : Fin 2 => EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hd i) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent.comp _ (Fin.castLE_injective hd)
  refine wide_of_strictConvexSpace (u := EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hd 0))
    (v := EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hd 1)) ?_
  convert h using 1
  ext i : 1
  fin_cases i <;> rfl

end PhysicalMemory
