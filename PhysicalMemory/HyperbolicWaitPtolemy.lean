module

public import PhysicalMemory.HyperbolicWaitBound
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Lengthening two diagonals in the upper half-plane

Reflect either, both or neither of A and C in the real axis and use
ordinary Euclidean Ptolemy. After normalization a reflected endpoint
changes sinh to cosh. The four inequalities give exactly the four
coefficients in the hyperbolic addition formulas for two extra lengths.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open scoped UpperHalfPlane ComplexConjugate
open Real

private noncomputable def point (z : ℍ) (i : Bool) : ℂ :=
  if i then conj (z : ℂ) else z

private noncomputable def chord (i : Bool) (d : ℝ) : ℝ := if i then cosh d else sinh d

private theorem chord_eq (z w : ℍ) (i j : Bool) :
    chord (i != j) (dist z w / 2) = dist (point z i) (point w j) / (2 * √z.im * √w.im) := by
  cases i <;> cases j <;> simp only [chord, point, Bool.false_eq_true, Bool.false_bne, Bool.true_bne,
    Bool.not_true, Bool.not_false, ↓reduceIte, Complex.dist_conj_conj]
  · rw [UpperHalfPlane.sinh_half_dist, sqrt_mul z.im_pos.le, mul_assoc]
  · rw [UpperHalfPlane.cosh_half_dist, sqrt_mul z.im_pos.le, mul_assoc]
  · rw [dist_comm z w, UpperHalfPlane.cosh_half_dist, sqrt_mul w.im_pos.le,
      mul_comm (√w.im), mul_assoc, dist_comm]
  · rw [UpperHalfPlane.sinh_half_dist, sqrt_mul z.im_pos.le, mul_assoc]

private theorem reflected (A B C x : ℍ) (i j : Bool) :
    chord (i != false) (dist A B / 2) * chord (j != false) (dist C x / 2) ≤
      chord (i != j) (dist A C / 2) * chord (false != false) (dist B x / 2) +
      chord (j != false) (dist C B / 2) * chord (i != false) (dist A x / 2) := by
  simp only [chord_eq, div_mul_div_comm]
  rw [show (2 * √A.im * √C.im) * (2 * √B.im * √x.im) =
        (2 * √A.im * √B.im) * (2 * √C.im * √x.im) by ring,
      show (2 * √C.im * √B.im) * (2 * √A.im * √x.im) =
        (2 * √A.im * √B.im) * (2 * √C.im * √x.im) by ring, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist _ _ _ _

/-- The hyperbolic half-plane satisfies the chord inequality even after
lengthening both diagonals, adding twice s at A and twice t at C. -/
theorem extended_sinh_ptolemy_hyperbolic : ExtendedSinhPtolemy ℍ := by
  intro A B C x s t hs ht
  have h₁ := reflected A B C x false false
  have h₂ := reflected A B C x true false
  have h₃ := reflected A B C x false true
  have h₄ := reflected A B C x true true
  norm_num [chord] at h₁ h₂ h₃ h₄
  have hcs := (cosh_pos s).le
  have hct := (cosh_pos t).le
  have hss := sinh_nonneg_iff.mpr hs
  have hst := sinh_nonneg_iff.mpr ht
  simp only [sinh_add, cosh_add]
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hcs hct),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hss hct),
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg hcs hst),
    mul_le_mul_of_nonneg_right h₄ (mul_nonneg hss hst)]

theorem sinh_ptolemy_hyperbolic : SinhPtolemy ℍ := extended_sinh_ptolemy_hyperbolic.ptolemy

end PhysicalMemory.FourPoint
