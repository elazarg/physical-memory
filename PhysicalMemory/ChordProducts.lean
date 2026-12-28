module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ptolemy's inequality from weighted model comparison

Choose weights so that the two radicands have the same coefficient
on the squared chord lengths. Cauchy–Schwarz for negative curvature
and its reverse for positive curvature then give a bound on the
product of the diagonals. The opposite sides contribute in equal pairs.
-/

namespace PhysicalMemory

open Real

private theorem chord_lower {k x y m a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (hx' : 4*m ≤ x^2) (hy' : 4*m ≤ y^2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : k*a^2 ≤ 1) (hb' : k*b^2 ≤ 1) :
    (-k)*(x*y - 4*k*m*a*b) ≤ (-k)*(√(x^2 - 4*k*m*a^2) * √(y^2 - 4*k*m*b^2)) := by
  have hX : 0 ≤ x^2 - 4*k*m*a^2 := by
    linarith only [hx', mul_le_mul_of_nonneg_left ha' hm.le]
  have hY : 0 ≤ y^2 - 4*k*m*b^2 := by
    linarith only [hy', mul_le_mul_of_nonneg_left hb' hm.le]
  have hsq : (√(x^2 - 4*k*m*a^2) * √(y^2 - 4*k*m*b^2))^2 - (x*y - 4*k*m*a*b)^2 =
      -k * (4*m*(a*y-b*x)^2) := by
    rw [mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]
    ring
  have hnn : 0 ≤ 4*m*(a*y-b*x)^2 := by positivity
  rcases le_total k 0 with hk | hk
  · have hz : 0 ≤ x*y - 4*k*m*a*b := by
      linarith only [mul_pos hx hy, mul_nonneg (neg_nonneg.mpr hk) (mul_nonneg hm.le (mul_nonneg ha hb))]
    apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr hk)
    refine (sq_le_sq₀ hz (by positivity)).mp ?_
    exact sub_nonneg.mp (hsq.symm ▸ mul_nonneg (neg_nonneg.mpr hk) hnn)
  · have hxy : 4*m ≤ x*y := by
      rcases le_total x y with h | h
      · exact hx'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h hx.le)
      · exact hy'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right h hy.le)
    have hab : k*a*b ≤ 1 := by
      linarith only [ha', hb', mul_nonneg hk (sq_nonneg (a-b))]
    have hz : 0 ≤ x*y - 4*k*m*a*b := by
      linarith only [hxy, mul_le_mul_of_nonneg_left hab hm.le]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk)
    refine (sq_le_sq₀ (by positivity) hz).mp ?_
    exact sub_nonpos.mp (hsq.symm ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hnn)

public theorem chord_products {k a b c d e f : ℝ} (hk : k ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : k*a^2 ≤ 1) (hb' : k*b^2 ≤ 1) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : ∀ p q u v : ℝ, 0 < p → 0 < q → 0 < u → 0 < v →
      (-k)*(√((p+q)^2 - 4*k*p*q*a^2) * √((u+v)^2 - 4*k*u*v*b^2)) ≤
        (-k)*(p*u*(1-2*k*c^2) + p*v*(1-2*k*d^2) + q*u*(1-2*k*e^2) + q*v*(1-2*k*f^2))) :
    a*b ≤ c*f + d*e := by
  have hp := mul_pos he hf
  have hq := mul_pos hc hd
  have hu := mul_pos hd hf
  have hv := mul_pos hc he
  have hm : 0 < c*d*e*f := by positivity
  have hx : 4*(c*d*e*f) ≤ (e*f+c*d)^2 := by linarith only [sq_nonneg (e*f-c*d)]
  have hy : 4*(c*d*e*f) ≤ (d*f+c*e)^2 := by linarith only [sq_nonneg (d*f-c*e)]
  have hw := h _ _ _ _ hp hq hu hv
  rw [show 4*k*(e*f)*(c*d) = 4*k*(c*d*e*f) by ring,
      show 4*k*(d*f)*(c*e) = 4*k*(c*d*e*f) by ring] at hw
  have h' := (chord_lower (add_pos hp hq) (add_pos hu hv) hm hx hy ha hb ha' hb').trans hw
  refine le_of_mul_le_mul_left ?_ (mul_pos (sq_pos_of_ne_zero hk) hm)
  linarith only [h']

end PhysicalMemory
