module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ptolemy's inequality from weighted comparison

Choose weights so that the two radicands have the same coefficient
on the squared chord lengths. Cauchy–Schwarz then gives the product
of the diagonals, and the opposite sides contribute in equal pairs.
-/

namespace PhysicalMemory

private theorem chord_lower {x y m a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x*y + 4*m*a*b ≤ Real.sqrt (x^2 + 4*m*a^2) * Real.sqrt (y^2 + 4*m*b^2) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [mul_nonneg hm.le (sq_nonneg (a*y - b*x))]

public theorem chord_products {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : ∀ p q u v : ℝ, 0 < p → 0 < q → 0 < u → 0 < v →
      Real.sqrt ((p+q)^2 + 4*p*q*a^2) * Real.sqrt ((u+v)^2 + 4*u*v*b^2) ≤
        p*u*(1+2*c^2) + p*v*(1+2*d^2) + q*u*(1+2*e^2) + q*v*(1+2*f^2)) :
    a*b ≤ c*f + d*e := by
  have hp := mul_pos he hf
  have hq := mul_pos hc hd
  have hu := mul_pos hd hf
  have hv := mul_pos hc he
  have hm : 0 < c*d*e*f := by positivity
  have hw := h _ _ _ _ hp hq hu hv
  rw [show 4*(e*f)*(c*d) = 4*(c*d*e*f) by ring,
      show 4*(d*f)*(c*e) = 4*(c*d*e*f) by ring] at hw
  have h' := (chord_lower (add_pos hp hq) (add_pos hu hv) hm ha hb).trans hw
  refine le_of_mul_le_mul_left ?_ hm
  linarith only [h']

end PhysicalMemory
