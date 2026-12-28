module

public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Limiting wait for hyperbolic squares

The four-point gap of a square with diagonal D approaches twice the
logarithm of two from below. Its shortfall is at most 4 exp(−D).
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Filter
open scoped Topology

/-- Normalize the two exponentials in the formula for the hyperbolic
sine of half a side. Their difference and product determine how close
the first normalized term is to one. -/
private theorem shortfall (D : ℝ) :
    0 < 2 * log 2 - (2*D - 4*arsinh (sinh (D/2) / √2)) ∧
    2 * log 2 - (2*D - 4*arsinh (sinh (D/2) / √2)) ≤ 4 * exp (-D) := by
  let y := arsinh (sinh (D/2) / √2)
  let z := √2 * exp (y - D/2)
  let w := √2 * exp (-y - D/2)
  have hw : 0 < w := by unfold w; positivity
  have hs : sinh y * √2 = sinh (D/2) := by
    unfold y
    rw [sinh_arsinh, div_mul_cancel₀ _ (by positivity)]
  have sub : z - w = 1 - exp (-D) := by
    calc
      _ = 2 * (sinh y * √2) * exp (-(D/2)) := by
        unfold z w
        rw [sinh_eq, sub_eq_add_neg y, sub_eq_add_neg (-y), exp_add, exp_add]
        ring
      _ = _ := by
        rw [hs, sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_mul,
          ← exp_add, ← exp_add, add_neg_cancel, exp_zero, show -(D/2) + -(D/2) = -D by ring]
  have prod : z*w = 2 * exp (-D) := by
    unfold z w
    rw [mul_mul_mul_comm, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), ← exp_add,
      show y - D/2 + (-y - D/2) = -D by ring]
  have hz : 1 < z := by
    by_contra! h
    linarith only [sub, prod, h, mul_le_mul_of_nonneg_right h hw.le, exp_pos (-D)]
  have err : z - 1 ≤ exp (-D) := by
    linarith only [sub, prod, mul_le_mul_of_nonneg_right hz.le hw.le]
  have eq : 2 * log 2 - (2*D - 4*y) = 4 * log z := by
    unfold z
    rw [log_mul (by positivity) (by positivity), log_exp, log_sqrt (by norm_num)]
    ring
  rw [eq]
  exact ⟨mul_pos (by norm_num) (log_pos hz), mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos (zero_lt_one.trans hz)).trans err) (by norm_num)⟩

/-- The limiting wait cannot be attained at a finite diagonal. -/
theorem hyperbolic_lt_log_two (D : ℝ) :
    2*D - 4*arsinh (sinh (D/2) / √2) < 2*log 2 :=
  sub_pos.mp (shortfall D).1

/-- Hyperbolic squares with increasing diagonals approach the bound. -/
theorem hyperbolic_tendsto :
    Tendsto (fun D : ℝ => 2*D - 4*arsinh (sinh (D/2) / √2)) atTop (𝓝 (2*log 2)) := by
  have h := (tendsto_exp_neg_atTop_nhds_zero.const_mul 4).const_sub (2 * log 2)
  rw [mul_zero, sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun D => sub_le_comm.mp (shortfall D).2) (fun D => (hyperbolic_lt_log_two D).le)

end PhysicalMemory.FourPoint
