module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# A hyperbolic median is no longer than its Euclidean comparison

For a fixed sum of squares, the product of the two hyperbolic cosines
increases as the two arguments approach each other. Convexity of sinh
on the positive half-line gives the sign of its derivative.
-/

@[expose] public section

namespace PhysicalMemory

open Real Set

private theorem sinh_comparison {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    0 ≤ sinh u * (1 / (2*u)) * cosh v + cosh u * (sinh v * (-1 / (2*v))) := by
  have hs : ConvexOn ℝ (Ici 0) sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn ?_
    rw [Real.deriv_sinh]
    exact cosh_strictMonoOn.monotoneOn.mono interior_subset
  have hv : 0 < v := hu.trans huv
  have h := hs.secant_mono_aux1 (x := 0) (z := v+u) (y := v-u) le_rfl
    (show 0 ≤ v+u by linarith) (by linarith) (by linarith)
  rw [sinh_zero, sinh_sub, sinh_add] at h
  field_simp
  linarith

private noncomputable def pairCosh (s x : ℝ) := cosh (√x) * cosh (√(s-x))

private theorem pairCosh_mono (s : ℝ) : MonotoneOn (pairCosh s) (Icc 0 (s/2)) := by
  have hcont : Continuous (pairCosh s) := by unfold pairCosh; fun_prop
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun x => sinh (√x) * (1 / (2*√x)) * cosh (√(s-x)) +
      cosh (√x) * (sinh (√(s-x)) * (-1 / (2*√(s-x)))))
    hcont.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have h : HasDerivAt (fun y : ℝ => s-y) (-1) x := (hasDerivAt_id' x).const_sub _
    exact ((hasDerivAt_sqrt hx.1.ne').cosh.mul
      (h.sqrt (show s-x ≠ 0 by linarith [hx.1,hx.2])).cosh).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    exact sinh_comparison (sqrt_pos.mpr hx.1)
      (sqrt_lt_sqrt hx.1.le (by linarith [hx.2]))

private theorem pairCosh_le {s x y : ℝ} (hx : 0 ≤ x) (hl : x ≤ y) (hr : y ≤ s-x) :
    pairCosh s x ≤ pairCosh s y := by
  have h : x ∈ Icc 0 (s/2) := ⟨hx, by linarith⟩
  rcases le_total y (s/2) with hy|hy
  · exact pairCosh_mono s h ⟨by linarith,hy⟩ hl
  · rw [show pairCosh s y = pairCosh s (s-y) by unfold pairCosh; rw [sub_sub_cancel, mul_comm]]
    exact pairCosh_mono s h ⟨by linarith,by linarith⟩ (by linarith)

/-- The triangle inequalities and the hyperbolic midpoint identity imply
the Euclidean upper bound on the squared median. -/
theorem median_sq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : a ≤ b+c) (h₂ : b ≤ a+c) (h₃ : c ≤ a+b)
    (he : cosh d * cosh (c/2) = (cosh a + cosh b)/2) :
    d^2 ≤ (a^2 + b^2)/2 - c^2/4 := by
  let s := (a^2 + b^2)/2
  have hl : ((a-b)/2)^2 ≤ (c/2)^2 := by
    rw [← sq_abs ((a-b)/2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
  have e : s - ((a-b)/2)^2 = ((a+b)/2)^2 := by unfold s; ring
  have hr : (c/2)^2 ≤ s - ((a-b)/2)^2 := by
    rw [e]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hp := pairCosh_le (sq_nonneg _) hl hr
  unfold pairCosh at hp
  rw [e, sqrt_sq_eq_abs, cosh_abs, sqrt_sq (by linarith : 0 ≤ (a+b)/2),
    sqrt_sq (by linarith : 0 ≤ c/2)] at hp
  have hleft : cosh ((a-b)/2) * cosh ((a+b)/2) = (cosh a + cosh b)/2 := by
    have e₁ : (a+b)/2 + (a-b)/2 = a := by ring
    have e₂ : (a+b)/2 - (a-b)/2 = b := by ring
    have p := cosh_add ((a+b)/2) ((a-b)/2)
    have q := cosh_sub ((a+b)/2) ((a-b)/2)
    rw [e₁] at p
    rw [e₂] at q
    linarith
  rw [hleft, ← he, mul_comm (cosh d), mul_le_mul_iff_right₀ (cosh_pos _),
    cosh_le_cosh, abs_of_nonneg hd, abs_of_nonneg (sqrt_nonneg _)] at hp
  have hsq := pow_le_pow_left₀ hd hp 2
  rw [sq_sqrt (show 0 ≤ s-(c/2)^2 by linarith [sq_nonneg ((a-b)/2)])] at hsq
  unfold s at hsq
  linarith

end PhysicalMemory
