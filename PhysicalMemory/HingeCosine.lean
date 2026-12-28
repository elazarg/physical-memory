module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The scalar inequality for a spherical hinge

The squared central angle is convex as a function of its cosine.
The spherical cosine formula is affine in the cosine of the included
angle, so we can interpolate between aligned and opposed directions.
-/

@[expose] public section

namespace PhysicalMemory.Bend

open Set Real

/-- Concavity of sine makes the ratio of angle to sine increasing. -/
private theorem angle_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) :
    x / sin x ≤ y / sin y := by
  have hy' := hx.trans_le hxy
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ ⟨hy'.le, hy.le⟩
    (sub_nonneg.2 ((div_le_one hy').2 hxy)) (div_nonneg hx.le hy'.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hy'.ne', sin_zero] at h
  rw [div_le_div_iff₀ (sin_pos_of_pos_of_lt_pi hx (hxy.trans_lt hy))
    (sin_pos_of_pos_of_lt_pi hy' hy)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hy'] at h
  exact h.trans_eq (mul_comm _ _)

private theorem convex_arccos_sq : ConvexOn ℝ (Icc (-1) 1) (fun x => arccos x ^ 2) := by
  have hd {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
      HasDerivAt (fun x => arccos x ^ 2) (-2 * (arccos x / sin (arccos x))) x := by
    convert (hasDerivAt_arccos hx.1.ne' hx.2.ne).pow 2 using 1
    rw [sin_arccos]
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (f := fun x => arccos x ^ 2)
    (continuous_arccos.pow 2).continuousOn
  · rw [interior_Icc]
    exact fun _ hx => (hd hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hd hx).deriv, (hd hy).deriv]
  exact mul_le_mul_of_nonpos_left (angle_ratio (arccos_pos.mpr hy.2)
    (arccos_le_arccos hxy) (arccos_lt_pi.mpr hx.1)) (by norm_num)

private theorem arccos_cos_sq (x : ℝ) : arccos (cos x) ^ 2 ≤ x ^ 2 := by
  rw [← cos_abs, ← sq_abs x]
  apply pow_le_pow_left₀ (arccos_nonneg _)
  rcases le_total |x| π with hx | hx
  · exact (arccos_cos (abs_nonneg _) hx).le
  · exact (arccos_le_pi _).trans hx

/-- A spherical side squared is at most its Euclidean comparison at the
same two radii and included angle. The parameter t is the angle's cosine. -/
theorem hinge_cosine (a b : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    arccos (cos a * cos b + sin a * sin b * t) ^ 2 ≤ a^2 + b^2 - 2*a*b*t := by
  have hp : 0 ≤ (1+t)/2 := by linarith [(abs_le.mp ht).1]
  have hm : 0 ≤ (1-t)/2 := by linarith [(abs_le.mp ht).2]
  have h := convex_arccos_sq.2 (abs_le.mp (abs_cos_le_one (a-b)))
    (abs_le.mp (abs_cos_le_one (a+b))) hp hm (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1+t)/2 * cos (a-b) + (1-t)/2 * cos (a+b) =
      cos a * cos b + sin a * sin b * t by rw [cos_sub, cos_add]; ring] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left (arccos_cos_sq _) hp)
    (mul_le_mul_of_nonneg_left (arccos_cos_sq _) hm)).trans_eq (by ring))

end PhysicalMemory.Bend
