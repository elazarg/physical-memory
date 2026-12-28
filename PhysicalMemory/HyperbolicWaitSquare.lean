module

public import PhysicalMemory.BoundedWait
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# A square realizing the hyperbolic wait

Take the endpoints at distances D/2 on the vertical line and on the
unit semicircle through i. The pairing sums across these two diagonals
are both twice the side length, as in `notes/SPACES.md`.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real
open scoped UpperHalfPlane

private noncomputable def vertical (t : ℝ) : ℍ := ⟨⟨0, exp t⟩, exp_pos t⟩
private noncomputable def arc (t : ℝ) : ℍ :=
  ⟨⟨sinh t / cosh t, 1 / cosh t⟩, one_div_pos.mpr (cosh_pos t)⟩

private theorem vertical_diameter (t : ℝ) (ht : 0 ≤ t) :
    dist (vertical t) (vertical (-t)) = 2*t := by
  rw [UpperHalfPlane.dist_of_re_eq (by rfl), Real.dist_eq]
  change |log (exp t) - log (exp (-t))| = _
  rw [log_exp, log_exp, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]

private theorem arc_diameter (t : ℝ) (ht : 0 ≤ t) :
    dist (arc t) (arc (-t)) = 2*t := by
  apply cosh_strictMonoOn.injOn (show 0 ≤ _ from dist_nonneg) (show 0 ≤ 2*t by positivity)
  rw [UpperHalfPlane.cosh_dist', cosh_two_mul, cosh_sq]
  change ((sinh t / cosh t - sinh (-t) / cosh (-t))^2 + (1 / cosh t)^2 + (1 / cosh (-t))^2) /
    (2 * (1 / cosh t) * (1 / cosh (-t))) = _
  rw [sinh_neg, cosh_neg]
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  field_simp
  ring

private theorem cross (t u : ℝ) :
    cosh (dist (vertical t) (arc u)) = cosh t * cosh u := by
  rw [UpperHalfPlane.cosh_dist', cosh_eq t, exp_neg]
  change ((0 - sinh u / cosh u)^2 + exp t ^ 2 + (1 / cosh u)^2) /
    (2 * exp t * (1 / cosh u)) = _
  have hc : cosh u ≠ 0 := (cosh_pos u).ne'
  have ht : exp t ≠ 0 := (exp_pos t).ne'
  field_simp
  rw [zero_mul, zero_sub, neg_sq, sinh_sq]
  ring

private theorem side {r : ℝ} (hr : 0 ≤ r) (t u : ℝ)
    (ht : cosh t = cosh r) (hu : cosh u = cosh r) :
    dist (vertical t) (arc u) = 2 * arsinh (sinh r / √2) := by
  have h : 0 ≤ arsinh (sinh r / √2) :=
    arsinh_nonneg_iff.mpr (div_nonneg (sinh_nonneg_iff.mpr hr) (sqrt_nonneg _))
  apply cosh_strictMonoOn.injOn (show 0 ≤ _ from dist_nonneg) (mul_nonneg zero_le_two h)
  rw [cross, ht, hu, ← sq, cosh_sq, cosh_two_mul, cosh_sq, sinh_arsinh, div_pow,
    sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- The square with diagonals of length D realizes every
nonnegative wait strictly below the hyperbolic cutoff. -/
theorem hyperbolic_square {D h : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h)
    (ht : h < 2*D - 4*arsinh (sinh (D/2) / √2)) : Bounded ℍ D h := by
  let r := D/2
  have hr : 0 ≤ r := by unfold r; positivity
  refine (bounded_iff hh).2 ⟨vertical r, vertical (-r), arc r, arc (-r), ?_⟩
  rw [vertical_diameter r hr, arc_diameter r hr, side hr r r rfl rfl,
    side hr (-r) (-r) (cosh_neg r) (cosh_neg r), side hr r (-r) rfl (cosh_neg r),
    side hr (-r) r (cosh_neg r) rfl]
  unfold r
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end PhysicalMemory.FourPoint
