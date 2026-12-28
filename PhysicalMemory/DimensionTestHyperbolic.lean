module

public import PhysicalMemory.DimensionTest
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# From hyperbolic events to events in the plane

Map the upper half-plane onto the future unit hyperboloid. Multiply the
three coordinates by the exponential of the event time. The squared
interval of the images has the sign of the difference between the
hyperbolic cosines of the elapsed time and the distance.
-/

@[expose] public section

namespace PhysicalMemory.DimensionTest

open Real
open scoped UpperHalfPlane

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def clock (s : ℝ) (z : ℍ) : ℝ :=
  exp s * ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im))

private noncomputable def place (s : ℝ) (z : ℍ) : Plane :=
  !₂[exp s * z.re / z.im, exp s * ((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im))]

private theorem clock_eq (s : ℝ) (z : ℍ) :
    clock s z = exp s * cosh (dist z (⟨⟨0,1⟩, one_pos⟩ : ℍ)) := by
  rw [UpperHalfPlane.cosh_dist']
  change _ = exp s * (((z.re - 0) ^ 2 + z.im ^ 2 + 1 ^ 2) / (2 * z.im * 1))
  simp [clock]

private theorem clock_increases {s t : ℝ} {z w : ℍ} (h : dist z w < t - s) :
    clock s z < clock t w := by
  let o : ℍ := ⟨⟨0,1⟩, one_pos⟩
  have h₀ := (dist_triangle z w o).trans_lt (add_lt_add_left h (dist w o))
  have h₁ : cosh (dist z o) < cosh ((t - s) + dist w o) :=
    cosh_strictMonoOn dist_nonneg (dist_nonneg.trans h₀.le) h₀
  have h₂ : cosh ((t - s) + dist w o) ≤ exp (t - s) * cosh (dist w o) := by
    rw [cosh_eq, cosh_eq, exp_add, neg_add, exp_add]
    linarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (show -(t - s) ≤ t - s by linarith [dist_nonneg (x := z) (y := w)])) (exp_pos (-dist w o)).le]
  rw [clock_eq, clock_eq]
  refine (mul_lt_mul_of_pos_left (h₁.trans_le h₂) (exp_pos s)).trans_eq ?_
  rw [← mul_assoc, ← exp_add, add_sub_cancel]

private theorem interval (s t : ℝ) (z w : ℍ) :
    (clock t w - clock s z)^2 - dist (place s z) (place t w)^2 =
    2 * exp s * exp t * (cosh (t - s) - cosh (dist z w)) := by
  have he : 2 * exp s * exp t * cosh (t - s) = exp t ^ 2 + exp s ^ 2 := by
    rw [cosh_eq, neg_sub, exp_sub, exp_sub]
    field_simp
  rw [mul_sub, he, UpperHalfPlane.cosh_dist', EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [place, clock, Real.dist_eq]
  field_simp
  ring

/-- Every order of events over the hyperbolic plane occurs over the Euclidean plane. -/
theorem hyperbolic_to_plane {E : Type} {r : E → E → Prop} (h : OccursOver ℍ r) :
    OccursOver (EuclideanSpace ℝ (Fin 2)) r := by
  obtain ⟨t, x, earlier, apart⟩ := h
  refine ⟨fun i => clock (t i) (x i), fun i => place (t i) (x i), ?_, ?_⟩
  · intro i j hij
    have he := earlier i j hij
    have ht := clock_increases he
    apply (sq_lt_sq₀ dist_nonneg (sub_nonneg.mpr ht.le)).1
    apply sub_pos.mp
    rw [interval]
    apply mul_pos (by positivity)
    apply sub_pos.mpr
    rw [cosh_lt_cosh, abs_of_nonneg dist_nonneg]
    exact he.trans_le (le_abs_self _)
  · intro i j hij hn hm
    have ha := apart i j hij hn hm
    apply (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).1
    rw [sq_abs]
    apply sub_neg.mp
    rw [interval]
    apply mul_neg_of_pos_of_neg (by positivity)
    apply sub_neg.mpr
    rwa [cosh_lt_cosh, abs_of_nonneg dist_nonneg]

/-- No placement in the hyperbolic plane gives the prescribed reads,
even if threads and registers all move independently. -/
theorem not_moving_hyperbolic : ¬ Possible (World.moving ℍ) program values :=
  fun h => not_occursOver_euclidean two_pos (hyperbolic_to_plane (occursOver_of_possible h))

theorem not_rest_hyperbolic : ¬ Possible (World.rest ℍ) program values :=
  fun h => not_moving_hyperbolic h.moving_of_rest

end PhysicalMemory.DimensionTest
