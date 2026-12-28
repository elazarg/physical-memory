module

public import PhysicalMemory.Sphere
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Ptolemy's inequality for spherical chords

The points representing locations on a round sphere are unit vectors. Their
Euclidean distance is twice the sine of half the central angle.
-/

@[expose] public section

namespace PhysicalMemory.RoundSphere

open Real InnerProductGeometry

variable {R : Set.Ioi (0 : ℝ)}

/-- The chord on the unit sphere in terms of the arc length on the sphere of radius `R`. -/
theorem chord (A B : RoundSphere R) :
    dist A.1 B.1 = 2 * sin (dist A B / (2 * (R : ℝ))) := by
  have h : dist A B / (2 * (R : ℝ)) = angle A.1 B.1 / 2 := by
    change (R : ℝ) * angle A.1 B.1 / _ = _
    field_simp [R.2.ne']
  rw [h]
  have hs : 0 ≤ sin (angle A.1 B.1 / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angle_nonneg _ _) zero_le_two)
      (by linarith [angle_le_pi A.1 B.1, pi_pos])
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two hs)).mp
  rw [dist_eq_norm, norm_sub_sq_real, A.2, B.2, inner_eq_cos_angle_of_norm_eq_one A.2 B.2]
  have hc := cos_two_mul_eq_one_sub (angle A.1 B.1 / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc
  rw [hc]
  ring

/-- Ptolemy's inequality applied to the six chords of four spherical locations. -/
theorem ptolemy (A B C x : RoundSphere R) :
    sin (dist A B / (2 * (R : ℝ))) * sin (dist C x / (2 * (R : ℝ))) ≤
    sin (dist A C / (2 * (R : ℝ))) * sin (dist B x / (2 * (R : ℝ))) +
    sin (dist A x / (2 * (R : ℝ))) * sin (dist B C / (2 * (R : ℝ))) := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist A.1 C.1 B.1 x.1
  rw [dist_comm C.1 B.1, chord A B, chord C x, chord A C, chord B x, chord B C, chord A x] at h
  linarith

end PhysicalMemory.RoundSphere
