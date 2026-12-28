module

public import PhysicalMemory.HyperbolicMedian
public import PhysicalMemory.MidpointComparison
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Squared-distance comparison in the hyperbolic upper half-plane

For two points, choose the real part of the midpoint by weighting each
real part by the reciprocal of its height. Its height is the harmonic
mean of the heights times the hyperbolic cosine of half the distance.
The resulting median identity holds for every third point at once.
-/

@[expose] public section

namespace PhysicalMemory

open Real
open scoped UpperHalfPlane

private theorem half_square (a c : ℍ) :
    4 * a.im * c.im * cosh (dist a c / 2)^2 = (a.re - c.re)^2 + (a.im + c.im)^2 := by
  have h := cosh_two_mul (dist a c / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, UpperHalfPlane.cosh_dist', sinh_sq] at h
  field_simp at h
  linarith only [h]

private noncomputable def middle (a c : ℍ) : ℍ :=
  ⟨⟨(a.re * c.im + c.re * a.im) / (a.im + c.im),
    2 * a.im * c.im * cosh (dist a c / 2) / (a.im + c.im)⟩, by positivity⟩

private theorem median (a c u : ℍ) :
    cosh (dist (middle a c) u) * cosh (dist a c / 2) =
    (cosh (dist a u) + cosh (dist c u)) / 2 := by
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
  simp only [middle, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]
  field_simp
  linear_combination (a.im * c.im) * half_square a c

/-- The squared-distance inequality at the midpoint, including coincident
endpoints, with the same midpoint for every third point. -/
theorem hyperbolic_midpoint : ∀ a c : ℍ, ∃ m : ℍ, ∀ u : ℍ,
    dist m u ^ 2 ≤ (dist a u ^ 2 + dist c u ^ 2)/2 - dist a c ^ 2/4 := by
  intro a c
  refine ⟨middle a c, fun u => ?_⟩
  exact median_sq dist_nonneg dist_nonneg dist_nonneg dist_nonneg
    (by rw [add_comm]; exact dist_triangle a c u)
    (by rw [add_comm]; exact dist_triangle_left c u a) (dist_triangle_right a c u)
    (median a c u)

/-- The upper half-plane with its intrinsic metric satisfies the
comparison for every fraction of the segment. -/
theorem hyperbolic_comparison : CATZeroComparison ℍ :=
  catZeroComparison_of_midpoint hyperbolic_midpoint

theorem hyperbolic_quadrilateral : Quadrilateral ℍ :=
  hyperbolic_comparison.quadrilateral

end PhysicalMemory
