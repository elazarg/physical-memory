module

public import PhysicalMemory.BoundedWait
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Changing the hyperbolic length scale

Multiplying the upper half-plane metric by a positive radius R scales
both the diagonal bounds and the observed pause by the same factor.
-/

@[expose] public section

namespace PhysicalMemory

open scoped UpperHalfPlane

/-- The hyperbolic plane with distances measured at radius R. -/
structure HyperbolicPlane (R : Set.Ioi (0 : ℝ)) where
  point : ℍ

variable {R : Set.Ioi (0 : ℝ)}

instance : Nonempty (HyperbolicPlane R) := ⟨⟨default⟩⟩

noncomputable instance : MetricSpace (HyperbolicPlane R) where
  dist a b := (R : ℝ) * dist a.point b.point
  dist_self a := by rw [dist_self, mul_zero]
  dist_comm a b := by rw [dist_comm]
  dist_triangle a b c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) R.2.le
  eq_of_dist_eq_zero {a b} h := by
    have e := dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left R.2.ne')
    cases a; cases b
    exact congrArg HyperbolicPlane.mk e

theorem HyperbolicPlane.dist_eq (a b : HyperbolicPlane R) :
    dist a b = (R : ℝ) * dist a.point b.point := rfl

private theorem HyperbolicPlane.exists (P : HyperbolicPlane R → Prop) :
    (∃ a, P a) ↔ ∃ z, P ⟨z⟩ := by
  exact ⟨fun ⟨a, ha⟩ => ⟨a.point, ha⟩, fun ⟨z, hz⟩ => ⟨⟨z⟩, hz⟩⟩

namespace FourPoint

variable {D h : ℝ}

private theorem scale_lt (R : Set.Ioi (0 : ℝ)) (a b c d : ℝ) :
    R*a + R*b + h < R*c + R*d ↔ a + b + h/R < c + d := by
  conv => rhs; rw [← mul_lt_mul_iff_right₀ R.2, mul_add, mul_add,
    mul_div_cancel₀ _ R.2.ne', mul_add]

theorem bounded_hyperbolic_scale (hh : 0 ≤ h) :
    Bounded (HyperbolicPlane R) D h ↔ Bounded ℍ (D/R) (h/R) := by
  rw [bounded_iff hh, bounded_iff (div_nonneg hh R.2.le)]
  simp only [HyperbolicPlane.exists, HyperbolicPlane.dist_eq, scale_lt, le_div_iff₀ R.2]
  simp only [mul_comm (R : ℝ)]

theorem hyperbolic_gap_scale :
    FourPointGap (HyperbolicPlane R) h ↔ FourPointGap ℍ (h/R) := by
  simp only [FourPointGap, HyperbolicPlane.exists, HyperbolicPlane.dist_eq, scale_lt]

end FourPoint

end PhysicalMemory
