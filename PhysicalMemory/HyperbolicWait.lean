module

public import PhysicalMemory.HyperbolicWaitLimit
public import PhysicalMemory.HyperbolicWaitPlane
public import PhysicalMemory.HyperbolicWaitPtolemy
public import PhysicalMemory.HyperbolicWaitSquare

/-!
# Sharp waits in the hyperbolic plane

The two diagonal bounds in the six-read experiment of `notes/SPACES.md`
give the gap of a hyperbolic square as the exact cutoff. With no size
bound the cutoff is twice the natural logarithm of two.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Filter
open scoped UpperHalfPlane

variable {D h : ℝ}

/-- Both diagonal lengths are at most D. All placements are free. -/
theorem bounded_hyperbolic_iff (hD : 0 ≤ D) (hh : 0 ≤ h) :
    Bounded ℍ D h ↔ h < 2*D - 4*arsinh (sinh (D/2) / √2) :=
  ⟨bounded_lt_of_extended_sinh_ptolemy extended_sinh_ptolemy_hyperbolic hh,
    hyperbolic_square hD hh⟩

/-- Even with arbitrarily large apparatus, the wait threshold must be
strictly below 2 log 2. Every smaller nonnegative threshold works. -/
theorem timed_hyperbolic_iff (hh : 0 ≤ h) :
    (∃ E : Execution program (Delays.metric ℍ).world, E.issue 2 + h < E.issue 3 ∧ E.Produces values) ↔
    h < 2*log 2 := by
  constructor
  · rintro ⟨E, hw, hr⟩
    let D := max (dist (α := ℍ) (E.line 0) (E.line 1)) (dist (α := ℍ) (E.line 2) (E.regLine 0))
    have he : Bounded ℍ D h := ⟨E, le_max_left _ _, le_max_right _ _, hw, hr⟩
    have hD : 0 ≤ D := le_trans dist_nonneg (le_max_left _ _)
    exact ((bounded_hyperbolic_iff hD hh).1 he).trans (hyperbolic_lt_log_two D)
  · intro ht
    obtain ⟨D, hD, hd⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hyperbolic_tendsto.eventually (lt_mem_nhds ht))).exists
    obtain ⟨E, _, _, hw, hr⟩ := (bounded_hyperbolic_iff hD hh).2 hd
    exact ⟨E, hw, hr⟩

theorem hyperbolic_gap_iff (hh : 0 ≤ h) : FourPointGap ℍ h ↔ h < 2*log 2 :=
  (timed_iff hh).symm.trans (timed_hyperbolic_iff hh)

variable {R : Set.Ioi (0 : ℝ)}

private theorem scaled_cutoff (D : ℝ) (R : Set.Ioi (0 : ℝ)) :
    (2*(D/R) - 4*arsinh (sinh (D/R/2) / √2)) * R =
      2*D - 4*R*arsinh (sinh (D/(2*R)) / √2) := by
  rw [show D/(R : ℝ)/2 = D/(2*R) by ring, sub_mul, mul_assoc (2:ℝ),
    div_mul_cancel₀ D R.2.ne']
  ring

/-- The cutoff in the curvature −1/R² model with radius R. -/
theorem bounded_hyperbolic_scaled_iff (hD : 0 ≤ D) (hh : 0 ≤ h) :
    Bounded (HyperbolicPlane R) D h ↔ h < 2*D - 4*R*arsinh (sinh (D/(2*R)) / √2) := by
  rw [bounded_hyperbolic_scale hh,
    bounded_hyperbolic_iff (div_nonneg hD R.2.le) (div_nonneg hh R.2.le),
    div_lt_iff₀ R.2, scaled_cutoff]

theorem timed_hyperbolic_scaled_iff (hh : 0 ≤ h) :
    (∃ E : Execution program (Delays.metric (HyperbolicPlane R)).world,
      E.issue 2 + h < E.issue 3 ∧ E.Produces values) ↔ h < 2*R*log 2 := by
  rw [timed_iff hh, hyperbolic_gap_scale, hyperbolic_gap_iff (div_nonneg hh R.2.le),
    div_lt_iff₀ R.2, mul_right_comm]

theorem hyperbolic_scaled_tendsto (R : Set.Ioi (0 : ℝ)) :
    Tendsto (fun D : ℝ => 2*D - 4*R*arsinh (sinh (D/(2*R)) / √2)) atTop (nhds (2*R*log 2)) := by
  have ht : Tendsto (fun D : ℝ => D/R) atTop atTop := tendsto_id.atTop_div_const R.2
  have hs := (hyperbolic_tendsto.comp ht).mul_const (R : ℝ)
  simpa only [Function.comp_def, scaled_cutoff, mul_right_comm (2:ℝ) (log 2)] using hs

end PhysicalMemory.FourPoint
