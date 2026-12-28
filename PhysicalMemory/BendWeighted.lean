module

public import PhysicalMemory.BendProgram
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The weighted obstruction for the 55-operation bend

The weights of A, B and C are 4, 1 and 4. In a real inner product space
the difference between the two sides of the bound is the squared norm
of the weighted sum of the radius vectors. A hinge comparison keeps the
radii fixed and can shorten each side, preserving the bound.
-/

@[expose] public section

namespace PhysicalMemory.Bend

variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squaring the three strict comparisons and adding with weights 4, 1, 4
violates the bound. -/
theorem obstruction (h : Weighted X) (o A B C : X) : ¬ Conditions o A B C := by
  rintro ⟨hAB, hBC, hCA⟩
  have ab := (sq_lt_sq₀ (by positivity) (by positivity)).2 hAB
  have bc := (sq_lt_sq₀ (by positivity) (by positivity)).2 hBC
  have ca := (sq_lt_sq₀ (by positivity) (by positivity)).2 hCA
  linarith only [ab, bc, ca, h o A B C]

/-- The weighted variance identity, including the error term that
vanishes on the line at signed positions 1, 4, −2. -/
theorem weighted_variance (a b c : V) :
    4 * ‖a-b‖^2 + 4 * ‖b-c‖^2 + 16 * ‖a-c‖^2 +
      ‖(4:ℝ) • a + b + (4:ℝ) • c‖^2 = 9 * (4 * ‖a‖^2 + ‖b‖^2 + 4 * ‖c‖^2) := by
  norm_num [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul]
  ring

/-- A single triple of comparison vectors suffices for each choice of
centre and three points. -/
theorem weighted_of_hinges
    (compare : ∀ A B C o : X, ∃ a b c : V,
      ‖a‖ = dist A o ∧ ‖b‖ = dist B o ∧ ‖c‖ = dist C o ∧
      dist A B ≤ ‖a-b‖ ∧ dist B C ≤ ‖b-c‖ ∧ dist C A ≤ ‖a-c‖) : Weighted X := by
  intro o A B C
  obtain ⟨a, b, c, ha, hb, hc, hAB, hBC, hCA⟩ := compare A B C o
  rw [← ha, ← hb, ← hc, ← weighted_variance]
  have ab := (sq_le_sq₀ dist_nonneg (norm_nonneg _)).2 hAB
  have bc := (sq_le_sq₀ dist_nonneg (norm_nonneg _)).2 hBC
  have ca := (sq_le_sq₀ dist_nonneg (norm_nonneg _)).2 hCA
  linarith only [ab, bc, ca, sq_nonneg ‖(4:ℝ) • a + b + (4:ℝ) • c‖]

/-- Every real inner product space satisfies the bound in every dimension. -/
theorem weighted_inner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Weighted V := by
  apply weighted_of_hinges (V := V)
  intro A B C o
  refine ⟨A-o, B-o, C-o, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sub_sub_sub_cancel_right, dist_eq_norm, norm_sub_rev C A, le_refl]

end PhysicalMemory.Bend
