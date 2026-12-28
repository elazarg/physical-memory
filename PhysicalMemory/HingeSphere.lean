module

public import PhysicalMemory.BendWeighted
public import PhysicalMemory.HingeCosine
public import PhysicalMemory.Sphere

/-!
# Hinge comparison on a round sphere

At each centre choose unit directions in the tangent plane, using an
arbitrary such direction at the centre and its antipode. Multiplying by
arc length gives vectors preserving radii and bounding all side lengths.
-/

@[expose] public section

namespace PhysicalMemory.Bend

open InnerProductGeometry Real NormedSpace
open scoped RealInnerProductSpace

variable {R : Set.Ioi (0 : ℝ)}

private theorem direction (x o : RoundSphere R) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ⟪o.1, u⟫ = 0 ∧
      sin (angle x.1 o.1) • u = x.1 - cos (angle x.1 o.1) • o.1 := by
  let z := x.1 - cos (angle x.1 o.1) • o.1
  have hcos := inner_eq_cos_angle_of_norm_eq_one x.2 o.2
  have hz : ⟪o.1, z⟫ = 0 := by
    dsimp only [z]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      o.2, real_inner_comm x.1 o.1, hcos]
    ring
  have hn : ‖z‖ = sin (angle x.1 o.1) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _)).mp
    dsimp only [z]
    rw [norm_sub_sq_real, real_inner_smul_right, hcos, norm_smul, Real.norm_eq_abs,
      x.2, o.2, mul_one, sq_abs, sin_sq]
    ring
  by_cases h : z = 0
  · have hd : (ℝ ∙ o.1)ᗮ ≠ ⊥ := by
      intro he
      have hr := (ℝ ∙ o.1).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton o.ne_zero, he, finrank_bot, finrank_euclideanSpace_fin] at hr
      norm_num at hr
    obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
    refine ⟨NormedSpace.normalize v, norm_normalize hv', ?_, ?_⟩
    · rw [NormedSpace.normalize, real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv, mul_zero]
    · change _ = z
      rw [← hn, h, norm_zero, zero_smul]
  refine ⟨NormedSpace.normalize z, norm_normalize h, ?_, ?_⟩
  · rw [NormedSpace.normalize, real_inner_smul_right, hz, mul_zero]
  · rw [← hn, norm_smul_normalize]

/-- A simultaneous hinge comparison based at o, including antipodal points. -/
theorem sphere_hinges (o : RoundSphere R) :
    ∃ f : RoundSphere R → EuclideanSpace ℝ (Fin 3),
      (∀ x, ⟪o.1, f x⟫ = 0) ∧ (∀ x, ‖f x‖ = dist x o) ∧
      ∀ x y, dist x y ≤ ‖f x - f y‖ := by
  choose u hu ho hz using fun x => direction x o
  let f (x : RoundSphere R) := dist x o • u x
  have hf (x) : ‖f x‖ = dist x o := by
    dsimp only [f]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  refine ⟨f, fun x => ?_, hf, ?_⟩
  · change ⟪o.1, dist x o • u x⟫ = 0
    rw [real_inner_smul_right, ho, mul_zero]
  intro x y
  let a := angle x.1 o.1
  let b := angle y.1 o.1
  have hcos : ⟪x.1, y.1⟫ = cos a * cos b + sin a * sin b * ⟪u x, u y⟫ := by
    have h := congrArg₂ (inner ℝ) (hz x) (hz y)
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, o.2, real_inner_comm y.1 o.1,
      inner_eq_cos_angle_of_norm_eq_one x.2 o.2, inner_eq_cos_angle_of_norm_eq_one y.2 o.2] at h
    dsimp only [a, b]
    linarith only [h]
  have ht : |⟪u x, u y⟫| ≤ 1 := by
    simpa only [hu, one_mul] using abs_real_inner_le_norm (u x) (u y)
  apply (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [RoundSphere.dist_eq, hcos, mul_pow, norm_sub_sq_real, hf, hf]
  refine (mul_le_mul_of_nonneg_left (hinge_cosine a b ht) (sq_nonneg (R : ℝ))).trans_eq ?_
  change _ = ((R : ℝ) * a)^2 - 2 * ⟪((R : ℝ) * a) • u x, ((R : ℝ) * b) • u y⟫ +
    ((R : ℝ) * b)^2
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The weighted obstruction holds on every round sphere. -/
theorem weighted_sphere (R : Set.Ioi (0 : ℝ)) : Weighted (RoundSphere R) := by
  apply weighted_of_hinges (V := EuclideanSpace ℝ (Fin 3))
  intro A B C o
  obtain ⟨f, -, hn, hd⟩ := sphere_hinges o
  exact ⟨f A, f B, f C, hn A, hn B, hn C, hd A B, hd B C, (dist_comm C A).trans_le (hd A C)⟩

end PhysicalMemory.Bend
