module

public import PhysicalMemory.Sphere

/-!
# A square on the round sphere

Place the four corners at equal angular distance from the north pole along
four meridians a quarter turn apart. This gives the equality case of the
spherical wait bound in `notes/SPACES.md`, including both endpoint sizes.
-/

@[expose] public section

namespace PhysicalMemory.RoundSphere

open Real

private theorem side_angle {d : ℝ} (hd : 0 ≤ d) (hπ : 2 * d ≤ π) :
    arccos (cos d ^ 2) = 2 * arcsin (sin d / √2) := by
  have h₀ : 0 ≤ sin d / √2 :=
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi hd (by linarith)) (sqrt_nonneg _)
  have h₁ : sin d / √2 ≤ 1 :=
    (div_le_one (by positivity)).2 ((sin_le_one d).trans one_lt_sqrt_two.le)
  have hcos : cos (2 * arcsin (sin d / √2)) = cos d ^ 2 := by
    rw [cos_two_mul_eq_one_sub, sin_arcsin (by linarith) h₁, div_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [sin_sq_add_cos_sq d]
  rw [← hcos, arccos_cos (by linarith [arcsin_nonneg.mpr h₀])
    (by linarith [arcsin_le_pi_div_two (sin d / √2)])]

/-- Opposite pairs have prescribed distance `D`, and all four sides have
the same length, computed from the angular radius `D / (2 * R)`. -/
theorem square {R : Set.Ioi (0 : ℝ)} {D : ℝ} (hD : 0 ≤ D) (hπ : D ≤ π * (R : ℝ)) :
    ∃ A B C x : RoundSphere R, dist A B = D ∧ dist C x = D ∧
      ∀ P ∈ ({A, B} : Set (RoundSphere R)), ∀ Q ∈ ({C, x} : Set (RoundSphere R)),
        dist P Q = 2 * (R : ℝ) * arcsin (sin (D / (2 * (R : ℝ))) / √2) := by
  let d := D / (2 * (R : ℝ))
  have hR : 0 < (R : ℝ) := R.2
  have hd : 0 ≤ d := by unfold d; positivity
  have hdiam : (R : ℝ) * (2 * d) = D := by unfold d; field_simp
  have hbound : 2 * d ≤ π := by
    apply le_of_mul_le_mul_left _ hR
    rw [hdiam, mul_comm]
    exact hπ
  have dot (a b c e : ℝ) : inner ℝ (!₂[a, b, cos d] : EuclideanSpace ℝ (Fin 3))
      !₂[c, e, cos d] = a*c + b*e + cos d ^ 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  let corner (a b : ℝ) (h : a^2 + b^2 = sin d ^ 2) : RoundSphere R :=
    ⟨!₂[a, b, cos d], by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      rw [← real_inner_self_eq_norm_sq, dot, ← sq, ← sq, h, sin_sq_add_cos_sq]⟩
  let A := corner (sin d) 0 (by ring)
  let B := corner (-sin d) 0 (by ring)
  let C := corner 0 (sin d) (by ring)
  let x := corner 0 (-sin d) (by ring)
  have diagonal (P Q : RoundSphere R) (h : inner ℝ P.1 Q.1 = cos d ^ 2 - sin d ^ 2) :
      dist P Q = D := by
    rw [dist_eq, h, ← cos_two_mul', arccos_cos (by positivity) hbound, hdiam]
  refine ⟨A, B, C, x, diagonal A B ?_, diagonal C x ?_, ?_⟩
  · simp only [A, B, corner, dot]
    ring
  · simp only [C, x, corner, dot]
    ring
  · intro P hP Q hQ
    have h : inner ℝ P.1 Q.1 = cos d ^ 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ
      rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;>
        simp [A, B, C, x, corner, dot]
    rw [dist_eq, h, side_angle hd hbound]
    unfold d
    ring

end PhysicalMemory.RoundSphere
