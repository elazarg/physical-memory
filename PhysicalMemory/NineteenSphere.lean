module

public import PhysicalMemory.NineteenWitness
public import PhysicalMemory.Sphere

/-!
# Nineteen operations on a round sphere

On the equator take the eighths 0, 3 and 5 as thread positions A, B and C.
Place x, y and z opposite B, C and A respectively. The resulting distances
are the ones used by the closed-loop test in `notes/MINIMAL.md`.
-/

@[expose] public section

namespace PhysicalMemory.Nineteen

open Real

/-- The nineteen read and write operations work at rest on the round
two-sphere of every positive radius, even with all six sites on one equator. -/
theorem possible_sphere (R : Set.Ioi (0 : ℝ)) :
    Possible (World.rest (RoundSphere R)) program values := by
  have unit (v : EuclideanSpace ℝ (Fin 3)) (h : inner ℝ v v = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  let A : RoundSphere R := ⟨!₂[1, 0, 0], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp)⟩
  let B : RoundSphere R := ⟨!₂[-(√2/2), √2/2, 0], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])⟩
  let C : RoundSphere R := ⟨!₂[-(√2/2), -(√2/2), 0], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])⟩
  let opp (p : RoundSphere R) : RoundSphere R := ⟨-p.1, by rw [norm_neg, p.2]⟩
  let d := (R : ℝ) * (π/4)
  have hd : 0 < d := mul_pos R.2 (by positivity)
  have opposite (p : RoundSphere R) : dist p (opp p) = 4*d := by
    rw [RoundSphere.dist_eq]
    change R * arccos (inner ℝ p.1 (-p.1)) = _
    rw [inner_neg_right, real_inner_self_eq_norm_sq, p.2, one_pow, arccos_neg_one]
    unfold d
    ring
  have swap (p q : RoundSphere R) : dist p (opp q) = dist q (opp p) := by
    rw [RoundSphere.dist_eq, RoundSphere.dist_eq]
    change R * arccos (inner ℝ p.1 (-q.1)) = R * arccos (inner ℝ q.1 (-p.1))
    rw [inner_neg_right, inner_neg_right, real_inner_comm]
  have h₄ : arccos (√2/2) = π/4 := by
    rw [← cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]
  have ab : dist A (opp B) = d := by
    rw [RoundSphere.dist_eq]
    simp [opp, A, B, PiLp.inner_apply, Fin.sum_univ_three, h₄, d]
  have ac : dist A (opp C) = d := by
    rw [RoundSphere.dist_eq]
    simp [opp, A, C, PiLp.inner_apply, Fin.sum_univ_three, h₄, d]
  have bc : dist B (opp C) = 2*d := by
    rw [RoundSphere.dist_eq]
    have h : inner ℝ B.1 (opp C).1 = 0 := by
      simp [opp, B, C, PiLp.inner_apply, Fin.sum_univ_three]
    rw [h, arccos_zero]
    unfold d
    ring
  obtain ⟨E, _, _, he⟩ := at_sites hd A B C (opp B) (opp C) (opp A)
    ab ac (opposite A) (opposite B) bc ((swap B A).trans ab)
    ((swap C B).trans bc) (opposite C) ((swap C A).trans ac)
  exact ⟨E, he⟩

end PhysicalMemory.Nineteen
