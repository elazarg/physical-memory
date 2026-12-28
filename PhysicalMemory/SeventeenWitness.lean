module

public import PhysicalMemory.SeventeenProgram
public import PhysicalMemory.Sphere
public import PhysicalMemory.IntegerSchedule

/-!
# An exact placement of the seventeen operations on every round sphere

The thread B and register y are antipodal. Register x sits at A. All the
thread-to-register distances except Cx are integer multiples of 15 degrees.
For Cx even the bounds of 90 and 150 degrees suffice. This lets a single
schedule work for every radius, with one degree of arc as the time unit.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

open Real

private theorem placement (R : Set.Ioi (0 : ℝ)) :
    ∃ (A B C y z : RoundSphere R) (d : ℝ), 0 < d ∧
      dist A y = 120*d ∧ dist A z = 150*d ∧ dist B A = 60*d ∧
      dist B y = 180*d ∧ dist B z = 90*d ∧
      90*d ≤ dist C A ∧ dist C A ≤ 150*d ∧ dist C y = 60*d ∧ dist C z = 45*d := by
  have unit (v : EuclideanSpace ℝ (Fin 3)) (h : inner ℝ v v = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  let A : RoundSphere R := ⟨!₂[√3/2, 0, 1/2], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])⟩
  let B : RoundSphere R := ⟨!₂[0, 0, 1], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp)⟩
  let C : RoundSphere R := ⟨!₂[-(√2/2), 1/2, -(1/2)], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])⟩
  let y : RoundSphere R := ⟨!₂[0, 0, -1], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp)⟩
  let z : RoundSphere R := ⟨!₂[-1, 0, 0], unit _ (by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp)⟩
  have h₃ : arccos (2⁻¹) = π/3 := by
    rw [← one_div, ← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  have h₄ : arccos (√2/2) = π/4 := by
    rw [← cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]
  have h₆ : arccos (√3/2) = π/6 := by
    rw [← cos_pi_div_six, arccos_cos (by positivity) (by linarith [pi_pos])]
  have hca : inner ℝ C.1 A.1 = -(√2/2)*(√3/2) - 1/4 := by
    simp [C, A, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hR : 0 < (R : ℝ) := R.2
  refine ⟨A, B, C, y, z, R * π / 180, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RoundSphere.dist_eq]
    simp [A, y, PiLp.inner_apply, Fin.sum_univ_three,
      arccos_neg, h₃]
    ring
  · rw [RoundSphere.dist_eq]
    simp [A, z, PiLp.inner_apply, Fin.sum_univ_three,
      arccos_neg, h₆]
    ring
  · rw [RoundSphere.dist_eq]
    simp [A, B, PiLp.inner_apply, Fin.sum_univ_three, h₃]
    ring
  · rw [RoundSphere.dist_eq]
    simp [B, y, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  · rw [RoundSphere.dist_eq]
    simp [B, z, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  · have h := arccos_le_arccos (show inner ℝ C.1 A.1 ≤ 0 by
      rw [hca, neg_mul]; linarith [show 0 < √2/2*(√3/2) by positivity])
    rw [arccos_zero] at h
    rw [RoundSphere.dist_eq]
    linarith [mul_le_mul_of_nonneg_left h hR.le]
  · have h₂ : √2 ≤ 17/12 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hs : 12/7 ≤ √3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have h := arccos_le_arccos (show -(√3/2) ≤ inner ℝ C.1 A.1 by
      rw [hca, neg_mul]; linarith [mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg 3)])
    rw [arccos_neg, h₆] at h
    rw [RoundSphere.dist_eq]
    linarith [mul_le_mul_of_nonneg_left h hR.le]
  · rw [RoundSphere.dist_eq]
    simp [C, y, PiLp.inner_apply, Fin.sum_univ_three, h₃]
    ring
  · rw [RoundSphere.dist_eq]
    simp [C, z, PiLp.inner_apply, Fin.sum_univ_three, h₄]
    ring

private def lo : Fin 3 → Fin 3 → ℕ := ![![0,120,150], ![60,180,90], ![90,60,45]]
private def hi : Fin 3 → Fin 3 → ℕ := ![![0,120,150], ![60,180,90], ![150,60,45]]

private def times : Fin 17 → ℕ :=
  ![0,2,128,130,244,246, 10,64,66,192,295,297, 53,62,154,156,158]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
private theorem valid : IntegerSchedule.Valid program lo hi times values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

/-- The read values are possible at rest on the round two-sphere of every positive radius. -/
theorem possible_sphere (R : Set.Ioi (0 : ℝ)) :
    Possible (World.rest (RoundSphere R)) program values := by
  obtain ⟨A, B, C, y, z, d, hd, ay, az, ba, by', bz, ca, ca', cy, cz⟩ := placement R
  refine IntegerSchedule.possible program lo hi times values valid ![A,B,C] ![A,y,z] hd ?_
  intro i r
  fin_cases i <;> fin_cases r <;>
    norm_num [lo, hi, ay, az, ba, by', bz, ca, ca', cy, cz]

end PhysicalMemory.Seventeen
