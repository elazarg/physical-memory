module

public import PhysicalMemory.DimensionTestProgram
public import PhysicalMemory.Sphere
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-!
# Thirty-five operations on the round sphere

A rational placement inspired by the directions in `checks/compact_check.py`.
Each writer sits at its register. All eleven directions have a common
denominator, so we can check the required angular bounds by comparing
integer dot products with Taylor polynomials for cosine. One tick is
the time needed to travel 1/100 of a radian on the sphere.
-/

@[expose] public section

namespace PhysicalMemory.DimensionTest

open Real

namespace SpherePlacement

private abbrev Point := Fin 3 → ℤ

private def direction : Fin 11 → Point :=
  ![![267,264,264], ![267,-264,-264], ![-267,264,-264], ![-267,-264,264],
    ![391,170,-170], ![-170,-170,-391], ![-391,170,170],
    ![0,0,459], ![0,459,0], ![0,-459,0], ![267,-264,264]]

private def dot (i j : Fin 11) : ℤ :=
  direction i 0 * direction j 0 + direction i 1 * direction j 1 +
    direction i 2 * direction j 2

private noncomputable def vec (i : Fin 11) : EuclideanSpace ℝ (Fin 3) :=
  (459 : ℝ)⁻¹ • (!₂[direction i 0, direction i 1, direction i 2] : EuclideanSpace ℝ (Fin 3))

private theorem vec_inner (i j : Fin 11) :
    inner ℝ (vec i) (vec j) = (dot i j : ℝ) / 459^2 := by
  unfold vec dot
  rw [real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

private noncomputable def place (R : Set.Ioi (0 : ℝ)) (i : Fin 11) : RoundSphere R :=
  ⟨vec i, by
    have h : ∀ j, dot j j = 459^2 := by decide +kernel
    have hu : inner ℝ (vec i) (vec i) = 1 := by rw [vec_inner, h]; norm_num
    rw [real_inner_self_eq_norm_sq] at hu
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hu⟩

/-- Taylor polynomials at n/100 radians, with the common denominator
10! times 100¹⁰. The degree-eight truncation is an upper bound and
the degree-ten truncation is a lower bound. -/
private def denominator : ℤ := 3628800 * 100^10

private def cosHi (n : ℤ) : ℤ :=
  denominator - 1814400 * 100^8 * n^2 + 151200 * 100^6 * n^4 -
    5040 * 100^4 * n^6 + 90 * 100^2 * n^8

private def cosLo (n : ℤ) : ℤ := cosHi n - n^10

private theorem cos_hi (n : ℕ) :
    cos (n/100) ≤ (cosHi n : ℝ) / denominator := by
  refine (cos_le_sum _ (n := 5) (by decide)).trans_eq ?_
  norm_num [Finset.sum_range_succ, cosHi, denominator]
  ring

private theorem cos_lo (n : ℕ) (hn : n ≠ 0) :
    (cosLo n : ℝ) / denominator ≤ cos (n/100) := by
  have hx : (n : ℝ)/100 ≠ 0 := by positivity
  refine le_of_eq_of_le ?_ (sum_lt_cos hx (n := 6) (by decide) (by decide)).le
  norm_num [Finset.sum_range_succ, cosLo, cosHi, denominator]
  ring

/-- We need lower bounds for only the four missed writes. -/
private def lower : Fin 11 → Fin 10 → ℕ
  | 4, 3 | 5, 0 | 6, 1 => 272
  | 10, 2 => 300
  | _, _ => 0

/-- A write has zero delay. Hits need the indicated upper bounds.
For every remaining pair the diameter bound π < 4 suffices. -/
private def upper (i : Fin 11) (r : Fin 10) : ℕ :=
  if i = r.castSucc then 0 else
  match i, r with
  | 4, 0 | 4, 1 | 5, 1 | 5, 2 | 6, 2 | 6, 3 => 108
  | 4, 5 | 5, 6 => 172
  | 4, 8 | 5, 9 | 6, 7 | 6, 8 => 121
  | 7, 0 | 7, 3 | 8, 0 | 8, 2 | 9, 1 | 9, 3 | 10, 7 | 10, 9 => 97
  | 10, 4 => 152
  | _, _ => 400

private def times : Fin 35 → ℕ :=
  ![23,0,0,12, 131,132,133,243,282,283, 108,109,110,231,293,294,
    108,120,121,243,244,245, 120,121,122, 120,121,122, 97,109,110, 285,286,287,288]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3000000 in
private theorem valid : IntegerSchedule.Valid program lower upper times values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

private theorem comparisons : ∀ i r,
    (lower i r = 0 ∨ lower i r ≤ 300 ∧
      dot i r.castSucc * denominator ≤ cosLo (lower i r) * 459^2) ∧
    (upper i r = 400 ∨ upper i r ≤ 300 ∧
      cosHi (upper i r) * 459^2 ≤ dot i r.castSucc * denominator) := by
  decide +kernel

private theorem angle_bounds (i : Fin 11) (r : Fin 10) :
    (lower i r : ℝ)/100 ≤ arccos (inner ℝ (vec i) (vec r.castSucc)) ∧
    arccos (inner ℝ (vec i) (vec r.castSucc)) ≤ (upper i r : ℝ)/100 := by
  have interval (n : ℕ) (h : n ≤ 300) : (n : ℝ)/100 ≤ π := by
    have hn : (n : ℝ) ≤ 300 := by exact_mod_cast h
    linarith [pi_gt_three]
  have hd : (0 : ℝ) < denominator := by norm_num [denominator]
  obtain ⟨l,u⟩ := comparisons i r
  rw [vec_inner]
  constructor
  · by_cases hz : lower i r = 0
    · simpa [hz] using arccos_nonneg ((dot i r.castSucc : ℝ) / 459^2)
    obtain ⟨hl, h⟩ := l.resolve_left hz
    have h' : (dot i r.castSucc : ℝ) / 459^2 ≤ (cosLo (lower i r) : ℝ) / denominator :=
      (div_le_div_iff₀ (by norm_num) hd).2 (by exact_mod_cast h)
    have ha := arccos_le_arccos (h'.trans (cos_lo _ hz))
    rwa [arccos_cos (by positivity) (interval _ hl)] at ha
  · rcases u with hu | ⟨hu, h⟩
    · have h := arccos_le_pi ((dot i r.castSucc : ℝ) / 459^2)
      rw [hu]
      norm_num at h ⊢
      exact h.trans pi_lt_four.le
    have h' : (cosHi (upper i r) : ℝ) / denominator ≤ (dot i r.castSucc : ℝ) / 459^2 :=
      (div_le_div_iff₀ hd (by norm_num)).2 (by exact_mod_cast h)
    have ha := arccos_le_arccos ((cos_hi _).trans h')
    rwa [arccos_cos (by positivity) (interval _ hu)] at ha

end SpherePlacement

open SpherePlacement

/-- The same read outcome occurs with all parts at rest on every round sphere. -/
theorem possible_sphere (R : Set.Ioi (0 : ℝ)) :
    Possible (World.rest (RoundSphere R)) program values := by
  have hp : 0 < (R : ℝ) := R.2
  refine IntegerSchedule.possible program lower upper times values valid (place R)
    (fun r => place R r.castSucc) (show 0 < (R : ℝ)/100 by positivity) ?_
  intro i r
  rw [RoundSphere.dist_eq]
  obtain ⟨l, u⟩ := angle_bounds i r
  change (lower i r : ℝ) * ((R : ℝ)/100) ≤ (R : ℝ) * arccos (inner ℝ (vec i) (vec r.castSucc)) ∧
    (R : ℝ) * arccos (inner ℝ (vec i) (vec r.castSucc)) ≤ (upper i r : ℝ) * ((R : ℝ)/100)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l hp.le]
  · linarith only [mul_le_mul_of_nonneg_left u hp.le]

end PhysicalMemory.DimensionTest
