module

public import PhysicalMemory.Speed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The post-pass clocks in inertial coordinates

Coordinates on the physical line at unit signal speed. At time zero
the third observer passes the middle one. The other stationary observer
is half a unit to the left, so the stationary round trip takes one unit.
-/

@[expose] public section

namespace PhysicalMemory.Speed

noncomputable def factor (v : ℝ) := (1+v)/(1-v)

theorem factor_gt {v : ℝ} (hv : 0 < v) (hs : v < 1) : 1 < factor v :=
  (lt_div_iff₀ (sub_pos.mpr hs)).mpr (by linarith)

theorem threshold {v : ℝ} (hs : v < 1) : 2 < factor v ↔ 1/3 < v := by
  rw [factor, lt_div_iff₀ (sub_pos.mpr hs)]
  constructor <;> intro h <;> linarith

noncomputable def time (v : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ![s, s + 1/2, s/(1-v)] i

noncomputable def position (v : ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  ![0, -1/2, v * time v 2 s] i

private theorem null_coordinates {v : ℝ} (hs : v < 1) (i : Fin 3) (s : ℝ) :
    time v i s + position v i s = ![s,s,factor v*s] i ∧
    time v i s - position v i s = ![s,s+1,s] i := by
  have hn := (sub_pos.mpr hs).ne'
  fin_cases i <;> simp [time, position, factor] <;> constructor <;> field_simp <;> ring

private theorem null_iff (a b x y : ℝ) :
    b - a = |y - x| ↔ a+x ≤ b+y ∧ a-x ≤ b-y ∧ (a+x = b+y ∨ a-x = b-y) := by
  rw [abs_eq_max_neg, eq_comm, max_eq_iff]
  constructor
  · rintro (⟨h,g⟩ | ⟨h,g⟩)
    · refine ⟨by linarith, by linarith, Or.inr (by linarith)⟩
    · refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · rintro ⟨h,g,e|e⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith

/-- The clock formula describes exactly the events joined by a signal. -/
theorem signal_iff {v : ℝ} (hv : 0 < v) (hs : v < 1) (i j : Fin 3)
    {s t : ℝ} (h : 0 < s) (g : 0 < t) :
    time v j t - time v i s = |position v j t - position v i s| ↔
    arrive (factor v) i j s = t := by
  rw [null_iff, (null_coordinates hs i s).1, (null_coordinates hs j t).1,
    (null_coordinates hs i s).2, (null_coordinates hs j t).2]
  have hK := factor_gt hv hs
  have h₁ := lt_mul_of_one_lt_left h hK
  have h₂ := lt_mul_of_one_lt_left g hK
  have hc : factor v * s = factor v * t ↔ s = t :=
    mul_right_inj' (zero_lt_one.trans hK).ne'
  fin_cases i <;> fin_cases j <;> norm_num [arrive, hc] <;> grind

end PhysicalMemory.Speed
