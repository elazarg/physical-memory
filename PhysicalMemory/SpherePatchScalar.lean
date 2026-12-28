module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Time and cosine comparisons in a spherical patch

The patch time coordinate is half the difference of two cotangents.
Along a nontrivial signal the first cotangent cannot decrease and the
second cannot increase. At least one of these inequalities is strict.
-/

@[expose] public section

namespace PhysicalMemory.SpherePatch

open Real Set

theorem denom_pos {a s : ℝ} (ha : a ≤ π) (hs : |s| < a) : 0 < cos s - cos a := by
  rw [sub_pos, ← cos_abs s]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg s) ha hs

private theorem half_angles {a s : ℝ} (ha : a ≤ π) (hs : |s| < a) :
    (a-s)/2 ∈ Ioo (0 : ℝ) π ∧ (a+s)/2 ∈ Ioo (0 : ℝ) π := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hs
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem cot_decreasing {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) π) (hy : y ∈ Ioo (0 : ℝ) π)
    (h : x < y) : cos y / sin y < cos x / sin x := by
  rw [div_lt_div_iff₀ (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have hxy := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [hx.1, hy.2])
  rw [sin_sub] at hxy
  linarith

private theorem cot_antitone {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) π) (hy : y ∈ Ioo (0 : ℝ) π)
    (h : x ≤ y) : cos y / sin y ≤ cos x / sin x := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (cot_decreasing hx hy h).le

private theorem time_eq {a s : ℝ} (ha : a ≤ π) (hs : |s| < a) :
    sin s / (cos s - cos a) =
      (cos ((a-s)/2) / sin ((a-s)/2) - cos ((a+s)/2) / sin ((a+s)/2))/2 := by
  obtain ⟨hx, hy⟩ := half_angles ha hs
  have hx' := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hy' := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  rw [cos_sub_cos, show (s-a)/2 = -((a-s)/2) by ring, sin_neg, add_comm s a]
  have he : sin s = sin ((a+s)/2) * cos ((a-s)/2) - cos ((a+s)/2) * sin ((a-s)/2) := by
    rw [← sin_sub, show (a+s)/2 - (a-s)/2 = s by ring]
  rw [he]
  field_simp

/-- The time coordinate increases even on a light ray. -/
theorem clock_lt {a b s t : ℝ} (ha : a ≤ π) (hb : b ≤ π) (hs : |s| < a) (ht : |t| < b)
    (h : |a-b| ≤ t-s) (hst : s < t) :
    sin s / (cos s - cos a) < sin t / (cos t - cos b) := by
  obtain ⟨hs₁, hs₂⟩ := half_angles ha hs
  obtain ⟨ht₁, ht₂⟩ := half_angles hb ht
  obtain ⟨hl, hr⟩ := abs_le.mp h
  rw [time_eq ha hs, time_eq hb ht]
  apply div_lt_div_of_pos_right _ zero_lt_two
  rcases le_total a b with hab | hba
  · linarith only [cot_antitone ht₁ hs₁ (by linarith), cot_decreasing hs₂ ht₂ (by linarith)]
  · linarith only [cot_decreasing ht₁ hs₁ (by linarith), cot_antitone hs₂ ht₂ (by linarith)]

/-- The perimeter bound keeps the elapsed time below the second
solution of the cosine equality, even when it exceeds π. -/
theorem cos_le_iff {a b c s t : ℝ} (hc : c ≤ π) (hc0 : 0 ≤ c)
    (h : a+b+c ≤ 2 * π) (hs : |s| < a) (ht : |t| < b) :
    cos (t-s) ≤ cos c ↔ c ≤ |t-s| := by
  rw [← cos_abs (t-s)]
  constructor
  · exact fun h' => le_of_not_gt fun hlt =>
      h'.not_gt (cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hc hlt)
  · intro h'
    rcases le_total |t-s| π with hπ | hπ
    · exact cos_le_cos_of_nonneg_of_le_pi hc0 hπ h'
    rw [← cos_two_pi_sub |t-s|]
    apply cos_le_cos_of_nonneg_of_le_pi hc0 (by linarith)
    linarith [abs_sub t s]

end PhysicalMemory.SpherePatch
