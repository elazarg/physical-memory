module

public import PhysicalMemory.ViewsBasic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One-sided views on the line

On the line every signal arrives by the time the two signals maximizing
the light coordinates `t + x` and `t - x` have both arrived.
-/

@[expose] public section

namespace PhysicalMemory.Views

open Finset

theorem line_upper {n : ℕ} (t x : Fin n → ℝ) (h : Shattered t x) : n ≤ 2 := by
  by_contra! hn
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun i => t i + x i) hs
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun i => t i - x i) hs
  obtain ⟨T, y, hit, miss⟩ := h {a, b}
  have hsub : (univ : Finset (Fin n)) ⊆ {a, b} := by
    intro i hi
    by_contra hmiss
    have m := miss i (by simpa using hmiss)
    have ha' := hit a (by simp)
    have hb' := hit b (by simp)
    rw [Real.dist_eq] at m ha' hb'
    have hc : |x i - y| < T - t i := by
      rw [abs_lt]
      constructor
      · linarith only [hb i hi, hb', neg_le_abs (x b - y)]
      · linarith only [ha i hi, ha', le_abs_self (x a - y)]
    linarith
  have hd := (card_le_card hsub).trans (card_insert_le a {b})
  rw [card_univ, Fintype.card_fin, card_singleton] at hd
  omega

/-- Two simultaneous events at 0 and 1 admit all four views. -/
theorem line_lower : Shattered (fun _ : Fin 2 => 0) (fun i => (i.val : ℝ)) := by
  intro S
  classical
  let T : ℝ := (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) - 1 / 2
  let y : ℝ := if 0 ∈ S then 0 else 1
  refine ⟨T, y, ?_, ?_⟩ <;> intro i hi <;> fin_cases i <;>
    by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S <;>
    simp [h₀, h₁] at hi <;> norm_num [T, y, Real.dist_eq, h₀, h₁]

/-- Exactly the sizes up to two are possible on the real line. -/
theorem line_iff (n : ℕ) : (∃ (t x : Fin n → ℝ), Shattered t x) ↔ n ≤ 2 := by
  constructor
  · rintro ⟨t, x, h⟩
    exact line_upper t x h
  · intro hn
    exact ⟨_, _, line_lower.restrict (Fin.castLE_injective hn)⟩

end PhysicalMemory.Views
