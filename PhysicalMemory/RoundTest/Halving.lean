module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import PhysicalMemory.RoundTest.Order

/-!
# Cancelling prescribed signs by positive combinations

Pair vectors that differ in one sign. Combining them to cancel that
coordinate preserves every other sign. Keeping *all* weights positive
also preserves a strict inequality in a block containing some zeros.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Module

def Signed (b : Bool) (r : ℝ) : Prop := if b then 0 < r else r < 0

variable {V I J : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] [Fintype J]

def Blend (u : I → V) (x : V) : Prop :=
  ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ x = ∑ i, w i • u i

namespace Blend

variable {u : I → V} {x : V}

theorem flatten {v : I × J → V} (hx : Blend u x) (h : ∀ i, Blend (fun j => v (i, j)) (u i)) :
    Blend v x := by
  obtain ⟨a, ha, rfl⟩ := hx
  unfold Blend at h
  choose b hb heq using h
  refine ⟨fun p => a p.1 * b p.1 p.2, fun p => mul_pos (ha _) (hb _ _), ?_⟩
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [heq i, Finset.smul_sum]
  simp only [smul_smul]

theorem zero (hx : Blend u x) (f : Dual ℝ V) (h : ∀ i, f (u i) = 0) : f x = 0 := by
  obtain ⟨w, _, rfl⟩ := hx
  simp [map_sum, h]

theorem nonpos (hx : Blend u x) (f : Dual ℝ V) (h : ∀ i, f (u i) ≤ 0) : f x ≤ 0 := by
  obtain ⟨w, hw, rfl⟩ := hx
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le (h i)

theorem neg (hx : Blend u x) (f : Dual ℝ V) (h : ∀ i, f (u i) ≤ 0) (hs : ∃ i, f (u i) < 0) :
    f x < 0 := by
  obtain ⟨w, hw, rfl⟩ := hx
  obtain ⟨i, hi⟩ := hs
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j).le (h j))
    ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg (hw i) hi⟩

theorem signed [Nonempty I] (hx : Blend u x) (f : Dual ℝ V) {b : Bool}
    (h : ∀ i, Signed b (f (u i))) : Signed b (f x) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  cases b <;> simp only [Signed, Bool.false_eq_true, ↓reduceIte] at *
  · exact hx.neg f (fun j => (h j).le) ⟨i, h i⟩
  · simpa using hx.neg (-f) (fun j => by simpa using (h j).le) ⟨i, by simpa using h i⟩

end Blend

theorem halve (u : Bool → V) (f : Dual ℝ V) (h : ∀ b, Signed b (f (u b))) :
    ∃ x, Blend u x ∧ f x = 0 := by
  let w : Bool → ℝ := fun b => if b then -f (u false) else f (u true)
  refine ⟨_, ⟨w, ?_, rfl⟩, ?_⟩
  · rintro (_ | _)
    · exact h true
    · exact neg_pos.mpr (h false)
  · simp [w, mul_comm]

theorem halve₂ (u : Bool × Bool → V) (f g : Dual ℝ V)
    (h : ∀ s, Signed s.1 (f (u s)) ∧ Signed s.2 (g (u s))) :
    ∃ x, Blend u x ∧ f x = 0 ∧ g x = 0 := by
  choose v hv hg using fun a => halve (fun b => u (a, b)) g (fun b => (h (a, b)).2)
  obtain ⟨x, hx, hf⟩ := halve v f fun a => (hv a).signed f fun b => (h (a, b)).1
  exact ⟨x, hx.flatten hv, hf, hx.zero g hg⟩

theorem halve₃ (u : Triple → V) (f g k : Dual ℝ V)
    (h : ∀ s, Signed s.1 (f (u s)) ∧ Signed s.2.1 (g (u s)) ∧ Signed s.2.2 (k (u s))) :
    ∃ x, Blend u x ∧ f x = 0 ∧ g x = 0 ∧ k x = 0 := by
  choose v hv hg hk using fun a => halve₂ (fun s => u (a, s)) g k (fun s => (h (a, s)).2)
  obtain ⟨x, hx, hf⟩ := halve v f fun a => (hv a).signed f fun s => (h (a, s)).1
  exact ⟨x, hx.flatten hv, hf, hx.zero g hg, hx.zero k hk⟩

/-- Functionals seeing every sign triple rule out a linear dependence. -/
theorem independent {x y z : V}
    (h : ∀ s : Triple, ∃ f : Dual ℝ V, Signed s.1 (f x) ∧ Signed s.2.1 (f y) ∧ Signed s.2.2 (f z)) :
    LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  obtain ⟨f, hx, hy, hz⟩ := h (decide (0 ≤ a 0), decide (0 ≤ a 1), decide (0 ≤ a 2))
  have aux (r t : ℝ) (hs : Signed (decide (0 ≤ r)) t) : 0 ≤ r * t ∧ (r * t = 0 → r = 0) := by
    simp only [Signed, decide_eq_true_eq] at hs
    split at hs
    · exact ⟨mul_nonneg (by assumption) hs.le, fun he => (mul_eq_zero.mp he).resolve_right hs.ne'⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) hs.le, fun he => (mul_eq_zero.mp he).resolve_right hs.ne⟩
  have he := congrArg f ha
  simp [Fin.sum_univ_three] at he
  obtain ⟨a₀, b₀⟩ := aux _ _ hx
  obtain ⟨a₁, b₁⟩ := aux _ _ hy
  obtain ⟨a₂, b₂⟩ := aux _ _ hz
  intro i
  fin_cases i
  · exact b₀ (by linarith)
  · exact b₁ (by linarith)
  · exact b₂ (by linarith)

end PhysicalMemory.RoundTest
