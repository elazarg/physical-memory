module

public import PhysicalMemory.ShortLoopPath
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Almost minimizing an essential loop

The loop need not be shortest at its basepoint. We select a basepoint
and a budget together. Any attempt to keep cutting the budget by a
fixed proportion would force the basepoints to converge, contradicting
the local positive lower bound there.
-/

@[expose] public section

namespace PhysicalMemory.ShortLoop

open Filter Metric
open scoped Topology

variable {X : Type} [MetricSpace X]

/-- A length budget for some noncontractible loop through x. -/
def Essential (x : X) (L : ℝ) : Prop :=
  ∃ p : Path.Homotopic.Quotient x x, Cost p L ∧ p ≠ .refl x

/-- The chosen budget controls every essential loop starting within
three times that budget of the chosen point. -/
theorem almost_shortest [CompleteSpace X]
    (h : ∃ x : X, ∃ L, Essential x L)
    (hl : ∀ a : X, ∃ r > 0, ∀ x : X, dist a x < r → ∀ L, Essential x L → r ≤ L)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ x : X, ∃ L > 0, Essential x L ∧
      ∀ y, dist x y ≤ 3 * L → ∀ s, Essential y s → c * L ≤ s := by
  classical
  have pos (x : X) (L : ℝ) (he : Essential x L) : 0 < L := by
    obtain ⟨r, hr, h'⟩ := hl x
    exact hr.trans_le (h' x (by simpa using hr) _ he)
  by_contra! hf
  let S := {q : X × ℝ // Essential q.1 q.2}
  let point (q : S) := q.val.1
  let len (q : S) := q.val.2
  have better (q : S) : ∃ z : S,
      dist (point q) (point z) ≤ 3 * len q ∧ len z < c * len q := by
    obtain ⟨y, hy, s, hs, hs'⟩ := hf _ _ (pos _ _ q.property) q.property
    exact ⟨⟨(y, s), hs⟩, hy, hs'⟩
  choose next hdist hlen using better
  obtain ⟨x, L, he⟩ := h
  let z (n : ℕ) := next^[n] (⟨(x, L), he⟩ : S)
  have step (n : ℕ) : z (n+1) = next (z n) := Function.iterate_succ_apply' _ _ _
  have bound (n : ℕ) : len (z n) ≤ L * c ^ n := by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact le_refl _
    | succ n ih =>
      rw [step, pow_succ]
      exact (hlen _).le.trans ((mul_le_mul_of_nonneg_left ih hc).trans_eq (by ring))
  have hC : CauchySeq (fun n => point (z n)) := by
    apply cauchySeq_of_le_geometric c (3 * L) hc'
    intro n
    rw [step, mul_assoc]
    exact (hdist _).trans (mul_le_mul_of_nonneg_left (bound n) (by norm_num))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨r, hr, hr'⟩ := hl a
  have hL : Tendsto (fun n : ℕ => L * c ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').const_mul L
  obtain ⟨n, hn, hn'⟩ :=
    ((ha.eventually (ball_mem_nhds a hr)).and (hL.eventually_lt_const hr)).exists
  exact hn'.not_ge ((hr' _ (mem_ball'.mp hn) _ (z n).property).trans (bound n))

end PhysicalMemory.ShortLoop
