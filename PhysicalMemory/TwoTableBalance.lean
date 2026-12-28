module

public import PhysicalMemory.TwoTableIntervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Balance and total weight along a tight cycle

Between successive cross-thread edges the cycle stays on one
thread at the same time. This preserves the number of visits at
each time. In any strict schedule those local steps remain ordered.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

/-- Match each arriving edge to the next departing one. -/
private theorem sum_visits {O : Type} [LinearOrder O] {a : O → Bool} {G : O → O → Prop}
    {W : O → O → ℝ} {t : O → ℝ} (k : Cycle a G W t) (z : O → ℝ)
    (h : ∀ i j, a i = a j → t i = t j → i ≤ j → z i ≤ z j) :
    ∑ e ∈ k.F, z e.2 ≤ ∑ e ∈ k.F, z e.1 := by
  classical
  let next (e : O × O) := if he : e ∈ k.F then (k.next e he).choose else e
  have hn (e) (he : e ∈ k.F) :
      next e ∈ k.F ∧ a e.2 = a (next e).1 ∧ t e.2 = t (next e).1 ∧ e.2 ≤ (next e).1 := by
    rw [show next e = (k.next e he).choose by simp [next, he]]
    exact (k.next e he).choose_spec
  calc
    _ ≤ ∑ e ∈ k.F, z (next e).1 := Finset.sum_le_sum fun e he =>
      h _ _ (hn e he).2.1 (hn e he).2.2.1 (hn e he).2.2.2
    _ = _ := by
      refine Finset.sum_bij (fun e _ => next e) (fun e he => (hn e he).1) ?_ ?_ (fun _ _ => rfl)
      · intro e he f hf hnext
        obtain ⟨_, ha, ht, _⟩ := hn e he
        rw [hnext] at ha ht
        exact k.uniqueTarget e he f hf (ha.trans (hn f hf).2.1.symm)
          (ht.trans (hn f hf).2.2.1.symm)
      · intro f hf
        obtain ⟨e,he,ha,ht,_⟩ := k.prev f hf
        exact ⟨e, he, k.uniqueSource (next e) (hn e he).1 f hf
          ((hn e he).2.1.symm.trans ha) ((hn e he).2.2.1.symm.trans ht)⟩

variable {C : Code Bool Bool} {G : C.Op → C.Op → Prop} {u : ℝ} {t : C.Op → ℝ}

private noncomputable def score (C : Code Bool Bool) (t : C.Op → ℝ) (e : C.Op × C.Op)
    (l : Bool) (s : ℝ) : ℝ :=
  if C.write e.1 ≠ C.write e.2 ∧ long C e = l ∧ start C t e = s then sign C e else 0

private theorem flux {i j : C.Op} (hne : C.thread i ≠ C.thread j)
    (hw : C.write i = true ∨ C.write j = true)
    (he : t i + weight C u i j = t j) (s : ℝ) :
    score C t (i,j) false s + score C t (i,j) true s -
      (score C t (i,j) false (s-3) + score C t (i,j) true (s-u)) =
      (if t i = s then 1 else 0) - (if t j = s then 1 else 0) := by
  cases hi : C.write i <;> cases hj : C.write j
  · simp [hi, hj] at hw
  · simp [weight, hi, hne] at he
    have eq : t j = s - duration C u i ↔ t i = s := by
      rw [← he]; constructor <;> intro h <;> linarith
    by_cases h : C.thread i = C.reg i <;>
      simp [duration, h] at eq <;>
      simp [score, long, reader, start, writer, sign, hi, hj, h, eq] <;>
      split_ifs <;> norm_num
  · simp [weight, hi, hj, hne] at he
    have eq : t i = s - duration C u j ↔ t j = s := by
      rw [← he]; constructor <;> intro h <;> linarith
    by_cases h : C.thread j = C.reg j <;>
      simp [duration, h] at eq <;>
      simp [score, long, reader, start, writer, sign, hi, hj, h, eq]
  · simp [weight, hi, hj, hne] at he
    simp [score, hi, hj, he]

private theorem score_weight {i j : C.Op} (hne : C.thread i ≠ C.thread j)
    (hw : C.write i = true ∨ C.write j = true) (q s : ℝ) :
    3 * score C t (i,j) false s + q * score C t (i,j) true s =
      if start C t (i,j) = s then weight C q i j else 0 := by
  rw [weight, ite_eq_right hne]
  by_cases hs : start C t (i,j) = s
  · cases hi : C.write i <;> cases hj : C.write j
    · simp [hi, hj] at hw
    · by_cases h : C.thread i = C.reg i <;>
        simp [score, duration, long, reader, sign, hs, hi, hj, h]
    · by_cases h : C.thread j = C.reg j <;>
        simp [score, duration, long, reader, sign, hs, hi, hj, h]
    · simp [score, hs, hi, hj]
  · simp [score, hs]

variable (shape : Shape C G) (Z : Cycle C.thread G (weight C u) t)

include shape

/-- At each time the signed starts equal the signed endings. -/
theorem balance (s : ℝ) :
    count C t Z.F false s + count C t Z.F true s =
      count C t Z.F false (s-3) + count C t Z.F true (s-u) := by
  let z (i : C.Op) : ℝ := if t i = s then 1 else 0
  have hz : ∑ e ∈ Z.F, z e.1 = ∑ e ∈ Z.F, z e.2 := by
    apply le_antisymm
    · have h := sum_visits Z (fun i => -z i) (by intro i j _ ht _; simp [z, ht])
      simpa [Finset.sum_neg_distrib] using h
    · exact sum_visits Z z (by intro i j _ ht _; simp [z, ht])
  have h : ∑ e ∈ Z.F, (score C t e false s + score C t e true s -
        (score C t e false (s-3) + score C t e true (s-u))) = 0 := by
    rw [← sub_eq_zero.mpr hz, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e he => flux (Z.cross e he)
      (shape.cross _ _ (Z.edge e he) (Z.cross e he)).2 (Z.tight e he) s
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  exact sub_eq_zero.mp h

/-- In a strict schedule all cross-thread bounds add to a strict
inequality. The intervening local steps can only increase the time. -/
theorem negative {q : ℝ} (ok : ∃ z : C.Op → ℝ, ∀ i j, G i j → z i + weight C q i j < z j) :
    (∑ s ∈ Z.F.image (start C t), (3*count C t Z.F false s + q*count C t Z.F true s)) < 0 := by
  obtain ⟨z, hz⟩ := ok
  have h₁ := sum_visits Z z (by
    intro i j ha _ hij
    rcases hij.eq_or_lt with h | h
    · exact (congrArg z h).le
    · have ht := hz i j ((shape.same i j ha).mpr h)
      simpa [weight, ha] using ht.le)
  have h₂ := Finset.sum_lt_sum_of_nonempty Z.nonempty
    (fun e he => hz e.1 e.2 (Z.edge e he))
  rw [Finset.sum_add_distrib] at h₂
  have h₃ : ∑ e ∈ Z.F, weight C q e.1 e.2 < 0 := by linarith only [h₁, h₂]
  refine lt_of_eq_of_lt ?_ h₃
  simp only [count, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e he
  have em := Finset.mem_image_of_mem (start C t) he
  calc
    _ = ∑ s ∈ Z.F.image (start C t),
        if start C t e = s then weight C q e.1 e.2 else 0 := by
      exact Finset.sum_congr rfl fun s _ => score_weight (t := t) (Z.cross e he)
        (shape.cross _ _ (Z.edge e he) (Z.cross e he)).2 q s
    _ = _ := by simp [em]

end PhysicalMemory.Fixed.Two
