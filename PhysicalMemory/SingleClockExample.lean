module

public import PhysicalMemory.SingleClock

/-!
# Two tables with the same full observations and different delay ratios

The example from `notes/INVERSE.md` works with any extra rows and columns
of zeros. The zero entries force all clock offsets to agree, so the
ratio between sending and receiving would have to be preserved by an
affine change of time.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} [Nontrivial I] [Nontrivial R] (i : I) (x : R)

omit [Nontrivial I] [Nontrivial R] in
private theorem exists_single {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ D : Table I R, D.Single i x ∧ D.send i x = b ∧ D.back i x = c := by
  classical
  let D : Table I R := {
    send := fun j y => if j = i ∧ y = x then b else 0
    back := fun j y => if j = i ∧ y = x then c else 0
    send_nonneg := by intro j y; split; exacts [hb.le, le_rfl]
    back_nonneg := by intro j y; split; exacts [hc.le, le_rfl] }
  have hd : D.Only i x := by
    intro j y h
    simp [D, not_and_or.mpr h]
  exact ⟨D, ⟨hd, by simpa [D], by simpa [D]⟩, by simp [D], by simp [D]⟩

/-- Both delays change, keeping all read results and landing orders.
The send and return delays change by different factors. -/
theorem single_exception [Finite I] [Finite R] :
    ∃ D E : Table I R, D.Single i x ∧ E.Single i x ∧
      D.send i x = 3 ∧ D.back i x = 2 ∧ E.send i x = 6 ∧ E.back i x = 1 ∧
      Full D E ∧ Full E D ∧ ¬ Affine D E := by
  obtain ⟨D,hd,s₁,b₁⟩ := exists_single i x (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 2)
  obtain ⟨E,he,s₂,b₂⟩ := exists_single i x (by norm_num : (0:ℝ) < 6) (by norm_num : (0:ℝ) < 1)
  refine ⟨D,E,hd,he,s₁,b₁,s₂,b₂,single_full hd he,single_full he hd,?_⟩
  rintro ⟨a,p,q,_,eq⟩
  have off (k : I) (z : R) (h : k ≠ i ∨ z ≠ x) : q z = p k := by
    have e := (eq k z).1
    rw [(hd.1 k z h).1, (he.1 k z h).1, mul_zero] at e
    linarith
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨y,hy⟩ := exists_ne x
  have at_pair := eq i x
  rw [s₁,b₁,s₂,b₂] at at_pair
  linarith [off j x (.inl hj), off j y (.inl hj), off i y (.inr hy)]

end PhysicalMemory.Fixed
