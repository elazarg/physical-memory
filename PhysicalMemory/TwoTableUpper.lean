module

public import PhysicalMemory.TwoTableTest

/-!
# The reads in the mixed-role schedule

The view of x in round i is exactly ε after the landing of B's i-th write.
A's local write for the next round is still more than ε away.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two.Test

variable {n : ℕ} {D : Table Bool Bool} {ε : ℝ}

private theorem marks_b (i : Fin (n+1)) :
    (code n).mark D (issue D ε) (Op.b i) =
      (i.val : ℝ) * step D ε + D.send true false := rfl

private theorem marks_a (j : Fin n) :
    (code n).mark D (issue D ε) (Op.a j) =
      (j.succ.val : ℝ) * step D ε - ε + D.send true false := by
  change _ - ε - offset D + D.send false false = _
  unfold offset
  ring

private theorem marks_read (i : Fin (n+1)) :
    (code n).mark D (issue D ε) (Op.readX i) =
      (i.val : ℝ) * step D ε + ε + D.send true false := by
  change _ + short D + ε - offset D + -D.back false false = _
  unfold short offset
  ring

private theorem read_x (hε : 0 < ε) (i : Fin (n+1)) :
    (code n).Returns D (issue D ε) (Op.readX i) (values (Op.readX i)) := by
  have he : 2*ε < step D ε := by unfold step; linarith [short_nonneg D]
  have mono (j k : ℕ) (h : j ≤ k) :
      (j : ℝ) * step D ε ≤ (k : ℝ) * step D ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have gap (j k : ℕ) (h : j < k) :
      (j : ℝ) * step D ε + 2*ε < (k : ℝ) * step D ε := by
    have h' := mono (j+1) k h
    push_cast at h'
    linarith
  refine .inr ⟨?_, .inl ⟨Op.b i, rfl, ?_, ?_⟩⟩
  · intro w hw hb
    have hw' := (code n).isWrite.mp hw
    change thread w = false ∧ w < Op.readX i at hb
    cases w <;> simp [code, write, reg, thread, rank_lt, rank] at hw' hb
    rename_i j
    rw [marks_a, marks_read]
    linarith [mono j.succ.val i.val (by rw [Fin.val_succ]; omega)]
  · dsimp only
    rw [marks_b, marks_read]
    linarith
  · intro w hw hk
    have hw' := (code n).isWrite.mp hw
    rw [marks_read] at hk
    rw [marks_b]
    cases w <;> simp [write, reg] at hw'
    · rename_i j
      rw [marks_b] at hk ⊢
      rcases le_or_gt j.val i.val with h | h
      · linarith [mono _ _ h]
      · linarith [gap _ _ h]
    · rename_i j
      rw [marks_a] at hk ⊢
      rcases le_or_gt j.succ.val i.val with h | h
      · linarith [mono _ _ h]
      · linarith [gap _ _ h]

theorem produces (hε : 0 < ε) (h : (n + 1 : ℝ) * step D ε < budget D) :
    (code n).Produces D (issue D ε) values := by
  intro i hi
  cases i <;> simp [write] at hi
  · exact read_x hε _
  refine .inr ⟨?_, .inr ⟨rfl, ?_⟩⟩
  · intro w hw hb
    have hw' := (code n).isWrite.mp hw
    change thread w = false ∧ w < Op.last at hb
    cases w <;> simp [code, write, reg, thread] at hw' hb
  · intro w hw
    have hw' := (code n).isWrite.mp hw
    cases w <;> simp [write, reg] at hw'
    change ¬ -ε + D.send true true ≤
      (n : ℝ) * step D ε + short D + 2*ε - offset D + -D.back false true
    unfold budget step at *
    linarith

end PhysicalMemory.Fixed.Two.Test
