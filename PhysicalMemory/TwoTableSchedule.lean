module

public import PhysicalMemory.TwoTableTest

/-!
# Validity of the two-thread threshold schedule

In the schedule from `notes/TWOBYTWO.md`, consecutive writes by B
to x land a full step apart. Each write by A to x lands ε before the
corresponding write by B, regardless of the two writers' delays.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two.Test

variable {n : ℕ}

theorem valid (D : Table Bool Bool) {ε : ℝ} (hε : 0 < ε) :
    (code n).Valid D (issue D ε) := by
  have hs := short_nonneg D
  have hstep : step D ε = short D + 3*ε := rfl
  have hp : 0 < step D ε := by linarith
  have mono (i j : ℕ) (h : i ≤ j) : i * step D ε ≤ j * step D ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hp.le
  have sep (i j : ℕ) (h : i < j) : i * step D ε + step D ε ≤ j * step D ε := by
    simpa only [Nat.cast_succ, add_mul, one_mul] using mono (i+1) j h
  have ordered (i j : Op n) (ht : thread i = thread j) (h : i < j) :
      issue D ε i < issue D ε j := by
    rw [rank_lt] at h
    cases i <;> cases j <;> simp only [thread, rank] at ht h <;>
      first | contradiction | omega | simp only [issue]
    · exact lt_of_lt_of_le (neg_neg_of_pos hε) (by positivity)
    · rename_i i j
      linarith [sep i.val j.val (by omega)]
    · rename_i i j
      linarith [sep i.succ.val j.succ.val (by simp only [Fin.val_succ]; omega)]
    · rename_i i j
      linarith [mono i.succ.val j.val (by simp only [Fin.val_succ]; omega)]
    · rename_i i
      linarith [mono i.succ.val n (by omega)]
    · rename_i i j
      linarith [sep i.val j.succ.val (by simp only [Fin.val_succ]; omega)]
    · rename_i i j
      linarith [sep i.val j.val (by omega)]
    · rename_i i
      linarith [mono i.val n (by omega)]
  have other (i : Fin (n+1)) (j : Fin n) :
      (code n).mark D (issue D ε) (.b i) ≠ (code n).mark D (issue D ε) (.a j) := by
    simp only [Code.mark, issue, write, reg, thread, ite_true, offset]
    rcases lt_or_ge i.val j.succ.val with h | h
    · exact ne_of_lt (by linarith [sep _ _ h])
    · exact ne_of_gt (by linarith [mono _ _ h])
  refine ⟨ordered, ?_⟩
  intro i j hi hj hr hn
  change Op n at i j
  by_cases ht : thread i = thread j
  · unfold Code.mark
    rw [ite_eq_left hi, ite_eq_left hj, hr, show (code n).thread i = (code n).thread j from ht]
    exact fun h => (lt_or_gt_of_ne hn).elim
      (fun hlt => (ordered i j ht hlt).ne (add_right_cancel h))
      (fun hgt => (ordered j i ht.symm hgt).ne (add_right_cancel h.symm))
  · cases i <;> cases j <;> simp [write, reg, thread] at hi hj hr ht
    · exact other _ _
    · exact (other _ _).symm

end PhysicalMemory.Fixed.Two.Test
