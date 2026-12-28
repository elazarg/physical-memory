module

public import PhysicalMemory.BendSchedule

/-!
# Program order of the 55-operation schedule

The program lists the four threads consecutively. Ordering the pairs
(thread, issue time) lexicographically reduces all the required strict
inequalities to comparisons of neighbouring entries.
-/

@[expose] public section

namespace PhysicalMemory.Bend

theorem ordered {t x e : ℝ} (ht : 0 < t) (hx : 0 < x) (hx' : x ≤ 1/100)
    (he : 0 < e) (he' : e ≤ x*t/10000) :
    ∀ i j : Fin 55, program.Before i j → times t x e i < times t x e j := by
  have hxt := mul_pos hx ht
  have bound := mul_le_mul_of_nonneg_right hx' ht.le
  have increasing : StrictMono (fun i : Fin 55 => toLex ((program.thread i : Fin 4), times t x e i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    simp only [Prod.Lex.toLex_lt_toLex]
    fin_cases i <;> first | refine .inr ⟨rfl, ?_⟩ | exact .inl (by decide)
    all_goals dsimp [times]; linarith only [hxt, bound, he, he', ht]
  intro i j hij
  rcases Prod.Lex.toLex_lt_toLex.mp (increasing hij.2) with h | ⟨_, h⟩
  · exact False.elim (h.ne hij.1)
  · exact h

end PhysicalMemory.Bend
