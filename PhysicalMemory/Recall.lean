module

public import PhysicalMemory.RecallRecover
public import PhysicalMemory.RecallTimes

/-!
# How much must a thread remember?

Theorem 3 of `notes/RECALL.md`. Assuming every signal arrives, one read
per thread together with final register values suffices to test every
pattern. So do two reads per thread if final values are unavailable.
Threads and registers can be placed freely in each execution.
-/

@[expose] public section

namespace PhysicalMemory.Recall

open Set

/-- Count all reads in a thread, including repeated reads of one register. -/
def AtMost (P : Program) (n : ℕ) : Prop :=
  ∀ k, {i | P.thread i = k ∧ ∃ r, P.act i = .read r}.ncard ≤ n

/-- Only a helper can read twice, and its second read is optional. -/
theorem program_bound (Q : Pattern) (b : Bool) : AtMost (program Q b) (if b then 2 else 1) := by
  classical
  intro k
  let S := {i : Op Q b | thread i = k ∧ ∃ r, act i = .read r}
  let last : Op Q b → Bool
    | .check .. => true
    | _ => false
  have inj : InjOn last S := by
    rintro i ⟨hi, r, hr⟩ j ⟨hj, s, hs⟩ he
    have ht : thread i = thread j := hi.trans hj.symm
    cases i <;> cases j <;> simp [act] at hr hs <;> simp [thread] at ht <;>
      cases he <;> rw [ht]
  change S.ncard ≤ _
  rw [← inj.ncard_image]
  cases b
  · have sub : last '' S ⊆ {false} := by
      rintro _ ⟨i, _, rfl⟩
      cases i <;> first | rfl | contradiction
    exact (ncard_le_ncard sub).trans (by simp)
  · exact (ncard_le_ncard (subset_univ _)).trans (by simp)

variable {M N : World} {Q : Pattern}

/-- A pattern can be tested with one read per thread by observing the
final one on each auxiliary register. Other final values may vary. -/
theorem one_final_iff_occurs (ha : Arrives M) :
    (∃ u, WithFinal M (program Q false) outcome u ∧ ∀ y : Edge Q, u (.inr y) = 1) ↔
      Occurs Q M := by
  constructor
  · rintro ⟨u, ⟨E, hv, hf⟩, hu⟩
    exact recover ha E hv (fun _ y => hu y ▸ hf (.inr y))
  · rintro ⟨O⟩
    obtain ⟨E, hv, hs⟩ := run (b := false) ha O
    obtain ⟨u, hu⟩ := exists_final ha E
    refine ⟨Sum.elim (fun p => u (.inl p)) (fun _ => 1), ⟨E, hv, ?_⟩, fun _ => rfl⟩
    rintro (p | y)
    · exact hu (.inl p)
    · exact hs y

/-- The second read by the helper replaces the final observation. -/
theorem two_iff_occurs (ha : Arrives M) :
    Possible M (program Q true) outcome ↔ Occurs Q M := by
  constructor
  · rintro ⟨E, hv⟩
    exact recover ha E hv (by intro h; cases h)
  · rintro ⟨O⟩
    obtain ⟨E, hv, _⟩ := run (b := true) ha O
    exact ⟨E, hv⟩

/-- Theorem 3, statements 1 and 2. -/
theorem all_iff_one_final (ha : Arrives M) (hb : Arrives N) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v) ↔
    (∀ (P : Program) (v : P.Op → ℕ) (u : P.Reg → ℕ), AtMost P 1 →
      WithFinal M P v u → WithFinal N P v u) := by
  constructor
  · exact fun h P v u _ => transfer_final ha hb h P v u
  · intro h
    apply possible_imp_iff_occurs_imp.mpr
    intro Q hQ
    obtain ⟨u, hu, hs⟩ := (one_final_iff_occurs ha).mpr hQ
    exact (one_final_iff_occurs hb).mp ⟨u, h _ _ _ (program_bound Q false) hu, hs⟩

/-- Theorem 3, statements 1 and 3. -/
theorem all_iff_two (ha : Arrives M) (hb : Arrives N) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v) ↔
    (∀ (P : Program) (v : P.Op → ℕ), AtMost P 2 → Possible M P v → Possible N P v) := by
  constructor
  · exact fun h P v _ => h P v
  · intro h
    apply possible_imp_iff_occurs_imp.mpr
    exact fun Q hQ => (two_iff_occurs hb).mp
      (h _ _ (program_bound Q true) ((two_iff_occurs ha).mpr hQ))

end PhysicalMemory.Recall
