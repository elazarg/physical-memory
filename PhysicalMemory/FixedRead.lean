module

public import PhysicalMemory.FixedProgram

/-!
# Read values on a fixed table

The argument of `Execution.existsUnique_returns` in `Program.lean` applies
to the effective times on a fixed table. Validity keeps the landing times
distinct at each register, even for writes with identical tags.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Code

variable {I R : Type} [Finite I] [Finite R] {D : Table I R} (C : Code I R) {t : C.Op → ℝ}

/-- Choose the last unacknowledged local write in program order. If there
is none, use the latest visible landing or the initial value. -/
theorem existsUnique_returns (ht : C.Valid D t) (i : C.Op) : ∃! v, C.Returns D t i v := by
  classical
  let K (w : C.Op) := C.mark D t w ≤ C.mark D t i
  let W (w : C.Op) := C.program.IsWrite w (C.reg i)
  by_cases pending : ∃ w, W w ∧ C.program.Before w i ∧ ¬ K w
  · obtain ⟨w, ⟨⟨v, hv⟩, hb, hn⟩, hmax⟩ := Set.exists_max_image
      {w | W w ∧ C.program.Before w i ∧ ¬ K w} id (Set.toFinite _) pending
    refine ⟨v, .inl ⟨w, hv, hb, hn, fun u hu hb' hn' => hmax u ⟨hu, hb', hn'⟩⟩, fun v' h => ?_⟩
    rcases h with ⟨u, hu, hb', hn', hm⟩ | ⟨ho, -⟩
    · obtain rfl := le_antisymm (hmax u ⟨⟨_, hu⟩, hb', hn'⟩) (hm w ⟨_, hv⟩ hb hn)
      exact (Action.write.inj (hu.symm.trans hv)).2
    · exact absurd (ho w ⟨_, hv⟩ hb) hn
  have own : ∀ w, W w → C.program.Before w i → K w := by
    intro w hw hb
    by_contra hn
    exact pending ⟨w, hw, hb, hn⟩
  by_cases visible : ∃ w, W w ∧ K w
  · obtain ⟨w, ⟨⟨v, hv⟩, hk⟩, hmax⟩ := Set.exists_max_image
      {w | W w ∧ K w} (C.mark D t) (Set.toFinite _) visible
    refine ⟨v, .inr ⟨own, .inl ⟨w, hv, hk, fun u hu ku => hmax u ⟨hu, ku⟩⟩⟩, fun v' h => ?_⟩
    rcases h with ⟨u, hu, hb, hn, -⟩ | ⟨-, ⟨u, hu, ku, hm⟩ | ⟨-, hn⟩⟩
    · exact absurd (own u ⟨_, hu⟩ hb) hn
    · have he : C.mark D t u = C.mark D t w :=
        le_antisymm (hmax u ⟨⟨_, hu⟩, ku⟩) (hm w ⟨_, hv⟩ hk)
      obtain ⟨wu, ru⟩ := (C.isWrite (i := u) (x := C.reg i)).mp ⟨_, hu⟩
      obtain ⟨ww, rw⟩ := (C.isWrite (i := w) (x := C.reg i)).mp ⟨_, hv⟩
      obtain rfl : u = w := by
        by_contra hne
        exact ht.distinct u w wu ww (ru.trans rw.symm) hne he
      exact (Action.write.inj (hu.symm.trans hv)).2
    · exact absurd hk (hn w ⟨_, hv⟩)
  · refine ⟨0, .inr ⟨own, .inr ⟨rfl, fun w hw hk => visible ⟨w, hw, hk⟩⟩⟩, fun v h => ?_⟩
    rcases h with ⟨w, hw, hb, hn, -⟩ | ⟨-, ⟨w, hw, hk, -⟩ | ⟨h0, -⟩⟩
    · exact absurd (own w ⟨_, hw⟩ hb) hn
    · exact False.elim (visible ⟨w, ⟨_, hw⟩, hk⟩)
    · exact h0

/-- Every valid issue schedule has a read outcome. -/
theorem exists_produces (ht : C.Valid D t) : ∃ v, C.Produces D t v := by
  choose v hv using fun i => (C.existsUnique_returns ht i).exists
  exact ⟨v, fun i _ => hv i⟩

end PhysicalMemory.Fixed.Code
