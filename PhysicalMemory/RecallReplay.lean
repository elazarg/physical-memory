module

public import PhysicalMemory.RecallProgram
public import PhysicalMemory.RecallFinal

/-!
# Reading a pattern at its landings

Each messenger reads at its register at the instant the requested write lands.
The two versions of the test use the same schedule. Either we observe the final
value of each auxiliary register, or its messenger reads it once more.
-/

namespace PhysicalMemory.Recall

variable {P : Program} {M : World}

/-- At the register itself a reader knows all its earlier writes. Reading
at the exact landing of another write therefore returns the latter value. -/
private theorem returns_at_landing (E : Execution P M) {r : P.Reg} {w i : P.Op} {v : ℕ}
    (hw : P.act w = .write r v) (hline : E.regLine r = E.line (P.thread i))
    (t : M.clock (E.regLine r)) (hland : E.land r w = t) (ht : (t : ℝ) = E.time i) :
    E.Returns r i v := by
  have local_iff {p q : M.Line} (he : p = q) (s : M.clock p) (u : M.clock q) :
      M.arr p q s ≤ u ↔ (s : ℝ) ≤ u := by
    subst q
    rw [M.arr_self]
    exact WithTop.coe_le_coe
  refine .inr ⟨?_, .inl ⟨w, hw, ⟨t, hland, (local_iff hline t _).mpr ht.le⟩, ?_⟩⟩
  · intro u _ hb
    have eq := (congrArg E.line hb.1).trans hline.symm
    have own {p q : M.Line} (he : p = q) (s : M.clock p) :
        ∃ l : M.clock q, M.arr p q s = l ∧ (l : ℝ) = s := by
      subst q
      exact ⟨s, M.arr_self _ _, rfl⟩
    obtain ⟨l, hl, hs⟩ := own eq (E.time u)
    exact ⟨l, hl, (local_iff hline l _).mpr (hs.le.trans (E.time_lt u i hb).le)⟩
  · rintro u _ ⟨l, hl, hs⟩
    rw [hl, hland]
    exact WithTop.coe_le_coe.mpr (((local_iff hline _ _).mp hs).trans ht.ge)

variable {Q : Pattern} {b : Bool}

public theorem chain_writer {i : Op Q b} {p : Q.Chain}
    (hi : ∃ v, act i = .write (.inl p) v) : ∃ n : Node Q, chain n = p ∧ i = writer n := by
  obtain ⟨v, hv⟩ := hi
  cases i <;> simp [act] at hv
  · exact ⟨.inl _, hv.1, rfl⟩
  · exact ⟨.inr _, hv.1, rfl⟩

public theorem aux_writer {i : Op Q b} {y : Edge Q}
    (hi : ∃ v, act i = .write (.inr y) v) : i = .lo y ∨ i = .hi y := by
  obtain ⟨v, hv⟩ := hi
  cases i <;> simp [act] at hv
  · exact .inl (congrArg Op.lo hv.1)
  · exact .inr (congrArg Op.hi hv.1)

/-- Learning the last write also reveals all earlier writes to this register. -/
private theorem returns_last (E : Execution P M) {r : P.Reg} {w i : P.Op} {v : ℕ}
    (hw : P.act w = .write r v) (hk : E.Known r w i)
    (hl : ∀ u, P.IsWrite u r → E.land r u ≤ E.land r w) : E.Returns r i v := by
  refine .inr ⟨?_, .inl ⟨w, hw, hk, fun u hu _ => hl u hu⟩⟩
  intro u hu _
  obtain ⟨s, hs, hr⟩ := hk
  have h := (hl u hu).trans_eq hs
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  rw [← ht] at h
  exact ⟨t, ht.symm, (M.arr_mono (WithTop.coe_le_coe.mp h)).trans hr⟩

private theorem writer_act (n : Node Q) :
    act (writer (b := b) n) = .write (.inl (chain n)) (tag n) := by
  cases n <;> rfl

/-- The readers are at their registers when the desired tags land. Every
auxiliary register ends at one, and its optional second read sees that one. -/
public theorem replay (E : Execution (program Q b) M)
    (hm : ∀ m : Mark Q, E.line (.inr (.inl m)) = E.regLine (.inl (Q.chain m.val.1)) ∧
      ∃ s : M.clock (E.regLine (.inl (Q.chain m.val.1))),
        E.land (.inl (Q.chain m.val.1)) (.event m.val.1) = s ∧ (s : ℝ) = E.time (.recv m))
    (hg : ∀ y : Edge Q, E.line (.inr (.inr y)) = E.regLine (.inl (chain y.val.2)) ∧
      ∃ s : M.clock (E.regLine (.inl (chain y.val.2))),
        E.land (.inl (chain y.val.2)) (writer y.val.2) = s ∧ (s : ℝ) = E.time (.get y))
    (hl : ∀ y : Edge Q, E.land (.inr y) (.lo y) < E.land (.inr y) (.hi y))
    (hk : ∀ y : Edge Q, ∀ h : b = true, E.Known (.inr y) (.hi y) (.check y h))
    (ha : Arrives M) : E.Produces outcome ∧ ∀ y : Edge Q, E.Final (.inr y) 1 := by
  have last (y : Edge Q) (u) (hu : (program Q b).IsWrite u (.inr y)) :
      E.land (.inr y) u ≤ E.land (.inr y) (.hi y) := by
    rcases aux_writer (i := u) (y := y) hu with rfl | rfl
    · exact (hl y).le
    · exact le_rfl
  refine ⟨?_, fun y => .inl ⟨.hi y, rfl, ha _ _ _, last y⟩⟩
  intro i r hi
  change act i = .read r at hi
  cases i with
  | event | send | lo | hi => cases hi
  | recv m =>
    cases hi
    obtain ⟨he, t, ht, hs⟩ := hm m
    exact returns_at_landing E (w := .event m.val.1) rfl he.symm t ht hs
  | get y =>
    cases hi
    obtain ⟨he, t, ht, hs⟩ := hg y
    exact returns_at_landing E (writer_act y.val.2) he.symm t ht hs
  | check y h =>
    cases hi
    exact returns_last E rfl (hk y h) (last y)

end PhysicalMemory.Recall
