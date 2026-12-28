module

public import PhysicalMemory.Trace
public import PhysicalMemory.Delays

/-!
# Observing final values with reads

For each operation append a read of its register to the same thread.
When every signal arrives, these reads can all return the final values.
Conversely, if the appended reads of a register agree, the last writer's
own read certifies its final value, even when that read uses forwarding.
-/

@[expose] public section

namespace PhysicalMemory.Recall

/-- Every signal reaches its destination. -/
def Arrives (M : World) : Prop := ∀ p q s, M.arr p q s ≠ ⊤

/-- The read values and all final register values in a single execution.
The placements of threads and registers may be chosen freely. -/
def WithFinal (M : World) (P : Program) (v : P.Op → ℕ) (u : P.Reg → ℕ) : Prop :=
  ∃ E : Execution P M, E.Produces v ∧ ∀ r, E.Final r (u r)

variable {P : Program} {M N : World}

/-- Every register has a final value when all signals arrive. -/
theorem exists_final (ha : Arrives M) (E : Execution P M) :
    ∃ u : P.Reg → ℕ, ∀ r, E.Final r (u r) := by
  classical
  have final (r : P.Reg) : ∃ a, E.Final r a := by
    by_cases h : ∃ w, P.IsWrite w r
    · obtain ⟨w, ⟨v, hw⟩, hm⟩ := Set.exists_max_image {w | P.IsWrite w r}
        (E.land r) (Set.toFinite _) h
      exact ⟨v, .inl ⟨w, hw, ha _ _ _, hm⟩⟩
    · exact ⟨0, .inr ⟨rfl, fun w hw => h ⟨w, hw⟩⟩⟩
  exact Classical.axiomOfChoice final

private def reg (i : P.Op) : P.Reg :=
  match P.act i with
  | .read r | .write r _ => r

private theorem reg_write {i : P.Op} {r : P.Reg} (h : P.IsWrite i r) : reg (P := P) i = r := by
  obtain ⟨v, hv⟩ := h
  simp [reg, hv]

private noncomputable def extend (P : Program) : Program where
  Thread := P.Thread
  Reg := P.Reg
  Op := P.Op ⊕ P.Op
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := LinearOrder.lift' toLex toLex.injective
  thread := Sum.elim P.thread P.thread
  act := Sum.elim P.act fun i => .read (reg (P := P) i)

private theorem old_write {w : (extend P).Op} {r : P.Reg} (h : (extend P).IsWrite w r) :
    ∃ i, w = Sum.inl i := by
  obtain ⟨v, hv⟩ := h
  cases w with
  | inl i => exact ⟨i, rfl⟩
  | inr i => cases hv

private noncomputable def restrict (F : Execution (extend P) M) : Execution P M where
  line := F.line
  regLine := F.regLine
  time i := F.time (.inl i)
  time_lt i j h := F.time_lt (.inl i) (.inl j) ⟨h.1, Sum.Lex.inl_lt_inl_iff.mpr h.2⟩
  land_ne r i j hi hj hne := F.land_ne r (.inl i) (.inl j) hi hj
    (fun he => hne (Sum.inl_injective he))

/-- Removing the appended reads preserves the original read results. -/
private theorem original (F : Execution (extend P) M) (r : P.Reg) (i : P.Op) (a : ℕ) :
    F.Returns r (.inl i) a ↔ (restrict F).Returns r i a := by
  have before (w : P.Op) : (extend P).Before (.inl w) (.inl i) ↔ P.Before w i :=
    and_congr_right fun _ => Sum.Lex.inl_lt_inl_iff
  constructor
  · rintro (⟨w, hw, hb, hn, hm⟩ | ⟨ho, ⟨w, hw, hk, hm⟩ | ⟨h₀, hn⟩⟩)
    · obtain ⟨w, rfl⟩ := old_write (P := P) ⟨_, hw⟩
      exact .inl ⟨w, hw, (before w).mp hb, hn, fun x hx hxi hnx =>
        Sum.Lex.inl_le_inl_iff.mp (hm (.inl x) hx ((before x).mpr hxi) hnx)⟩
    · obtain ⟨w, rfl⟩ := old_write (P := P) ⟨_, hw⟩
      exact .inr ⟨fun x hx hxi => ho (.inl x) hx ((before x).mpr hxi),
        .inl ⟨w, hw, hk, fun x hx => hm (.inl x) hx⟩⟩
    · exact .inr ⟨fun x hx hxi => ho (.inl x) hx ((before x).mpr hxi),
        .inr ⟨h₀, fun x hx => hn (.inl x) hx⟩⟩
  · rintro (⟨w, hw, hb, hn, hm⟩ | ⟨ho, h⟩)
    · refine .inl ⟨.inl w, hw, (before w).mpr hb, hn, ?_⟩
      intro x hx hxi hnx
      obtain ⟨x, rfl⟩ := old_write hx
      exact Sum.Lex.inl_le_inl_iff.mpr (hm x hx ((before x).mp hxi) hnx)
    refine .inr ⟨?_, ?_⟩
    · intro x hx hxi
      obtain ⟨x, rfl⟩ := old_write hx
      exact ho x hx ((before x).mp hxi)
    rcases h with ⟨w, hw, hk, hm⟩ | ⟨h₀, hn⟩
    · refine .inl ⟨.inl w, hw, hk, ?_⟩
      intro x hx
      obtain ⟨x, rfl⟩ := old_write hx
      exact hm x hx
    · refine .inr ⟨h₀, ?_⟩
      intro x hx
      obtain ⟨x, rfl⟩ := old_write hx
      exact hn x hx

/-- Each thread can wait for every operation's signal to arrive via its register.
This puts all the new reads after the original thread and all its replies. -/
private theorem tail_time (ha : Arrives M) (E : Execution P M) (k : P.Thread) :
    ∃ g : P.Op → M.clock (E.line k), StrictMono g ∧
      (∀ i j, P.thread i = k → (E.time i : ℝ) < g j) ∧
      ∀ w i r, P.IsWrite w r → ∃ ℓ : M.clock (E.regLine r),
        E.land r w = ℓ ∧ M.arr _ (E.line k) ℓ ≤ g i := by
  have reply (w : P.Op) :
      ∃ s : M.clock (E.line k), (P.thread w = k → (E.time w : ℝ) ≤ s) ∧
        ∀ r, P.IsWrite w r → ∃ ℓ : M.clock (E.regLine r),
          E.land r w = ℓ ∧ M.arr _ (E.line k) ℓ = s := by
    obtain ⟨ℓ, hℓ⟩ := WithTop.ne_top_iff_exists.mp
      (show E.land (reg (P := P) w) w ≠ ⊤ from ha _ _ _)
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ha _ (E.line k) ℓ)
    refine ⟨s, ?_, ?_⟩
    · intro h
      subst k
      have hle := (M.relay _ _ (E.line (P.thread w)) _ ℓ hℓ.symm).trans_eq hs.symm
      rw [M.arr_self] at hle
      exact (WithTop.coe_le_coe (α := M.clock (E.line (P.thread w)))).mp hle
    · intro r hw
      rw [← reg_write hw]
      exact ⟨ℓ, hℓ.symm, hs.symm⟩
  choose s hs hr using reply
  obtain ⟨b, hb⟩ := (Set.finite_range s).bddAbove
  obtain ⟨c, hc⟩ := exists_gt b
  obtain ⟨g, hg, hg'⟩ := exists_strictMono_between (A := P.Op) hc
  have lt (i j : P.Op) : s i < g j := (hb (Set.mem_range_self i)).trans_lt (hg' j).1
  refine ⟨g, hg, fun i j h => (hs i h).trans_lt (lt i j), ?_⟩
  intro w i r hw
  obtain ⟨ℓ, hℓ, he⟩ := hr w r hw
  exact ⟨ℓ, hℓ, he.trans_le (WithTop.coe_le_coe.mpr (lt w i).le)⟩

private def values (v : P.Op → ℕ) (u : P.Reg → ℕ) : (extend P).Op → ℕ :=
  Sum.elim v fun i => u (reg (P := P) i)

private theorem extended (ha : Arrives M) {v : P.Op → ℕ} {u : P.Reg → ℕ}
    (hf : WithFinal M P v u) : Possible M (extend P) (values v u) := by
  obtain ⟨E, hE, hfin⟩ := hf
  choose t ht ho hk using tail_time ha E
  let F : Execution (extend P) M :=
    { line := E.line
      regLine := E.regLine
      time := fun o => match o with
        | .inl i => E.time i
        | .inr i => t (P.thread i) i
      time_lt := by
        rintro (i | i) (j | j) ⟨h, hij⟩
        · exact E.time_lt i j ⟨h, Sum.Lex.inl_lt_inl_iff.mp hij⟩
        · exact ho _ i j h
        · exact absurd hij Sum.Lex.not_inr_lt_inl
        · change P.thread i = P.thread j at h
          change (t (P.thread i) i : ℝ) < t (P.thread j) j
          rw [h]
          exact ht _ (Sum.Lex.inr_lt_inr_iff.mp hij)
      land_ne := by
        intro r w w' hw hw' hne
        obtain ⟨w, rfl⟩ := old_write hw
        obtain ⟨w', rfl⟩ := old_write hw'
        exact E.land_ne r w w' hw hw' (fun he => hne (congrArg Sum.inl he)) }
  refine ⟨F, ?_⟩
  rintro (i | i) r hi
  · exact (original F r i (v i)).mpr (hE i r hi)
  · have hr : reg (P := P) i = r := Action.read.inj hi
    change F.Returns r (.inr i) (u (reg (P := P) i))
    rw [hr]
    have known (w) (hw : (extend P).IsWrite w r) : F.Known r w (.inr i) := by
      obtain ⟨w, rfl⟩ := old_write hw
      exact hk _ w i r hw
    refine .inr ⟨fun w hw _ => known w hw, ?_⟩
    rcases hfin r with ⟨w, hw, -, hm⟩ | ⟨h₀, hn⟩
    · refine .inl ⟨.inl w, hw, known (.inl w) ⟨_, hw⟩, ?_⟩
      intro x hx _
      obtain ⟨x, rfl⟩ := old_write hx
      exact hm x hx
    · refine .inr ⟨h₀, ?_⟩
      intro x hx
      obtain ⟨x, rfl⟩ := old_write hx
      exact (hn x hx).elim

/-- The last write to land determines subsequent reads of its register by its own thread. -/
private theorem last_writer (E : Execution P M) {r w i a}
    (hw : P.act w = .write r a) (hb : P.Before w i) (hl : E.land r w ≠ ⊤)
    (hm : ∀ x, P.IsWrite x r → E.land r x ≤ E.land r w) : E.Returns r i a := by
  by_cases hk : E.Known r w i
  · refine .inr ⟨?_, .inl ⟨w, hw, hk, fun x hx _ => hm x hx⟩⟩
    intro x hx _
    obtain ⟨ℓ, hℓ, he⟩ := hk
    have hle := (hm x hx).trans_eq hℓ
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    exact ⟨s, hs.symm, (M.arr_mono (WithTop.coe_le_coe.mp (hs.trans_le hle))).trans he⟩
  · refine .inl ⟨w, hw, hb, hk, ?_⟩
    intro x hx hxi _
    by_contra! hlt
    have ht := hb.1.trans hxi.1.symm
    let s : M.clock (E.line (P.thread w)) :=
      ⟨E.time x, by rw [ht]; exact (E.time x).2⟩
    have hs : E.time w < s := E.time_lt w x ⟨ht, hlt⟩
    have he : M.arr _ (E.regLine r) s = E.land r x :=
      M.arr_congr (congrArg E.line ht) rfl _
    exact (hm x hx).not_gt ((M.arr_lt hs hl).trans_eq he)

/-- If read values transfer for all programs then they transfer together
with all final values, provided all signals arrive in both worlds. -/
theorem transfer_final (ha : Arrives M) (hb : Arrives N)
    (h : ∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible N P v)
    (P : Program) (v : P.Op → ℕ) (u : P.Reg → ℕ) (hf : WithFinal M P v u) :
    WithFinal N P v u := by
  obtain ⟨F, hF⟩ := h _ _ (extended ha hf)
  refine ⟨restrict F, fun i r hi => (original F r i (v i)).mp (hF (.inl i) r hi), ?_⟩
  obtain ⟨a, ha'⟩ := exists_final hb (restrict F)
  intro r
  rcases ha' r with ⟨w, hw, hl, hm⟩ | ⟨_, hn⟩
  · have hr : reg (P := P) w = r := reg_write ⟨_, hw⟩
    have hk : F.Returns r (.inr w) (a r) := by
      refine last_writer F (w := .inl w) hw ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩ hl ?_
      intro x hx
      obtain ⟨x, rfl⟩ := old_write hx
      exact hm x hx
    have he : F.Returns r (.inr w) (u r) := by
      rw [← hr]
      exact hF (.inr w) _ rfl
    rw [(F.existsUnique_returns r (.inr w)).unique he hk]
    exact ha' r
  · obtain ⟨_, _, hfin⟩ := hf
    rcases hfin r with ⟨w, hw, -⟩ | ⟨h₀, _⟩
    · exact (hn w ⟨_, hw⟩).elim
    · exact .inr ⟨h₀, hn⟩

end PhysicalMemory.Recall
