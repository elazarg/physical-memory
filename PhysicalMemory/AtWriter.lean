module

public import PhysicalMemory.Trace
public import PhysicalMemory.StoreBuffering

/-!
# Registers at their writers

Proposition 4.3 of the memory paper. If every register is on the line of the thread that writes it, the
programs still distinguish the same worlds, and one read of each register is enough.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {P : Program} {M M' : World} {v : P.Op → ℕ}

/-- Every register is written by at most one thread. -/
def Program.SingleWriter (P : Program) : Prop :=
  ∀ r w w', P.IsWrite w r → P.IsWrite w' r → P.thread w = P.thread w'

/-- Every register is on the line of the threads that write it. -/
def Execution.AtWriter (E : Execution P M) : Prop :=
  ∀ r w, P.IsWrite w r → E.regLine r = E.line (P.thread w)

/-- The outcome `v` is possible in `M` with every register at its writer. -/
def PossibleAtWriter (M : World) (P : Program) (v : P.Op → ℕ) : Prop :=
  ∃ E : Execution P M, E.AtWriter ∧ E.Produces v

theorem PossibleAtWriter.possible (h : PossibleAtWriter M P v) : Possible M P v :=
  let ⟨E, _, h⟩ := h; ⟨E, h⟩

namespace Execution.AtWriter

variable {E : Execution P M} (hA : E.AtWriter)

include hA

/-- A write lands when it is issued. -/
theorem land_eq {r : P.Reg} {w : P.Op} (hw : P.IsWrite w r) :
    ∃ ℓ : M.clock (E.regLine r), E.land r w = ℓ ∧ (ℓ : ℝ) = E.time w := by
  have key : ∀ (p q : M.Line) (s : M.clock p), q = p → ∃ ℓ : M.clock q, M.arr p q s = ℓ ∧ (ℓ : ℝ) = s := by
    rintro p _ s rfl
    exact ⟨s, M.arr_self _ _, rfl⟩
  exact key _ _ _ (hA r w hw)

theorem known_iff {r : P.Reg} {w : P.Op} (hw : P.IsWrite w r) (i : P.Op) :
    E.Known r w i ↔ M.arr _ (E.line (P.thread i)) (E.time w) ≤ E.time i := by
  obtain ⟨ℓ, h1, h2⟩ := hA.land_eq hw
  have h3 := M.arr_congr (hA r w hw) h2 (E.line (P.thread i))
  constructor
  · rintro ⟨ℓ', h, h'⟩
    obtain rfl := WithTop.coe_injective (h1.symm.trans h)
    exact h3 ▸ h'
  · exact fun h => ⟨ℓ, h1, h3 ▸ h⟩

theorem land_le_iff {r : P.Reg} {w w' : P.Op} (hw : P.IsWrite w r) (hw' : P.IsWrite w' r) :
    E.land r w ≤ E.land r w' ↔ (E.time w : ℝ) ≤ E.time w' := by
  obtain ⟨ℓ, h1, h2⟩ := hA.land_eq hw
  obtain ⟨ℓ', h1', h2'⟩ := hA.land_eq hw'
  rw [h1, h1', ← h2, ← h2', WithTop.coe_le_coe]
  exact Iff.rfl

end Execution.AtWriter

theorem Execution.time_le_iff (E : Execution P M) {w w' : P.Op} (h : P.thread w = P.thread w') :
    (E.time w : ℝ) ≤ E.time w' ↔ w ≤ w' := by
  constructor
  · intro hle
    by_contra hn
    exact absurd (E.time_lt w' w ⟨h.symm, not_le.1 hn⟩) hle.not_gt
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (E.time_lt w w' ⟨h, hlt⟩).le

open Classical in
/-- The execution with the given lines and times, and every register at its writer. -/
noncomputable def Execution.atWriter (hP : P.SingleWriter) (line : P.Thread → M.Line)
    (time : ∀ o, M.clock (line (P.thread o)))
    (time_lt : ∀ o o', P.Before o o' → (time o : ℝ) < time o') : Execution P M where
  line := line
  regLine r := if h : ∃ w, P.IsWrite w r then line (P.thread h.choose) else M.nonempty.some
  time := time
  time_lt := time_lt
  land_ne := by
    intro r w w' hw hw' hne
    have hreg : ∀ w, P.IsWrite w r → (if h : ∃ w, P.IsWrite w r then line (P.thread h.choose) else
        M.nonempty.some) = line (P.thread w) := fun w hw => by
      have h : ∃ w, P.IsWrite w r := ⟨w, hw⟩
      exact (dite_eq_left h).trans (congrArg line (hP r _ _ h.choose_spec hw))
    have key : ∀ (p q x : M.Line) (s : M.clock p) (t : M.clock q), x = p → x = q → (s : ℝ) ≠ t →
        ∀ ℓ : M.clock x, M.arr p x s = ℓ → M.arr q x t ≠ ℓ := by
      rintro _ _ x s t rfl rfl hst ℓ h h'
      rw [M.arr_self] at h h'
      exact hst (congrArg Subtype.val (WithTop.coe_injective (h.trans h'.symm)))
    refine key _ _ _ _ _ (hreg w hw) (hreg w' hw') ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact (time_lt _ _ ⟨hP r _ _ hw hw', h⟩).ne
    · exact (time_lt _ _ ⟨hP r _ _ hw' hw, h⟩).ne'

theorem Execution.atWriter_atWriter (hP : P.SingleWriter) (line : P.Thread → M.Line)
    (time : ∀ o, M.clock (line (P.thread o)))
    (time_lt : ∀ o o', P.Before o o' → (time o : ℝ) < time o') :
    (Execution.atWriter hP line time time_lt).AtWriter := fun r w hw => by
  have h : ∃ w, P.IsWrite w r := ⟨w, hw⟩
  exact (dite_eq_left h).trans (congrArg line (hP r _ _ h.choose_spec hw))

/-! ### Every outcome comes from a pattern -/

/-- The pattern that records which writes of other threads are known to each read. -/
def knownPattern (E : Execution P M) : Pattern where
  Chain := P.Thread
  Event := P.Op
  finite_chain := inferInstance
  finite := inferInstance
  order := inferInstance
  chain := P.thread
  Reaches w i := P.thread w ≠ P.thread i ∧ ∃ r, P.IsWrite w r ∧ P.act i = .read r ∧ E.Known r w i
  Misses w i := P.thread w ≠ P.thread i ∧ ∃ r, P.IsWrite w r ∧ P.act i = .read r ∧ ¬ E.Known r w i
  reaches_ne _ _ h := h.1
  misses_ne _ _ h := h.1

/-- Lemma 3.4 for registers at their writers. -/
theorem exists_pattern_atWriter (hP : P.SingleWriter) (h : PossibleAtWriter M P v) :
    ∃ Q : Pattern, Occurs Q M ∧ ∀ M' : World, Occurs Q M' → PossibleAtWriter M' P v := by
  classical
  obtain ⟨E₀, hA₀, hE₀⟩ := h
  obtain ⟨E, hS, hE, hl, hr⟩ := E₀.exists_strict hE₀
  have hA : E.AtWriter := fun r w hw => by rw [hl, hr]; exact hA₀ r w hw
  refine ⟨knownPattern E, ⟨⟨E.line, E.time, fun e f h h' => E.time_lt e f ⟨h, h'⟩, ?_, ?_⟩⟩, ?_⟩
  · rintro w i ⟨-, r, hw, hi, hk⟩
    obtain ⟨ℓ, h1, h2⟩ := hS r w i hw hi hk
    exact (M.arr_le_of_arr_le (le_of_eq h1) _).trans_lt h2
  · rintro w i ⟨-, r, hw, hi, hk⟩
    exact not_le.1 ((hA.known_iff hw i).not.1 hk)
  rintro M' ⟨O⟩
  let E' : Execution P M' := .atWriter hP O.line O.time fun o o' h => O.time_lt o o' h.1 h.2
  have hA' : E'.AtWriter := Execution.atWriter_atWriter _ _ _ _
  refine ⟨E', hA', fun i r hi => Execution.returns_congr (E := E) (fun w hw => ?_) ?_ (hE i r hi)⟩
  · by_cases ht : P.thread w = P.thread i
    · have own : ∀ {N : World} (F : Execution P N), F.AtWriter → (F.Known r w i ↔ w ≤ i) := by
        intro N F hF
        have key : ∀ (p q : N.Line) (s : N.clock p) (t : N.clock q), p = q →
            (N.arr p q s ≤ t ↔ (s : ℝ) ≤ t) := by
          rintro p _ s t rfl
          rw [N.arr_self, WithTop.coe_le_coe]
          exact Iff.rfl
        rw [hF.known_iff hw, key _ _ _ _ (congrArg F.line ht), F.time_le_iff ht]
      rw [own E hA, own E' hA']
    · by_cases hk : E.Known r w i
      · exact iff_of_true hk ((hA'.known_iff hw i).2 (O.reaches w i ⟨ht, r, hw, hi, hk⟩).le)
      · exact iff_of_false hk ((hA'.known_iff hw i).not.2 (O.misses w i ⟨ht, r, hw, hi, hk⟩).not_ge)
  · intro w w' hw hw' _ _ h
    rw [hA.land_le_iff hw hw', E.time_le_iff (hP r _ _ hw hw')] at h
    rw [hA'.land_le_iff hw hw', E'.time_le_iff (hP r _ _ hw hw')]
    exact h

/-! ### The program of a pattern without helpers -/

namespace Pattern

variable {Q : Pattern}

variable (Q) in
/-- For an event `e`: `got` reads `m d e` and `put` writes `n e f` before the event, and `send` writes
`m e f` and `unseen` reads `n d e` after it. -/
inductive WOp
  | got (e d : Q.Event) (h : Q.Reaches d e)
  | put (e f : Q.Event) (h : Q.Misses e f)
  | send (e f : Q.Event) (h : Q.Reaches e f)
  | unseen (e d : Q.Event) (h : Q.Misses d e)

namespace WOp

/-- The corresponding operation of the program with helpers. -/
def toPOp : Q.WOp → Q.POp
  | got e d h => .got e d h
  | put e f h => .seen e f h
  | send e f h => .send e f h
  | unseen e d h => .unseen e d h

theorem toPOp_injective : Function.Injective (toPOp (Q := Q)) := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

instance : Finite Q.WOp := Finite.of_injective _ toPOp_injective

noncomputable instance : LinearOrder Q.WOp := LinearOrder.lift' toPOp toPOp_injective

end WOp

variable (Q) in
noncomputable def programAtWriter : Program where
  Thread := Q.Chain
  Reg := Q.PReg
  Op := Q.WOp
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread o := Q.chain o.toPOp.event
  act
    | .got e d h => .read (.m d e h)
    | .put e f h => .write (.n e f h) 1
    | .send e f h => .write (.m e f h) 1
    | .unseen e d h => .read (.n d e h)

variable (Q) in
def intendedAtWriter : Q.programAtWriter.Op → ℕ
  | .got .. => 1
  | _ => 0

theorem isWrite_send {w : Q.programAtWriter.Op} {e f : Q.Event} {hr : Q.Reaches e f}
    (h : Q.programAtWriter.IsWrite w (.m e f hr)) : w = WOp.send e f hr := by
  obtain ⟨v, h⟩ := h
  cases w with
  | send _ _ h' => cases h; rfl
  | _ => cases h

theorem isWrite_put {w : Q.programAtWriter.Op} {e f : Q.Event} {hm : Q.Misses e f}
    (h : Q.programAtWriter.IsWrite w (.n e f hm)) : w = WOp.put e f hm := by
  obtain ⟨v, h⟩ := h
  cases w with
  | put _ _ h' => cases h; rfl
  | _ => cases h

theorem written_once_atWriter (r : Q.programAtWriter.Reg) : ∃! w, Q.programAtWriter.IsWrite w r := by
  rcases r with ⟨e, f, h⟩ | ⟨e, f, h⟩
  exacts [⟨WOp.send e f h, ⟨1, rfl⟩, fun _ => isWrite_send⟩,
    ⟨WOp.put e f h, ⟨1, rfl⟩, fun _ => isWrite_put⟩]

theorem read_once_atWriter (r : Q.programAtWriter.Reg) : ∃! i, Q.programAtWriter.act i = .read r := by
  rcases r with ⟨e, f, h⟩ | ⟨e, f, h⟩
  · refine ⟨WOp.got f e h, rfl, fun i hi => ?_⟩
    cases i <;> cases hi; rfl
  · refine ⟨WOp.unseen f e h, rfl, fun i hi => ?_⟩
    cases i <;> cases hi; rfl

theorem value_eq_one_atWriter {w : Q.programAtWriter.Op} {r : Q.programAtWriter.Reg} {v : ℕ}
    (h : Q.programAtWriter.act w = .write r v) : v = 1 := by
  cases w <;> cases h <;> rfl

theorem singleWriter : Q.programAtWriter.SingleWriter := fun r _ _ h h' =>
  congrArg _ ((written_once_atWriter r).unique h h')

theorem card_op_atWriter : Nat.card Q.programAtWriter.Op =
    2 * (Nat.card {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} +
      Nat.card {x : Q.Event × Q.Event // Q.Misses x.1 x.2}) := by
  let R := {x : Q.Event × Q.Event // Q.Reaches x.1 x.2}
  let N := {x : Q.Event × Q.Event // Q.Misses x.1 x.2}
  have : Finite R := inferInstanceAs (Finite {x : Q.Event × Q.Event // Q.Reaches x.1 x.2})
  have : Finite N := inferInstanceAs (Finite {x : Q.Event × Q.Event // Q.Misses x.1 x.2})
  let e : Q.WOp ≃ (R ⊕ R) ⊕ N ⊕ N :=
    { toFun := fun o => match o with
        | .send e f h => .inl (.inl ⟨(e, f), h⟩)
        | .got e d h => .inl (.inr ⟨(d, e), h⟩)
        | .put e f h => .inr (.inl ⟨(e, f), h⟩)
        | .unseen e d h => .inr (.inr ⟨(d, e), h⟩)
      invFun := fun o => match o with
        | .inl (.inl x) => .send _ _ x.2
        | .inl (.inr x) => .got _ _ x.2
        | .inr (.inl x) => .put _ _ x.2
        | .inr (.inr x) => .unseen _ _ x.2
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ((_ | _) | _ | _) <;> rfl }
  have h : Nat.card Q.WOp = Nat.card ((R ⊕ R) ⊕ N ⊕ N) := Nat.card_congr e
  change Nat.card Q.WOp = 2 * (Nat.card R + Nat.card N)
  rw [h, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  ring

/-- Times for the events of a chain, between the operations before and after each of them. -/
theorem exists_eventTime_atWriter (E : Execution Q.programAtWriter M) (k : Q.Chain) :
    ∃ τ : Q.Event ×ₗ Fin 6 ×ₗ Q.Event → M.clock (E.line k),
      (∀ o, Q.programAtWriter.thread o = k → (τ (POp.key (WOp.toPOp o)) : ℝ) = E.time o) ∧
      StrictMonoOn τ ({x | ∃ o, Q.programAtWriter.thread o = k ∧ POp.key (WOp.toPOp o) = x} ∪
        {x | ∃ e, x = toLex (e, toLex (3, e))}) := by
  classical
  have hf : ∀ x, ∃ t : M.clock (E.line k),
      ∀ o, Q.programAtWriter.thread o = k → POp.key (WOp.toPOp o) = x → (t : ℝ) = E.time o := by
    intro x
    by_cases h : ∃ o, Q.programAtWriter.thread o = k ∧ POp.key (WOp.toPOp o) = x
    · obtain ⟨o, ho, rfl⟩ := h
      exact ⟨⟨E.time o, ho ▸ (E.time o).2⟩, fun o' _ h => by
        rw [WOp.toPOp_injective (POp.key_injective h)]⟩
    · exact ⟨Classical.arbitrary _, fun o ho hx => absurd ⟨o, ho, hx⟩ h⟩
  choose f hf using hf
  have : Finite (Q.Event ×ₗ Fin 6 ×ₗ Q.Event) :=
    inferInstanceAs (Finite (Q.Event × Fin 6 × Q.Event))
  let S : Set (Q.Event ×ₗ Fin 6 ×ₗ Q.Event) :=
    {x | ∃ o, Q.programAtWriter.thread o = k ∧ POp.key (WOp.toPOp o) = x}
  let T : Set (Q.Event ×ₗ Fin 6 ×ₗ Q.Event) := {x | ∃ e, x = toLex (e, toLex (3, e))}
  obtain ⟨g, hg, hgf⟩ := exists_strictMonoOn_extend S.toFinite.toFinset f (by
    simp only [Finite.coe_toFinset]
    rintro _ ⟨o, ho, rfl⟩ _ ⟨o', ho', rfl⟩ hlt
    have := E.time_lt o o' ⟨ho.trans ho'.symm, hlt⟩
    rw [← hf _ o ho rfl, ← hf _ o' ho' rfl] at this
    exact this) T.toFinite.toFinset
  simp only [Finite.coe_toFinset] at hg hgf
  exact ⟨g, fun o ho => by rw [hgf ⟨o, ho, rfl⟩]; exact hf _ o ho rfl, hg⟩

theorem occurs_of_possibleAtWriter (h : PossibleAtWriter M Q.programAtWriter Q.intendedAtWriter) :
    Occurs Q M := by
  obtain ⟨E, hA, hE⟩ := h
  choose τ hτ hmono using fun k => exists_eventTime_atWriter E k
  let mid (e : Q.Event) : Q.Event ×ₗ Fin 6 ×ₗ Q.Event := toLex (e, toLex (3, e))
  have before : ∀ (o : Q.programAtWriter.Op) (e : Q.Event), Q.programAtWriter.thread o = Q.chain e →
      POp.key (WOp.toPOp o) < mid e → (E.time o : ℝ) < τ (Q.chain e) (mid e) := fun o e ho hlt => by
    rw [← hτ _ o ho]; exact hmono _ (.inl ⟨o, ho, rfl⟩) (.inr ⟨e, rfl⟩) hlt
  have after : ∀ (o : Q.programAtWriter.Op) (e : Q.Event), Q.programAtWriter.thread o = Q.chain e →
      mid e < POp.key (WOp.toPOp o) → (τ (Q.chain e) (mid e) : ℝ) < E.time o := fun o e ho hlt => by
    rw [← hτ _ o ho]; exact hmono _ (.inr ⟨e, rfl⟩) (.inl ⟨o, ho, rfl⟩) hlt
  have lex : ∀ (e : Q.Event) (a b : Fin 6) (x y : Q.Event), a < b →
      (toLex (e, toLex (a, x)) : Q.Event ×ₗ Fin 6 ×ₗ Q.Event) < toLex (e, toLex (b, y)) :=
    fun e a b x y h => Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (.inl h)⟩)
  refine ⟨⟨E.line, fun e => τ (Q.chain e) (mid e), ?_, ?_, ?_⟩⟩
  · intro e f hef hlt
    have : ∀ k, Q.chain e = k → (τ (Q.chain e) (mid e) : ℝ) < τ k (mid f) := by
      rintro _ rfl
      exact hmono _ (.inr ⟨e, rfl⟩) (.inr ⟨f, rfl⟩) (Prod.Lex.toLex_lt_toLex.2 (.inl hlt))
    exact this _ hef
  · intro e f h
    have hk : E.Known (.m e f h) (WOp.send e f h) (WOp.got f e h) := by
      obtain ⟨w, hw, hb⟩ := (hE (WOp.got f e h) (.m e f h) rfl).exists_write one_ne_zero
      obtain rfl := isWrite_send ⟨_, hw⟩
      exact hb.resolve_left fun hb => Q.reaches_ne _ _ h hb.1
    have h1 : τ (Q.chain e) (mid e) < E.time (WOp.send e f h) :=
      after (WOp.send e f h) e rfl (lex _ _ _ _ _ (by decide))
    have h2 : E.time (WOp.got f e h) < τ (Q.chain f) (mid f) :=
      before (WOp.got f e h) f rfl (lex _ _ _ _ _ (by decide))
    exact ((M.arr_mono h1.le).trans ((hA.known_iff ⟨1, rfl⟩ _).1 hk)).trans_lt (WithTop.coe_lt_coe.2 h2)
  · intro e f h
    have hn : ¬ E.Known (.n e f h) (WOp.put e f h) (WOp.unseen f e h) := by
      rcases hE (WOp.unseen f e h) (.n e f h) rfl with ⟨w, hw, -⟩ | ⟨-, ⟨w, hw, -⟩ | ⟨-, hn⟩⟩
      · exact absurd (value_eq_one_atWriter hw) zero_ne_one
      · exact absurd (value_eq_one_atWriter hw) zero_ne_one
      · exact hn _ ⟨1, rfl⟩
    have h1 : E.time (WOp.put e f h) < τ (Q.chain e) (mid e) :=
      before (WOp.put e f h) e rfl (lex _ _ _ _ _ (by decide))
    have h2 : τ (Q.chain f) (mid f) < E.time (WOp.unseen f e h) :=
      after (WOp.unseen f e h) f rfl (lex _ _ _ _ _ (by decide))
    exact ((WithTop.coe_lt_coe.2 h2).trans (not_le.1 ((hA.known_iff ⟨1, rfl⟩ _).not.1 hn))).trans_le
      (M.arr_mono h1.le)

theorem possibleAtWriter_of_occurs (h : Occurs Q M) :
    PossibleAtWriter M Q.programAtWriter Q.intendedAtWriter := by
  obtain ⟨O⟩ := h
  obtain ⟨l, u, hlu, hchain, hreach, hmiss⟩ := exists_window O
  have hg : ∀ e, ∃ g : Fin 6 ×ₗ Q.Event → M.clock (O.line (Q.chain e)),
      StrictMono g ∧ ∀ x, l e < g x ∧ g x < u e := fun e => by
    have : Countable (Fin 6 ×ₗ Q.Event) := inferInstanceAs (Countable (Fin 6 × Q.Event))
    exact exists_strictMono_between ((hlu e).1.trans (hlu e).2)
  choose g hmono hg using hg
  let line : Q.programAtWriter.Thread → M.Line := O.line
  let time : ∀ o, M.clock (line (Q.programAtWriter.thread o)) := fun o => g _ (WOp.toPOp o).pos
  let E : Execution Q.programAtWriter M :=
    { line := line
      regLine := fun r => match r with
        | .m e _ _ | .n e _ _ => O.line (Q.chain e)
      time := time
      time_lt := by
        rintro o o' ⟨h1, h2⟩
        rcases Prod.Lex.toLex_lt_toLex.1 (POp.lt_iff.1 h2) with h | ⟨h, h'⟩
        · exact (show (g _ _ : ℝ) < u _ from (hg _ _).2).trans_le
            ((hchain _ _ h1 h).trans (show (l _ : ℝ) ≤ g _ _ from (hg _ _).1.le))
        · dsimp only at h h'
          change (g _ _ : ℝ) < g _ _
          rw [← h]
          exact hmono _ h'
      land_ne := fun r w w' hw hw' hne => absurd ((written_once_atWriter r).unique hw hw') hne }
  have hA : E.AtWriter := by
    rintro (⟨e, f, h⟩ | ⟨e, f, h⟩) w hw
    · obtain rfl := isWrite_send hw; rfl
    · obtain rfl := isWrite_put hw; rfl
  refine ⟨E, hA, fun i r hi => ?_⟩
  cases i with
  | put => cases hi
  | send => cases hi
  | got e d h =>
    cases hi
    refine Execution.returns_of_unique (E := E) (w := WOp.send d e h) rfl (fun w' hw' => isWrite_send hw')
      ((hA.known_iff ⟨1, rfl⟩ _).2 ?_)
    exact (M.arr_mono (hg d _).2.le).trans
      ((hreach d e h).le.trans (WithTop.coe_le_coe.2 (hg e _).1.le))
  | unseen e d h =>
    cases hi
    have hn : ¬ E.Known (.n d e h) (WOp.put d e h) (WOp.unseen e d h) :=
      (hA.known_iff ⟨1, rfl⟩ _).not.2 fun hle =>
        absurd (hle.trans (WithTop.coe_le_coe.2 (hg e _).2.le))
          ((hmiss d e h).trans_le (M.arr_mono (hg d _).1.le)).not_ge
    refine .inr ⟨fun w hw hb => ?_, .inr ⟨rfl, fun w hw => ?_⟩⟩
    · obtain rfl := isWrite_put hw
      exact absurd hb.1 (Q.misses_ne _ _ h)
    · obtain rfl := isWrite_put hw
      exact hn

theorem possibleAtWriter_iff_occurs :
    PossibleAtWriter M Q.programAtWriter Q.intendedAtWriter ↔ Occurs Q M :=
  ⟨occurs_of_possibleAtWriter, possibleAtWriter_of_occurs⟩

end Pattern

/-- Proposition 4.3, one direction at a time. -/
theorem possibleAtWriter_imp_iff_occurs_imp :
    (∀ (P : Program) (v : P.Op → ℕ), P.SingleWriter → PossibleAtWriter M P v → PossibleAtWriter M' P v) ↔
      ∀ Q : Pattern, Occurs Q M → Occurs Q M' := by
  constructor
  · exact fun h Q hQ => Pattern.possibleAtWriter_iff_occurs.1
      (h _ _ Pattern.singleWriter (Pattern.possibleAtWriter_iff_occurs.2 hQ))
  · intro h P v hP hv
    obtain ⟨Q, hQ, H⟩ := exists_pattern_atWriter hP hv
    exact H M' (h Q hQ)

/-- Proposition 4.3, the first statement. -/
theorem possibleAtWriter_iff_iff_occurs_iff :
    (∀ (P : Program) (v : P.Op → ℕ), P.SingleWriter →
      (PossibleAtWriter M P v ↔ PossibleAtWriter M' P v)) ↔ ∀ Q : Pattern, Occurs Q M ↔ Occurs Q M' := by
  simp only [iff_iff_implies_and_implies, forall_and, possibleAtWriter_imp_iff_occurs_imp]

end PhysicalMemory
