module

public import PhysicalMemory.AtWriter
public import PhysicalMemory.Greatest

/-!
# Release–acquire

Theorem 6.2 of the memory paper. For programs in which every register is written by at most one thread, the
outcomes consistent with release–acquire are those that are possible in some world, or in the greatest world,
with every register on the line of the thread that writes it.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {P : Program} {M : World} {v : P.Op → ℕ}

/-- Happens before. `rf` assigns to a read the write whose value it returns, or `none` for the initial
value. Only its values at reads matter. -/
def Program.HappensBefore (P : Program) (rf : P.Op → Option P.Op) : P.Op → P.Op → Prop :=
  Relation.TransGen fun a b => P.Before a b ∨ ((∃ r, P.act b = .read r) ∧ rf b = some a)

/-- The outcome is consistent with release–acquire: happens before is a strict partial order, and every read
is assigned the last of the writes to its register that happen before it, or the initial value if there is
none. The writes to one register are ordered by their thread. -/
def RAConsistent (P : Program) (v : P.Op → ℕ) : Prop :=
  ∃ rf : P.Op → Option P.Op, (∀ a, ¬ P.HappensBefore rf a a) ∧
    ∀ i r, P.act i = .read r →
      (∃ w, rf i = some w ∧ P.act w = .write r (v i) ∧
        ∀ w', P.IsWrite w' r → P.HappensBefore rf w' i → w' = w ∨ P.Before w' w) ∨
      (rf i = none ∧ v i = 0 ∧ ∀ w, P.IsWrite w r → ¬ P.HappensBefore rf w i)

/-- A signal that arrives strictly before the relay is sent arrives strictly earlier. -/
theorem World.arr_lt_of_arr_lt {p q r : M.Line} {s : M.clock p} {t : M.clock q} {u : M.clock r}
    (h : M.arr p q s < t) (h' : M.arr q r t ≤ u) : M.arr p r s < u := by
  obtain ⟨s', hs, hs'⟩ := M.exists_gt_arr_lt h
  have h1 := (M.arr_le_of_arr_le hs'.le r).trans h'
  exact (M.arr_lt hs (ne_top_of_le_ne_top WithTop.coe_ne_top ((M.arr_mono hs.le).trans h1))).trans_le h1

theorem PossibleAtWriter.raConsistent (hP : P.SingleWriter) (h : PossibleAtWriter M P v) :
    RAConsistent P v := by
  classical
  obtain ⟨E, hA, hE⟩ := h
  let Last (r : P.Reg) (i w : P.Op) : Prop := P.act w = .write r (v i) ∧ E.Known r w i ∧
    ∀ w', P.IsWrite w' r → E.Known r w' i → E.land r w' ≤ E.land r w
  let rf : P.Op → Option P.Op := fun i =>
    if h : ∃ w r, P.act i = .read r ∧ Last r i w then some h.choose else none
  have hrf : ∀ i r w, P.act i = .read r → rf i = some w → Last r i w := by
    intro i r w hi h
    by_cases h' : ∃ w r, P.act i = .read r ∧ Last r i w
    · obtain ⟨r', hr', hL⟩ := h'.choose_spec
      obtain rfl : r = r' := by rw [hi] at hr'; cases hr'; rfl
      rw [show rf i = some h'.choose from dite_eq_left h'] at h
      exact Option.some_injective _ h ▸ hL
    · rw [show rf i = none from dite_eq_right h'] at h; cases h
  -- whatever happens before an operation has arrived there
  have hstep : ∀ a b, P.HappensBefore rf a b → M.arr _ (E.line (P.thread b)) (E.time a) ≤ E.time b ∧
      (E.Precedes a b ∨ ((∃ r, P.IsWrite a r) ∧ ∃ r, P.act b = .read r)) := by
    have h1 : ∀ a b, (P.Before a b ∨ ((∃ r, P.act b = .read r) ∧ rf b = some a)) →
        M.arr _ (E.line (P.thread b)) (E.time a) ≤ E.time b ∧
          (E.Precedes a b ∨ ((∃ r, P.IsWrite a r) ∧ ∃ r, P.act b = .read r)) := by
      rintro a b (h | ⟨⟨r, hb⟩, h⟩)
      · exact ⟨(E.precedes_of_before h).le, .inl (E.precedes_of_before h)⟩
      · obtain ⟨h1, h2, -⟩ := hrf b r a hb h
        exact ⟨(hA.known_iff ⟨_, h1⟩ b).1 h2, .inr ⟨⟨r, _, h1⟩, r, hb⟩⟩
    intro a b h
    induction h with
    | single h => exact h1 _ _ h
    | tail _ h ih =>
      obtain ⟨h2, h3⟩ := h1 _ _ h
      refine ⟨(M.arr_le_of_arr_le ih.1 _).trans h2, ?_⟩
      rcases h3 with h3 | ⟨⟨r, hw⟩, -⟩
      · exact .inl ((M.arr_le_of_arr_le ih.1 _).trans_lt h3)
      · rcases ih.2 with h4 | ⟨-, r', hr'⟩
        · exact .inl (World.arr_lt_of_arr_lt h4 h2)
        · exact absurd hr' hw.not_read
  refine ⟨rf, fun a h => ?_, fun i r hi => ?_⟩
  · rcases (hstep a a h).2 with h | ⟨⟨r, h⟩, r', h'⟩
    exacts [E.not_precedes_self a h, h.not_read h']
  have hknown : ∀ w, P.IsWrite w r → P.HappensBefore rf w i → E.Known r w i := fun w hw h =>
    (hA.known_iff hw i).2 (hstep w i h).1
  have hown : ∀ w, P.IsWrite w r → P.Before w i → E.Known r w i := fun w hw h =>
    hknown w hw (.single (.inl h))
  by_cases hL : ∃ w r, P.act i = .read r ∧ Last r i w
  · refine .inl ⟨hL.choose, dite_eq_left hL, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hrf i r _ hi (dite_eq_left hL)
    refine ⟨h1, fun w' hw' h => ?_⟩
    have h4 := (hA.land_le_iff hw' ⟨_, h1⟩).1 (h3 w' hw' (hknown w' hw' h))
    have ht := hP r _ _ hw' ⟨_, h1⟩
    exact ((E.time_le_iff ht).1 h4).eq_or_lt.imp id fun h => ⟨ht, h⟩
  · refine .inr ⟨dite_eq_right hL, ?_⟩
    rcases hE i r hi with ⟨w, hw, hb, hn, -⟩ | ⟨-, ⟨w, h⟩ | ⟨h0, hn⟩⟩
    · exact absurd (hown w ⟨_, hw⟩ hb) hn
    · exact absurd ⟨w, r, hi, h⟩ hL
    · exact ⟨h0, fun w hw h => hn w hw (hknown w hw h)⟩

theorem RAConsistent.possible (hM : M.Hist = Posets) (hP : P.SingleWriter) (h : RAConsistent P v) :
    PossibleAtWriter M P v := by
  obtain ⟨rf, hirr, hrf⟩ := h
  rcases isEmpty_or_nonempty P.Op with he | he
  · exact ⟨.atWriter hP (fun _ => M.nonempty.some) (fun o => (he.false o).elim) (fun o => (he.false o).elim),
      Execution.atWriter_atWriter _ _ _ _, fun i => (he.false i).elim⟩
  have hb : ∀ {a b}, P.Before a b → P.HappensBefore rf a b := fun h => .single (.inl h)
  let H : History :=
    { Chain := P.Thread
      Event := P.Op
      finite := inferInstance
      nonempty := he
      chain := P.thread
      lt := P.HappensBefore rf
      irrefl := hirr
      trans_chain := fun _ _ _ _ _ h h' => h.trans h'
      total_chain := fun a b h hne => (lt_or_gt_of_ne hne).imp (fun h' => hb ⟨h, h'⟩) fun h' => hb ⟨h.symm, h'⟩ }
  obtain ⟨O⟩ : H ∈ M.Hist := hM ▸ fun _ _ _ h h' => h.trans h'
  let E : Execution P M := .atWriter hP O.line O.time fun o o' h => O.time_lt o o' h.1 (hb h)
  have hA : E.AtWriter := Execution.atWriter_atWriter _ _ _ _
  have hknown : ∀ {r w i}, P.IsWrite w r → P.act i = .read r → (E.Known r w i ↔ P.HappensBefore rf w i) := by
    intro r w i hw hi
    rw [hA.known_iff hw i]
    constructor
    · intro h
      by_contra hn
      exact (O.lt_arr (e := w) (f := i) (fun h => hw.not_read (h ▸ hi)) hn).not_ge h
    · exact fun h => ((O.arr_lt_iff w i).2 h).le
  refine ⟨E, hA, fun i r hi => .inr ⟨fun w hw h => (hknown hw hi).2 (hb h), ?_⟩⟩
  rcases hrf i r hi with ⟨w, h1, h2, h3⟩ | ⟨-, h0, hn⟩
  · refine .inl ⟨w, h2, (hknown ⟨_, h2⟩ hi).2 (.single (.inr ⟨⟨r, hi⟩, h1⟩)), fun w' hw' h => ?_⟩
    change E.land r w' ≤ E.land r w
    rw [hA.land_le_iff hw' ⟨_, h2⟩, E.time_le_iff (hP r _ _ hw' ⟨_, h2⟩)]
    exact (h3 w' hw' ((hknown hw' hi).1 h)).elim le_of_eq fun h => h.2.le
  · exact .inr ⟨h0, fun w hw h => hn w hw ((hknown hw hi).1 h)⟩

/-- Theorem 6.2. The second statement is for the greatest world. -/
theorem raConsistent_iff (hP : P.SingleWriter) :
    (RAConsistent P v ↔ ∃ M : World, PossibleAtWriter M P v) ∧
      ∀ M : World, M.Hist = Posets → (RAConsistent P v ↔ PossibleAtWriter M P v) := by
  have h : ∀ M : World, M.Hist = Posets → (RAConsistent P v ↔ PossibleAtWriter M P v) := fun M hM =>
    ⟨fun h => h.possible hM hP, fun h => h.raConsistent hP⟩
  obtain ⟨M, hM, -⟩ := exists_greatest
  exact ⟨⟨fun h' => ⟨M, (h M hM).1 h'⟩, fun ⟨_, h'⟩ => h'.raConsistent hP⟩, h⟩

end PhysicalMemory
