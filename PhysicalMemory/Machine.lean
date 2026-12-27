module

public import PhysicalMemory.Trace
public import Mathlib.Logic.Relation
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# The buffer machine

The model of x86-TSO, restricted to reads and writes, as a machine with a buffer for every thread. We show
that its outcomes are those of a *schedule*, which gives every operation a time and every write a time at
which it moves to the memory.
-/

@[expose] public section

namespace PhysicalMemory

open Set Classical

/-! ### The machine -/

/-- The state of the machine: the operations that were performed, the buffer of every thread with the newest
write first, and the memory. -/
structure TSOState (P : Program) where
  done : Set P.Op
  buf : P.Thread → List P.Op
  mem : P.Reg → ℕ

/-- At first all buffers are empty, and all registers hold `0`. -/
def TSOState.init (P : Program) : TSOState P := ⟨∅, fun _ => [], fun _ => 0⟩

/-- What a read of `r` by the thread `p` returns: the value of the newest write to `r` in the buffer of `p`,
and the value in the memory if there is none. -/
def TSOState.Reads {P : Program} (σ : TSOState P) (p : P.Thread) (r : P.Reg) (a : ℕ) : Prop :=
  (∃ w l l', σ.buf p = l ++ w :: l' ∧ P.act w = .write r a ∧ ∀ w' ∈ l, ¬ P.IsWrite w' r) ∨
    ((∀ w ∈ σ.buf p, ¬ P.IsWrite w r) ∧ a = σ.mem r)

/-- A step of the machine. The reads return the values given by `v`. -/
inductive TSOStep (P : Program) (v : P.Op → ℕ) : TSOState P → TSOState P → Prop
  /-- A thread performs its next operation, a write, and appends it to its buffer. -/
  | write (σ : TSOState P) (w : P.Op) (r : P.Reg) (a : ℕ) (hw : P.act w = .write r a) (hd : w ∉ σ.done)
      (hb : ∀ o, P.Before o w → o ∈ σ.done) :
      TSOStep P v σ ⟨insert w σ.done, Function.update σ.buf (P.thread w) (w :: σ.buf (P.thread w)), σ.mem⟩
  /-- A thread performs its next operation, a read. -/
  | read (σ : TSOState P) (i : P.Op) (r : P.Reg) (hi : P.act i = .read r) (hd : i ∉ σ.done)
      (hb : ∀ o, P.Before o i → o ∈ σ.done) (h : σ.Reads (P.thread i) r (v i)) :
      TSOStep P v σ ⟨insert i σ.done, σ.buf, σ.mem⟩
  /-- The oldest write in a buffer is moved to the memory. -/
  | flush (σ : TSOState P) (p : P.Thread) (l : List P.Op) (w : P.Op) (r : P.Reg) (a : ℕ)
      (h : σ.buf p = l ++ [w]) (hw : P.act w = .write r a) :
      TSOStep P v σ ⟨σ.done, Function.update σ.buf p l, Function.update σ.mem r a⟩

/-- The outcome `v` is possible under x86-TSO. -/
def PossibleTSO (P : Program) (v : P.Op → ℕ) : Prop :=
  ∃ σ : TSOState P, Relation.ReflTransGen (TSOStep P v) (.init P) σ ∧ ∀ o, o ∈ σ.done

/-! ### The value of a read -/

/-- The rule for reads, where `K` are the writes that the read `i` knows, and `le` is their order. -/
def ReadsValue (P : Program) (i : P.Op) (r : P.Reg) (a : ℕ) (K : P.Op → Prop) (le : P.Op → P.Op → Prop) :
    Prop :=
  (∃ w, P.act w = .write r a ∧ P.Before w i ∧ ¬ K w ∧
    ∀ w', P.IsWrite w' r → P.Before w' i → ¬ K w' → w' ≤ w) ∨
  ((∀ w, P.IsWrite w r → P.Before w i → K w) ∧
    ((∃ w, P.act w = .write r a ∧ K w ∧ ∀ w', P.IsWrite w' r → K w' → le w' w) ∨
      (a = 0 ∧ ∀ w, P.IsWrite w r → ¬ K w)))

variable {P : Program} {v : P.Op → ℕ}

theorem ReadsValue.congr {i : P.Op} {r : P.Reg} {a : ℕ} {K K' : P.Op → Prop} {le le' : P.Op → P.Op → Prop}
    (hK : ∀ w, P.IsWrite w r → (K w ↔ K' w))
    (hle : ∀ w w', P.IsWrite w r → P.IsWrite w' r → K w → K w' → le w w' → le' w w')
    (h : ReadsValue P i r a K le) : ReadsValue P i r a K' le' := by
  rcases h with ⟨w, hw, hb, hn, hmax⟩ | ⟨hown, ⟨w, hw, hkw, hmax⟩ | ⟨h0, hn⟩⟩
  · exact .inl ⟨w, hw, hb, fun h => hn ((hK w ⟨_, hw⟩).2 h),
      fun w' hw' hb' hn' => hmax w' hw' hb' fun h => hn' ((hK w' hw').1 h)⟩
  · exact .inr ⟨fun w' hw' hb' => (hK w' hw').1 (hown w' hw' hb'), .inl ⟨w, hw, (hK w ⟨_, hw⟩).1 hkw,
      fun w' hw' hk' => hle w' w hw' ⟨_, hw⟩ ((hK w' hw').2 hk') hkw (hmax w' hw' ((hK w' hw').2 hk'))⟩⟩
  · exact .inr ⟨fun w' hw' hb' => (hK w' hw').1 (hown w' hw' hb'),
      .inr ⟨h0, fun w' hw' hk' => hn w' hw' ((hK w' hw').2 hk')⟩⟩

/-! ### States and times -/

/-- The state after the operations `I` were performed and the writes `F` were moved to the memory, in the
order `le`. -/
structure Matches (σ : TSOState P) (I F : P.Op → Prop) (le : P.Op → P.Op → Prop) : Prop where
  done : ∀ o, o ∈ σ.done ↔ I o
  sorted : ∀ p, (σ.buf p).Pairwise (· > ·)
  mem_buf : ∀ p w, w ∈ σ.buf p ↔ P.thread w = p ∧ (∃ r, P.IsWrite w r) ∧ I w ∧ ¬ F w
  mem : ∀ r, (∃ w, P.act w = .write r (σ.mem r) ∧ F w ∧ ∀ w', P.IsWrite w' r → F w' → le w' w) ∨
    (σ.mem r = 0 ∧ ∀ w, P.IsWrite w r → ¬ F w)

namespace Matches

variable {σ : TSOState P} {I F I' F' : P.Op → Prop} {le le' : P.Op → P.Op → Prop}

theorem init (hI : ∀ o, ¬ I o) (hF : ∀ w r, P.IsWrite w r → ¬ F w) : Matches (.init P) I F le where
  done o := ⟨fun h => h.elim, fun h => (hI o h).elim⟩
  sorted _ := .nil
  mem_buf _ w := ⟨fun h => absurd h List.not_mem_nil, fun h => (hI w h.2.2.1).elim⟩
  mem r := .inr ⟨rfl, fun w h => hF w r h⟩

theorem congr (h : Matches σ I F le) (hI : ∀ o, I o ↔ I' o) (hF : ∀ w r, P.IsWrite w r → (F w ↔ F' w))
    (hle : ∀ w w', F w → F w' → le w w' → le' w w') : Matches σ I' F' le' where
  done o := (h.done o).trans (hI o)
  sorted := h.sorted
  mem_buf p w := (h.mem_buf p w).trans (and_congr_right fun _ => and_congr_right fun ⟨r, hr⟩ =>
    and_congr (hI w) (hF w r hr).not)
  mem r := (h.mem r).imp
    (fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, (hF w r ⟨_, h1⟩).1 h2, fun w' h4 h5 =>
      hle _ _ ((hF w' r h4).2 h5) h2 (h3 w' h4 ((hF w' r h4).2 h5))⟩)
    fun ⟨h1, h2⟩ => ⟨h1, fun w hw h' => h2 w hw ((hF w r hw).2 h')⟩

/-- The machine and the rule for reads give the same values. -/
theorem reads_iff (h : Matches σ I F le) {i : P.Op} (hb : ∀ o, P.Before o i → I o)
    (hI : ∀ o, P.thread o = P.thread i → I o → o < i) (r : P.Reg) (a : ℕ)
    (hle : ∀ w w', P.IsWrite w r → P.IsWrite w' r → F w → F w' → le w w' → le w' w → w = w') :
    σ.Reads (P.thread i) r a ↔ ReadsValue P i r a F le := by
  have hmem : ∀ w, P.IsWrite w r → (w ∈ σ.buf (P.thread i) ↔ P.Before w i ∧ ¬ F w) := fun w hw => by
    rw [h.mem_buf]
    exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨⟨h1, hI w h1 h3⟩, h4⟩, fun ⟨h1, h2⟩ => ⟨h1.1, ⟨r, hw⟩, hb w h1, h2⟩⟩
  constructor
  · rintro (⟨w, l, l', hl, hw, hn⟩ | ⟨hn, ha⟩)
    · have hs := h.sorted (P.thread i)
      have h1 := (hmem w ⟨_, hw⟩).1 (by rw [hl]; simp)
      refine .inl ⟨w, hw, h1.1, h1.2, fun w' hw' hb' hF' => ?_⟩
      have h2 := (hmem w' hw').2 ⟨hb', hF'⟩
      rw [hl] at h2 hs
      rcases List.mem_append.1 h2 with h2 | h2
      · exact absurd hw' (hn w' h2)
      · rcases List.mem_cons.1 h2 with rfl | h2
        · exact le_rfl
        · exact ((List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 w' h2).le
    · refine .inr ⟨fun w hw hb' => ?_, ?_⟩
      · by_contra hF
        exact hn w ((hmem w hw).2 ⟨hb', hF⟩) hw
      · rw [ha]
        exact (h.mem r).imp (fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2, h3⟩) id
  · rintro (⟨w, hw, hb', hF, hmax⟩ | ⟨hown, h'⟩)
    · obtain ⟨l, l', hl⟩ := List.append_of_mem ((hmem w ⟨_, hw⟩).2 ⟨hb', hF⟩)
      refine .inl ⟨w, l, l', hl, hw, fun w' hw' hw'' => ?_⟩
      have h1 := (hmem w' hw'').1 (by rw [hl]; exact List.mem_append_left _ hw')
      have hs := h.sorted (P.thread i)
      rw [hl] at hs
      exact absurd (hmax w' hw'' h1.1 h1.2) ((List.pairwise_append.1 hs).2.2 w' hw' w (by simp)).not_ge
    · refine .inr ⟨fun w hw hw' => ?_, ?_⟩
      · have h1 := (hmem w hw').1 hw
        exact h1.2 (hown w hw' h1.1)
      · rcases h' with ⟨w, h1, h2, h3⟩ | ⟨ha, hn⟩ <;> rcases h.mem r with ⟨w', h4, h5, h6⟩ | ⟨h4, h5⟩
        · obtain rfl := hle w w' ⟨_, h1⟩ ⟨_, h4⟩ h2 h5 (h6 w ⟨_, h1⟩ h2) (h3 w' ⟨_, h4⟩ h5)
          exact (Action.write.inj (h1.symm.trans h4)).2
        · exact absurd h2 (h5 w ⟨_, h1⟩)
        · exact absurd h5 (hn w' ⟨_, h4⟩)
        · rw [ha, h4]

theorem read (h : Matches σ I F le) {i : P.Op} {r : P.Reg} (hi : P.act i = .read r) :
    Matches ⟨insert i σ.done, σ.buf, σ.mem⟩ (fun o => I o ∨ o = i) F le where
  done o := by
    change o = i ∨ o ∈ σ.done ↔ _
    rw [h.done, or_comm]
  sorted := h.sorted
  mem_buf p w := (h.mem_buf p w).trans (and_congr_right fun _ => and_congr_right fun ⟨_, hr⟩ =>
    and_congr_left' (or_iff_left (by rintro rfl; exact hr.not_read hi)).symm)
  mem := h.mem

theorem write (h : Matches σ I F le) {w : P.Op} {r : P.Reg} (hw : P.IsWrite w r) (hF : ¬ F w)
    (hI : ∀ o, P.thread o = P.thread w → I o → o < w) :
    Matches ⟨insert w σ.done, Function.update σ.buf (P.thread w) (w :: σ.buf (P.thread w)), σ.mem⟩
      (fun o => I o ∨ o = w) F le where
  done o := by
    change o = w ∨ o ∈ σ.done ↔ _
    rw [h.done, or_comm]
  sorted p := by
    by_cases hp : p = P.thread w
    · subst hp
      simp only [Function.update_self]
      exact List.pairwise_cons.2 ⟨fun w' hw' => by
        obtain ⟨h1, _, h3, _⟩ := (h.mem_buf _ w').1 hw'; exact hI w' h1 h3, h.sorted _⟩
    · simp only [Function.update_of_ne hp]; exact h.sorted p
  mem_buf p w' := by
    by_cases hp : p = P.thread w
    · subst hp
      simp only [Function.update_self, List.mem_cons, h.mem_buf]
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4⟩)
        exacts [⟨rfl, ⟨r, hw⟩, .inr rfl, hF⟩, ⟨h1, h2, .inl h3, h4⟩]
      · rintro ⟨h1, h2, h3 | h3, h4⟩
        exacts [.inr ⟨h1, h2, h3, h4⟩, .inl h3]
    · simp only [Function.update_of_ne hp, h.mem_buf]
      exact and_congr_right fun h1 => and_congr_right fun _ => and_congr_left' (or_iff_left (by
        rintro rfl; exact hp h1.symm)).symm
  mem := h.mem

/-- The oldest write is after all others in the list. -/
theorem flush (h : Matches σ I F le) {p : P.Thread} {l : List P.Op} {w : P.Op} {r : P.Reg} {a : ℕ}
    (hl : σ.buf p = l ++ [w]) (hw : P.act w = .write r a)
    (hle : ∀ w w', F w → F w' → le w w' → le' w w') (hle' : ∀ w', P.IsWrite w' r → F w' ∨ w' = w → le' w' w) :
    Matches ⟨σ.done, Function.update σ.buf p l, Function.update σ.mem r a⟩ I (fun o => F o ∨ o = w) le' where
  done := h.done
  sorted q := by
    by_cases hq : q = p
    · subst hq
      simp only [Function.update_self]
      have hs := h.sorted q
      rw [hl] at hs
      exact (List.pairwise_append.1 hs).1
    · simp only [Function.update_of_ne hq]; exact h.sorted q
  mem_buf q w' := by
    have hwp := (h.mem_buf p w).1 (by rw [hl]; simp)
    by_cases hq : q = p
    · subst hq
      have hs := h.sorted q
      have h1 := h.mem_buf q w'
      rw [hl] at hs h1
      have h2 : w' ∈ l → w' ≠ w := fun h' => ((List.pairwise_append.1 hs).2.2 w' h' w (by simp)).ne'
      simp only [Function.update_self]
      rw [List.mem_append, List.mem_singleton] at h1
      constructor
      · intro h'
        obtain ⟨h3, h4, h5, h6⟩ := h1.1 (.inl h')
        exact ⟨h3, h4, h5, not_or.2 ⟨h6, h2 h'⟩⟩
      · rintro ⟨h3, h4, h5, h6⟩
        obtain ⟨h6, h7⟩ := not_or.1 h6
        exact (h1.2 ⟨h3, h4, h5, h6⟩).resolve_right h7
    · simp only [Function.update_of_ne hq, h.mem_buf]
      exact and_congr_right fun h1 => and_congr_right fun _ => and_congr_right fun _ => not_congr
        (or_iff_left (by rintro rfl; exact hq (h1.symm.trans hwp.1))).symm
  mem r' := by
    by_cases hr : r' = r
    · subst hr
      simp only [Function.update_self]
      exact .inl ⟨w, hw, .inr rfl, hle'⟩
    · simp only [Function.update_of_ne hr]
      have hne : ∀ w', P.IsWrite w' r' → w' ≠ w := by
        rintro _ h' rfl; exact hr (h'.reg_eq ⟨_, hw⟩)
      refine (h.mem r').imp (fun ⟨w', h1, h2, h3⟩ => ⟨w', h1, .inl h2, fun w'' h4 h5 => ?_⟩)
        fun ⟨h1, h2⟩ => ⟨h1, fun w' h3 h4 => h4.elim (h2 w' h3) (hne w' h3)⟩
      have h6 := h5.resolve_right (hne w'' h4)
      exact hle _ _ h6 h2 (h3 w'' h4 h6)

end Matches

/-! ### Schedules -/

/-- Different times for all operations, and a later time for every write, at which it is moved to the memory.
The writes of one thread are moved in order. The time `flush i` of a read has no meaning. -/
structure Schedule (P : Program) where
  issue : P.Op → ℕ
  flush : P.Op → ℕ
  issue_lt : ∀ o o', P.Before o o' → issue o < issue o'
  issue_inj : Function.Injective issue
  lt_flush : ∀ w r, P.IsWrite w r → issue w < flush w
  flush_lt : ∀ w w' r r', P.IsWrite w r → P.IsWrite w' r' → P.Before w w' → flush w < flush w'
  flush_inj : Function.Injective flush
  flush_ne : ∀ w i, flush w ≠ issue i

/-- The reads return the values given by `v`. A write is known after it is moved to the memory. -/
def Schedule.Produces (S : Schedule P) (v : P.Op → ℕ) : Prop :=
  ∀ i r, P.act i = .read r → ReadsValue P i r (v i) (fun w => S.flush w < S.issue i) (S.flush · ≤ S.flush ·)

theorem Schedule.before (S : Schedule P) {o i : P.Op} (h : P.thread o = P.thread i)
    (h' : S.issue o < S.issue i) : o < i := by
  rcases lt_trichotomy o i with h1 | rfl | h1
  exacts [h1, absurd h' (lt_irrefl _), absurd (S.issue_lt i o ⟨h.symm, h1⟩) h'.not_gt]

/-- The machine can follow a schedule. -/
theorem Schedule.possibleTSO (S : Schedule P) (hS : S.Produces v) : PossibleTSO P v := by
  have key : ∀ n, ∃ σ, Relation.ReflTransGen (TSOStep P v) (.init P) σ ∧
      Matches σ (S.issue · < n) (S.flush · < n) (S.flush · ≤ S.flush ·) := by
    intro n
    induction n with
    | zero => exact ⟨_, .refl, .init (fun o => Nat.not_lt_zero _) fun w _ _ => Nat.not_lt_zero _⟩
    | succ n ih =>
      obtain ⟨σ, hσ, h⟩ := ih
      by_cases hn : ∃ o, S.issue o = n
      · obtain ⟨o, rfl⟩ := hn
        have h1 : ∀ o', S.issue o' < S.issue o ∨ o' = o ↔ S.issue o' < S.issue o + 1 := fun o' => by
          rw [Nat.lt_succ_iff, le_iff_lt_or_eq, S.issue_inj.eq_iff]
        have h2 : ∀ w r, P.IsWrite w r → (S.flush w < S.issue o ↔ S.flush w < S.issue o + 1) :=
          fun w _ _ => by rw [Nat.lt_succ_iff, le_iff_lt_or_eq, or_iff_left (S.flush_ne w o)]
        have hd : o ∉ σ.done := fun h' => lt_irrefl _ ((h.done o).1 h')
        have hb : ∀ o', P.Before o' o → o' ∈ σ.done := fun o' h' => (h.done o').2 (S.issue_lt _ _ h')
        cases ho : P.act o with
        | write r a =>
          refine ⟨_, hσ.tail (.write σ o r a ho hd hb), ?_⟩
          exact (h.write ⟨_, ho⟩ (S.lt_flush o r ⟨_, ho⟩).not_gt fun o' h' h'' => S.before h' h'').congr
            h1 h2 fun _ _ _ _ => id
        | read r =>
          refine ⟨_, hσ.tail (.read σ o r ho hd hb ?_), (h.read ho).congr h1 h2 fun _ _ _ _ => id⟩
          exact (h.reads_iff (fun o' h' => S.issue_lt _ _ h') (fun o' h' h'' => S.before h' h'')
            r _ fun w w' _ _ _ _ h1 h2 => S.flush_inj (le_antisymm h1 h2)).2 (hS o r ho)
      · have h1 : ∀ o', S.issue o' < n ↔ S.issue o' < n + 1 := fun o' => by
          rw [Nat.lt_succ_iff, le_iff_lt_or_eq, or_iff_left fun h => hn ⟨o', h⟩]
        by_cases hw : ∃ w r, P.IsWrite w r ∧ S.flush w = n
        · obtain ⟨w, r, ⟨a, hw⟩, rfl⟩ := hw
          have hmem := (h.mem_buf (P.thread w) w).2 ⟨rfl, ⟨r, a, hw⟩, S.lt_flush w r ⟨a, hw⟩, lt_irrefl _⟩
          obtain ⟨l, l', hl⟩ := List.append_of_mem hmem
          -- there is no older write in the buffer
          have hl' : l' = [] := by
            refine List.eq_nil_iff_forall_not_mem.2 fun w' hw' => ?_
            have hs := h.sorted (P.thread w)
            have h3 := (h.mem_buf (P.thread w) w').1 (by rw [hl]; simp [hw'])
            rw [hl] at hs
            obtain ⟨h4, ⟨r', h5⟩, -, h6⟩ := h3
            exact h6 (S.flush_lt w' w r' r h5 ⟨a, hw⟩
              ⟨h4, (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 w' hw'⟩)
          subst hl'
          refine ⟨_, hσ.tail (.flush σ _ l w r a hl hw), (h.flush hl hw (fun _ _ _ _ => id) ?_).congr h1
            (fun w' _ _ => ?_) fun _ _ _ _ => id⟩
          · rintro w' - (h' | rfl)
            exacts [h'.le, le_rfl]
          · rw [Nat.lt_succ_iff, le_iff_lt_or_eq, S.flush_inj.eq_iff]
        · refine ⟨σ, hσ, h.congr h1 (fun w r h' => ?_) fun _ _ _ _ => id⟩
          rw [Nat.lt_succ_iff, le_iff_lt_or_eq, or_iff_left fun h => hw ⟨w, r, h', h⟩]
  obtain ⟨N, hN⟩ := (Set.finite_range S.issue).bddAbove
  obtain ⟨σ, hσ, h⟩ := key (N + 1)
  exact ⟨σ, hσ, fun o => (h.done o).2 (Nat.lt_succ_iff.2 (hN ⟨o, rfl⟩))⟩

/-- A schedule from times in any linear order, where the times need not be different. At equal times, writes
are moved to the memory first. -/
theorem exists_schedule {T : Type*} [LinearOrder T] (a b : P.Op → T)
    (ha : ∀ o o', P.Before o o' → a o ≤ a o') (hab : ∀ w r, P.IsWrite w r → a w < b w)
    (hb : ∀ w w' r r', P.IsWrite w r → P.IsWrite w' r' → P.Before w w' → b w ≤ b w') :
    ∃ S : Schedule P, (∀ w i, S.flush w < S.issue i ↔ b w ≤ a i) ∧ ∀ w w', b w < b w' → S.flush w < S.flush w' := by
  have := Fintype.ofFinite P.Op
  let key : P.Op ⊕ P.Op → T ×ₗ (Bool ×ₗ P.Op) := Sum.elim (fun o => toLex (a o, toLex (true, o)))
    fun w => toLex (b w, toLex (false, w))
  have hinj : Function.Injective key := by
    rintro (o | o) (o' | o') h <;>
      simp only [key, Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    · rw [h.2.2]
    · exact absurd h.2.1 (by decide)
    · exact absurd h.2.1 (by decide)
    · rw [h.2.2]
  let n : P.Op ⊕ P.Op → ℕ := fun x => (Finset.univ.filter fun y => key y < key x).card
  have hlt : ∀ {x y}, key x < key y → n x < n y := fun {x y} h => Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.trans h) |>.2
        ⟨x, by simpa using h, by simp⟩)
  have hiff : ∀ {x y}, n x < n y ↔ key x < key y := fun {x y} => ⟨fun h => by
    rcases lt_trichotomy (key x) (key y) with h' | h' | h'
    exacts [h', absurd h (by rw [hinj h']; exact lt_irrefl _), absurd (hlt h') h.not_gt], hlt⟩
  have hn : Function.Injective n := fun x y h => by
    rcases lt_trichotomy (key x) (key y) with h' | h' | h'
    exacts [absurd h (hlt h').ne, hinj h', absurd h (hlt h').ne']
  refine ⟨{ issue := fun o => n (.inl o)
            flush := fun w => n (.inr w)
            issue_lt := fun o o' h => hlt ?_
            issue_inj := hn.comp Sum.inl_injective
            lt_flush := fun w r h => hlt (Prod.Lex.toLex_lt_toLex.2 (.inl (hab w r h)))
            flush_lt := fun w w' r r' h h' h'' => hlt ?_
            flush_inj := hn.comp Sum.inr_injective
            flush_ne := fun w i h => Sum.inr_ne_inl (hn h) }, fun w i => ?_, fun w w' h => ?_⟩
  · exact Prod.Lex.toLex_lt_toLex.2 ((ha o o' h).lt_or_eq.imp_right fun h' =>
      ⟨h', Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, h.2⟩)⟩)
  · exact Prod.Lex.toLex_lt_toLex.2 ((hb w w' r r' h h' h'').lt_or_eq.imp_right fun h1 =>
      ⟨h1, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, h''.2⟩)⟩)
  · refine hiff.trans (Prod.Lex.toLex_lt_toLex.trans ⟨fun h => h.elim le_of_lt fun h => h.1.le, fun h =>
      h.lt_or_eq.imp_right fun h' => ⟨h', Prod.Lex.toLex_lt_toLex.2 (.inl Bool.false_lt_true)⟩⟩)
  · exact hlt (Prod.Lex.toLex_lt_toLex.2 (.inl h))

/-- Every outcome of the machine is that of a schedule. -/
theorem PossibleTSO.exists_schedule (h : PossibleTSO P v) : ∃ S : Schedule P, S.Produces v := by
  obtain ⟨σ, hσ, hdone⟩ := h
  -- times for the steps so far, where `⊤` means not yet
  have key : ∃ (n : ℕ) (a b : P.Op → WithTop ℕ),
      Matches σ (a · ≠ ⊤) (b · ≠ ⊤) (b · ≤ b ·) ∧ (∀ o, a o ≠ ⊤ → a o < n) ∧ (∀ w, b w ≠ ⊤ → b w < n) ∧
      (∀ o o', P.Before o o' → a o ≤ a o') ∧ (∀ w, a w ≠ ⊤ → a w < b w) ∧ (∀ w, a w = ⊤ → b w = ⊤) ∧
      (∀ w w' r r', P.IsWrite w r → P.IsWrite w' r' → P.Before w w' → b w ≤ b w') ∧
      (∀ w w', b w = b w' → b w ≠ ⊤ → w = w') ∧ (∀ w i, b w = a i → a i = ⊤) ∧
      ∀ i r, P.act i = .read r → a i ≠ ⊤ → ReadsValue P i r (v i) (fun w => b w < a i) (b · ≤ b ·) := by
    clear hdone
    induction hσ with
    | refl =>
      exact ⟨0, fun _ => ⊤, fun _ => ⊤, .init (fun _ h => h rfl) fun _ _ _ h => h rfl, by simp, by simp, by simp,
        by simp, by simp, by simp, by simp, by simp, by simp⟩
    | tail _ hs ih =>
      obtain ⟨n, a, b, h, h1, h2, h3, h4, h4', h5, h6, h7, h8⟩ := ih
      have hN : ∀ {x : WithTop ℕ}, x < n → x < (n + 1 : ℕ) := fun h =>
        h.trans (WithTop.coe_lt_coe.2 (Nat.lt_succ_self n))
      have hnN : (n : WithTop ℕ) < (n + 1 : ℕ) := WithTop.coe_lt_coe.2 (Nat.lt_succ_self n)
      have hnt : (n : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
      -- what performing the operation `o` at the time `n` does to the times
      have hperf : ∀ {σ'} o, a o = ⊤ → (∀ o', P.Before o' o → a o' ≠ ⊤) →
          Matches σ' (fun x => a x ≠ ⊤ ∨ x = o) (b · ≠ ⊤) (b · ≤ b ·) →
          (∀ r, P.act o = .read r → ReadsValue P o r (v o) (b · ≠ ⊤) (b · ≤ b ·)) →
          ∃ (n : ℕ) (a b : P.Op → WithTop ℕ),
            Matches σ' (a · ≠ ⊤) (b · ≠ ⊤) (b · ≤ b ·) ∧ (∀ o, a o ≠ ⊤ → a o < n) ∧ (∀ w, b w ≠ ⊤ → b w < n) ∧
            (∀ o o', P.Before o o' → a o ≤ a o') ∧ (∀ w, a w ≠ ⊤ → a w < b w) ∧ (∀ w, a w = ⊤ → b w = ⊤) ∧
            (∀ w w' r r', P.IsWrite w r → P.IsWrite w' r' → P.Before w w' → b w ≤ b w') ∧
            (∀ w w', b w = b w' → b w ≠ ⊤ → w = w') ∧ (∀ w i, b w = a i → a i = ⊤) ∧
            ∀ i r, P.act i = .read r → a i ≠ ⊤ →
              ReadsValue P i r (v i) (fun w => b w < a i) (b · ≤ b ·) := by
        intro σ' o ho hb hm hr
        have e1 : Function.update a o (n : WithTop ℕ) o = n := Function.update_self ..
        have e2 : ∀ {x}, x ≠ o → Function.update a o (n : WithTop ℕ) x = a x := fun h => Function.update_of_ne h ..
        refine ⟨n + 1, Function.update a o n, b, hm.congr (fun x => ?_) (fun _ _ _ => Iff.rfl) fun _ _ _ _ => id,
          fun x hx => ?_, fun w hw => hN (h2 w hw), fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_, h5, h6,
          fun w i hw => ?_, fun i r hi hai => ?_⟩
        · by_cases hx : x = o
          · subst hx; rw [e1]; exact ⟨fun _ => hnt, fun _ => .inr rfl⟩
          · rw [e2 hx]; exact or_iff_left hx
        · by_cases hx' : x = o
          · subst hx'; rw [e1]; exact hnN
          · rw [e2 hx'] at hx ⊢; exact hN (h1 x hx)
        · by_cases hx : x = o
          · subst hx
            have hy : y ≠ x := hxy.2.ne'
            rw [e2 hy, top_le_iff.1 (ho.symm.trans_le (h3 x y hxy))]; exact le_top
          · rw [e2 hx]
            by_cases hy : y = o
            · subst hy; rw [e1]; exact (h1 x (hb x hxy)).le
            · rw [e2 hy]; exact h3 x y hxy
        · by_cases hx' : x = o
          · subst hx'; rw [e1, h4' x ho]; exact lt_top_iff_ne_top.2 hnt
          · rw [e2 hx'] at hx ⊢; exact h4 x hx
        · by_cases hx' : x = o
          · subst hx'; exact h4' x ho
          · rw [e2 hx'] at hx; exact h4' x hx
        · by_cases hi : i = o
          · subst hi; rw [e1] at hw ⊢; exact absurd hw (h2 w (hw ▸ hnt)).ne
          · rw [e2 hi] at hw ⊢; exact h7 w i hw
        · by_cases hi' : i = o
          · subst hi'
            simp only [e1]
            exact (hr r hi).congr (fun w _ => ⟨h2 w, fun h => h.ne_top⟩) fun _ _ _ _ _ _ => id
          · simp only [e2 hi'] at hai ⊢; exact h8 i r hi hai
      cases hs with
      | write w r x hw hd hb =>
        have hw' : a w = ⊤ := not_not.1 ((h.done w).not.1 hd)
        have hb' : ∀ o', P.Before o' w → a o' ≠ ⊤ := fun o' h' => (h.done o').1 (hb o' h')
        refine hperf w hw' hb' (h.write ⟨x, hw⟩ (not_not.2 (h4' w hw')) fun o' ht ho' => ?_) fun r' h' =>
          absurd (hw.symm.trans h') (by simp)
        rcases lt_trichotomy o' w with h' | rfl | h'
        exacts [h', absurd hw' ho', absurd (top_le_iff.1 (hw'.symm.trans_le (h3 w o' ⟨ht.symm, h'⟩))) ho']
      | read i r hi hd hb hr =>
        have hi' : a i = ⊤ := not_not.1 ((h.done i).not.1 hd)
        have hb' : ∀ o', P.Before o' i → a o' ≠ ⊤ := fun o' h' => (h.done o').1 (hb o' h')
        refine hperf i hi' hb' (h.read hi) fun r' h' => ?_
        obtain rfl : r = r' := by simpa [hi] using h'
        refine (h.reads_iff hb' (fun o' ht ho' => ?_) r _ fun w w' _ _ hw _ h1 h2 =>
          h6 w w' (le_antisymm h1 h2) hw).1 hr
        rcases lt_trichotomy o' i with h' | rfl | h'
        exacts [h', absurd hi' ho', absurd (top_le_iff.1 (hi'.symm.trans_le (h3 i o' ⟨ht.symm, h'⟩))) ho']
      | flush p l w r x hl hw =>
        obtain ⟨hp, -, haw, hbw⟩ := (h.mem_buf p w).1 (by rw [hl]; simp)
        have hbw : b w = ⊤ := not_not.1 hbw
        have e1 : Function.update b w (n : WithTop ℕ) w = n := Function.update_self ..
        have e2 : ∀ {y}, y ≠ w → Function.update b w (n : WithTop ℕ) y = b y := fun h => Function.update_of_ne h ..
        have e3 : ∀ {y}, b y ≠ ⊤ → y ≠ w := by rintro _ h rfl; exact h hbw
        refine ⟨n + 1, a, Function.update b w n, (h.flush hl hw (le' := fun y z =>
            Function.update b w (n : WithTop ℕ) y ≤ Function.update b w (n : WithTop ℕ) z)
            (fun y z hy hz h' => ?_) fun y _ hy => ?_).congr (fun _ => Iff.rfl) (fun y _ _ => ?_)
            fun _ _ _ _ => id,
          fun o ho => hN (h1 o ho), fun y hy => ?_, h3, fun y hy => ?_, fun y hy => ?_,
          fun y z r₁ r₂ hy hz hyz => ?_, fun y z hyz hy => ?_, fun y i hy => ?_, fun i r' hi hai => ?_⟩
        · rw [e2 (e3 hy), e2 (e3 hz)]; exact h'
        · rw [e1]
          rcases hy with hy | rfl
          · rw [e2 (e3 hy)]; exact (h2 y hy).le
          · rw [e1]
        · by_cases hy : y = w
          · subst hy; rw [e1]; exact ⟨fun _ => hnt, fun _ => .inr rfl⟩
          · rw [e2 hy]; exact or_iff_left hy
        · by_cases hy' : y = w
          · subst hy'; rw [e1]; exact hnN
          · rw [e2 hy'] at hy ⊢; exact hN (h2 y hy)
        · by_cases hy' : y = w
          · subst hy'; rw [e1]; exact h1 y hy
          · rw [e2 hy']; exact h4 y hy
        · by_cases hy' : y = w
          · subst hy'; exact absurd hy haw
          · rw [e2 hy']; exact h4' y hy
        · by_cases hz' : z = w
          · -- an older write is not in the buffer any more
            subst hz'
            rw [e1, e2 hyz.2.ne]
            refine (h2 y fun hby => ?_).le
            have hmem := (h.mem_buf p y).2 ⟨hyz.1.trans hp, ⟨r₁, hy⟩, fun h' =>
              haw (top_le_iff.1 (h'.symm.trans_le (h3 y z hyz))), not_not.2 hby⟩
            have hs := h.sorted p
            rw [hl] at hmem hs
            rcases List.mem_append.1 hmem with h' | h'
            · exact absurd hyz.2 ((List.pairwise_append.1 hs).2.2 y h' z (by simp)).not_gt
            · exact absurd (List.mem_singleton.1 h') hyz.2.ne
          · rw [e2 hz']
            by_cases hy' : y = w
            · subst hy'
              rw [top_le_iff.1 (hbw.symm.trans_le (h5 y z r₁ r₂ hy hz hyz))]; exact le_top
            · rw [e2 hy']; exact h5 y z r₁ r₂ hy hz hyz
        · by_cases hy' : y = w <;> by_cases hz' : z = w
          · rw [hy', hz']
          · subst hy'; rw [e1, e2 hz'] at hyz
            exact absurd hyz.symm (h2 z (hyz ▸ hnt)).ne
          · subst hz'; rw [e1, e2 hy'] at hyz
            exact absurd hyz (h2 y (hyz ▸ hnt)).ne
          · rw [e2 hy'] at hyz hy; rw [e2 hz'] at hyz; exact h6 y z hyz hy
        · by_cases hy' : y = w
          · subst hy'; rw [e1] at hy
            exact absurd hy.symm (h1 i (hy ▸ hnt)).ne
          · rw [e2 hy'] at hy; exact h7 y i hy
        · have h9 : ∀ y, b y < a i ↔ Function.update b w (n : WithTop ℕ) y < a i := fun y => by
            by_cases hy : y = w
            · subst hy; rw [e1, hbw]; exact iff_of_false not_top_lt (h1 i hai).not_gt
            · rw [e2 hy]
          refine (h8 i r' hi hai).congr (fun y _ => h9 y) fun y z _ _ hy hz h' => ?_
          rw [e2 (e3 hy.ne_top), e2 (e3 hz.ne_top)]; exact h'
  obtain ⟨n, a, b, h, h1, h2, h3, h4, h4', h5, h6, h7, h8⟩ := key
  have ha : ∀ o, a o ≠ ⊤ := fun o => (h.done o).1 (hdone o)
  obtain ⟨S, hS, hS'⟩ := PhysicalMemory.exists_schedule a b h3 (fun w _ _ => h4 w (ha w)) h5
  refine ⟨S, fun i r hi => (h8 i r hi (ha i)).congr (fun w _ => ?_) fun w w' _ _ hw hw' hle => ?_⟩
  · rw [hS]; exact ⟨le_of_lt, fun h' => h'.lt_of_ne fun h' => ha i (h7 w i h')⟩
  · rcases hle.lt_or_eq with h' | h'
    · exact (hS' _ _ h').le
    · rw [h6 w w' h' hw.ne_top]

end PhysicalMemory
