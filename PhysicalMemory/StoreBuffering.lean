module

public import PhysicalMemory.Program
public import PhysicalMemory.Trace
public import Mathlib.Order.Fin.Basic

/-!
# Store buffering, and registers with one read

Propositions 2.2 and 4.2 of the memory paper. Either all lines of a world are always at the same place, and
its outcomes are the sequentially consistent ones, or the world allows store buffering. Programs whose
registers are written once and read once do not distinguish the worlds that allow store buffering.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- The outcome is produced by executing the operations one after another, in an order that contains
the order of each thread. `pos o` is the position of `o` in this order. -/
def SeqConsistent (P : Program) (v : P.Op → ℕ) : Prop :=
  ∃ pos : P.Op → ℕ, Function.Injective pos ∧ (∀ o o', P.Before o o' → pos o < pos o') ∧
    ∀ i r, P.act i = .read r →
      (∃ w, P.act w = .write r (v i) ∧ pos w < pos i ∧
        ∀ w', P.IsWrite w' r → pos w' < pos i → pos w' ≤ pos w) ∨
      (v i = 0 ∧ ∀ w, P.IsWrite w r → ¬ pos w < pos i)

/-- For any two lines `p` and `q`, a signal from `p` returns by way of `q` at the moment when it is sent. -/
def World.OnePlace (M : World) : Prop :=
  ∀ p q s, ∃ t : M.clock q, M.arr p q s = t ∧ M.arr q p t = s

/-- Store buffering: one thread runs `x := 1; read y` and another `y := 1; read x`. The registers `x`
and `y` are `false` and `true`. -/
def storeBuffering : Program where
  Thread := Bool
  Reg := Bool
  Op := Fin 4
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := ![false, false, true, true]
  act := ![.write false 1, .read true, .write true 1, .read false]

variable {P : Program} {M : World} {v : P.Op → ℕ}

/-- Proposition 2.2, first part. -/
theorem SeqConsistent.possible (h : SeqConsistent P v) (M : World) : Possible M P v := by
  obtain ⟨pos, hinj, hthread, hread⟩ := h
  obtain ⟨p⟩ := M.nonempty
  obtain ⟨a⟩ : Nonempty (M.clock p) := inferInstance
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨g, hg, -⟩ := exists_strictMono_between (A := ℕ) hab
  let E : Execution P M :=
    { line := fun _ => p
      regLine := fun _ => p
      time := fun o => g (pos o)
      time_lt := fun o o' h => hg (hthread o o' h)
      land_ne := fun r w w' _ _ hne ℓ h h' => hne (hinj (hg.injective (by
        rw [M.arr_self] at h h'
        exact WithTop.coe_injective (h.trans h'.symm)))) }
  have hland : ∀ r w, E.land r w = g (pos w) := fun r w => M.arr_self _ _
  have hknown : ∀ r w i, E.Known r w i ↔ pos w ≤ pos i := by
    intro r w i
    constructor
    · rintro ⟨ℓ, h1, h2⟩
      obtain rfl := WithTop.coe_injective ((hland r w).symm.trans h1)
      rw [M.arr_self] at h2
      exact hg.le_iff_le.1 (WithTop.coe_le_coe.1 h2)
    · exact fun h => ⟨g (pos w), hland r w, by
        rw [M.arr_self]; exact WithTop.coe_le_coe.2 (hg.monotone h)⟩
  refine ⟨E, fun i r hi => .inr ⟨fun w _ hb => (hknown r w i).2 (hthread w i hb).le, ?_⟩⟩
  have hlt : ∀ w, P.IsWrite w r → pos w ≤ pos i → pos w < pos i := fun w hw h =>
    lt_of_le_of_ne h fun h => hw.not_read (hinj h ▸ hi)
  rcases hread i r hi with ⟨w, hw, hwi, hmax⟩ | ⟨h0, hn⟩
  · refine .inl ⟨w, hw, (hknown r w i).2 hwi.le, fun w' hw' hk => ?_⟩
    change E.land r w' ≤ E.land r w
    rw [hland, hland]
    exact WithTop.coe_le_coe.2 (hg.monotone (hmax w' hw' (hlt w' hw' ((hknown r w' i).1 hk))))
  · exact .inr ⟨h0, fun w hw hk => hn w hw (hlt w hw ((hknown r w i).1 hk))⟩

/-- If the lines are not always at the same place, there are two moments such that a signal from neither
has arrived at the other. -/
theorem World.exists_miss (h : ¬ M.OnePlace) : ∃ (p q : M.Line) (s : M.clock p) (t : M.clock q),
    t < M.arr p q s ∧ s < M.arr q p t := by
  simp only [World.OnePlace, not_forall] at h
  obtain ⟨p, q, s, h⟩ := h
  by_cases ht : M.arr p q s = ⊤
  · obtain ⟨t, ht'⟩ := M.exists_lt_arr q s
    exact ⟨p, q, s, t, ht ▸ WithTop.coe_lt_top t, ht'⟩
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht
    have h1 : (s : WithTop (M.clock p)) ≤ M.arr q p t := M.arr_self p s ▸ M.relay p q p s t ht.symm
    obtain ⟨t', h2, h3⟩ := M.exists_lt_lt_arr (lt_of_le_of_ne h1 fun h' => h ⟨t, ht.symm, h'.symm⟩)
    exact ⟨p, q, s, t', ht ▸ WithTop.coe_lt_coe.2 h2, h3⟩

/-- Intervals around the two moments, such that no signal sent in one arrives in the other. -/
theorem World.exists_miss_window (h : ¬ M.OnePlace) :
    ∃ (p q : M.Line) (l u : M.clock p) (l' u' : M.clock q), l < u ∧ l' < u' ∧
      u' < M.arr p q l ∧ u < M.arr q p l' := by
  obtain ⟨p, q, s, t, h1, h2⟩ := World.exists_miss h
  obtain ⟨l, hl, u', hu', h3⟩ := M.exists_lt_arr_window h1
  obtain ⟨l', hl', u, hu, h4⟩ := M.exists_lt_arr_window h2
  exact ⟨p, q, l, u, l', u', hl.trans hu, hl'.trans hu', h3, h4⟩

/-- Proposition 2.2, second part. -/
theorem possible_storeBuffering (h : ¬ M.OnePlace) : Possible M storeBuffering fun _ => 0 := by
  obtain ⟨p, q, l, u, l', u', hl, hl', h1, h2⟩ := World.exists_miss_window h
  let line : Bool → M.Line := fun b => match b with | false => p | true => q
  let time : ∀ o : Fin 4, M.clock (line (storeBuffering.thread o)) := fun o => match o with
    | 0 => l | 1 => u | 2 => l' | 3 => u'
  have hw0 : ∀ {w : Fin 4}, storeBuffering.IsWrite w false → w = 0 := by
    rintro w ⟨a, h⟩
    fin_cases w <;> first | rfl | cases h
  have hw1 : ∀ {w : Fin 4}, storeBuffering.IsWrite w true → w = 2 := by
    rintro w ⟨a, h⟩
    fin_cases w <;> first | rfl | cases h
  let E : Execution storeBuffering M :=
    { line := line
      regLine := line
      time := time
      time_lt := by
        rintro (o : Fin 4) (o' : Fin 4) ⟨h, h'⟩
        change o < o' at h'
        fin_cases o <;> fin_cases o' <;> first
          | exact absurd h' (by decide) | exact hl | exact hl' | cases h
      land_ne := by
        rintro (_ | _) w w' h h' hne
        · exact absurd ((hw0 h).trans (hw0 h').symm) hne
        · exact absurd ((hw1 h).trans (hw1 h').symm) hne }
  have key : ∀ (i w : Fin 4) (r : Bool), storeBuffering.act i = .read r →
      storeBuffering.IsWrite w r → ¬ storeBuffering.Before w i ∧ ¬ E.Known r w i := by
    rintro i w (_ | _) hi hw
    · obtain rfl := hw0 hw
      fin_cases i <;> cases hi
      refine ⟨fun h => Bool.noConfusion h.1, ?_⟩
      rintro ⟨ℓ, h3, h4⟩
      obtain rfl := WithTop.coe_injective ((M.arr_self p l).symm.trans h3)
      exact absurd h1 (show M.arr p q l ≤ u' from h4).not_gt
    · obtain rfl := hw1 hw
      fin_cases i <;> cases hi
      refine ⟨fun h => Bool.noConfusion h.1, ?_⟩
      rintro ⟨ℓ, h3, h4⟩
      obtain rfl := WithTop.coe_injective ((M.arr_self q l').symm.trans h3)
      exact absurd h2 (show M.arr q p l' ≤ u from h4).not_gt
  exact ⟨E, fun i r hi => .inr ⟨fun w hw hb => absurd hb (key i w r hi hw).1,
    .inr ⟨rfl, fun w hw => (key i w r hi hw).2⟩⟩⟩

/-- In a finite set, the positions in any order can be given by numbers. -/
theorem exists_pos {O A : Type*} [Finite O] [LinearOrder A] (f : O → A) :
    ∃ pos : O → ℕ, ∀ o o', pos o < pos o' ↔ f o < f o' := by
  have key : ∀ o o', f o < f o' → {x | f x < f o}.ncard < {x | f x < f o'}.ncard := fun o o' h =>
    ncard_lt_ncard ⟨fun x hx => lt_trans hx h, fun h' => lt_irrefl _ (h' h)⟩ (toFinite _)
  refine ⟨fun o => {x | f x < f o}.ncard, fun o o' => ⟨fun h => ?_, key o o'⟩⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h' | h'
  · simp [h'] at h
  · exact absurd (key _ _ h') h.not_gt

/-- Proposition 2.2, third part. -/
theorem World.OnePlace.seqConsistent (hM : M.OnePlace) (h : Possible M P v) : SeqConsistent P v := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨z⟩ := M.nonempty
  choose f hf hf' using hM
  -- relays lose no time
  have htrans : ∀ p q r s, f q r (f p q s) = f p r s := by
    intro p q r s
    have h1 : ∀ p q r s, f p r s ≤ f q r (f p q s) := fun p q r s => by
      have := M.relay p q r s _ (hf p q s)
      rw [hf, hf] at this
      exact WithTop.coe_le_coe.1 this
    have h2 : f r q (f p r s) = f p q s := by
      refine le_antisymm ?_ (h1 p r q s)
      have h3 := h1 p q r s
      have h4 : f r q (f p r s) ≤ f r q (f q r (f p q s)) := by
        have := M.arr_mono (p := r) (q := q) h3
        rw [hf, hf] at this
        exact WithTop.coe_le_coe.1 this
      have h5 : f r q (f q r (f p q s)) = f p q s := by
        have := hf' q r (f p q s)
        rw [hf] at this
        exact WithTop.coe_injective this
      exact h4.trans_eq h5
    have h6 := hf' r q (f p r s)
    rw [hf, h2] at h6
    exact WithTop.coe_injective h6
  have hmono : ∀ p q, StrictMono (f p q) := fun p q s t h => by
    have := M.arr_lt (q := q) h (by rw [hf]; exact WithTop.coe_ne_top)
    rw [hf, hf] at this
    exact WithTop.coe_lt_coe.1 this
  let T : P.Op → M.clock z := fun o => f _ z (E.time o)
  have hTb : ∀ o o', P.Before o o' → T o < T o' := by
    intro o o' hb
    have : ∀ (p q : M.Line) (s : M.clock p) (t : M.clock q), p = q → (s : ℝ) < t →
        f p z s < f q z t := by
      rintro p _ s t rfl h; exact hmono p z h
    exact this _ _ _ _ (congrArg E.line hb.1) (E.time_lt o o' hb)
  have hland : ∀ r w, E.land r w = f _ (E.regLine r) (E.time w) := fun r w => hf _ _ _
  have hknown : ∀ r w i, E.Known r w i ↔ T w ≤ T i := by
    intro r w i
    have h1 : E.Known r w i ↔ f _ (E.line (P.thread i)) (E.time w) ≤ E.time i := by
      constructor
      · rintro ⟨ℓ, h1, h2⟩
        obtain rfl := WithTop.coe_injective ((hland r w).symm.trans h1)
        rw [hf, htrans] at h2
        exact WithTop.coe_le_coe.1 h2
      · exact fun h => ⟨_, hland r w, by rw [hf, htrans]; exact WithTop.coe_le_coe.2 h⟩
    rw [h1, ← (hmono _ z).le_iff_le, htrans]
  have hlandle : ∀ r w w', E.land r w ≤ E.land r w' ↔ T w ≤ T w' := by
    intro r w w'
    rw [hland, hland, WithTop.coe_le_coe, ← (hmono _ z).le_iff_le, htrans, htrans]
  classical
  let isRead : P.Op → Bool := fun o => decide (∃ r, P.act o = .read r)
  obtain ⟨pos, hpos⟩ := exists_pos fun o => (toLex (T o, toLex (isRead o, o)) : M.clock z ×ₗ Bool ×ₗ P.Op)
  have hlt : ∀ {r w i}, P.IsWrite w r → P.act i = .read r → (pos w < pos i ↔ T w ≤ T i) := by
    intro r w i hw hi
    have h1 : isRead w = false := decide_eq_false fun ⟨_, h⟩ => hw.not_read h
    have h2 : isRead i = true := decide_eq_true ⟨r, hi⟩
    rw [hpos, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, h1, h2]
    simp [le_iff_lt_or_eq]
  refine ⟨pos, fun o o' h => ?_, fun o o' h => (hpos _ _).2 (Prod.Lex.toLex_lt_toLex.2 (.inl (hTb o o' h))),
    fun i r hi => ?_⟩
  · have h1 := (hpos o o').not.1 h.not_lt
    have h2 := (hpos o' o).not.1 h.symm.not_lt
    have h3 := toLex.injective (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
    exact congrArg (fun x : Bool ×ₗ P.Op => (ofLex x).2) (congrArg Prod.snd h3)
  · rcases hE i r hi with ⟨w, hw, hb, hn, -⟩ | ⟨-, ⟨w, hw, hk, hmax⟩ | ⟨h0, hn⟩⟩
    · exact absurd ((hknown r w i).2 (hTb w i hb).le) hn
    · refine .inl ⟨w, hw, (hlt ⟨_, hw⟩ hi).2 ((hknown r w i).1 hk), fun w' hw' h => ?_⟩
      have h1 := (hlandle r w' w).1 (hmax w' hw' ((hknown r w' i).2 ((hlt hw' hi).1 h)))
      rcases h1.lt_or_eq with h1 | h1
      · exact ((hpos _ _).2 (Prod.Lex.toLex_lt_toLex.2 (.inl h1))).le
      · obtain rfl : w' = w := Execution.land_inj hw' ⟨_, hw⟩ ((hknown r w' i).2 ((hlt hw' hi).1 h)) hk
          (le_antisymm ((hlandle _ _ _).2 h1.le) ((hlandle _ _ _).2 h1.ge))
        exact le_rfl
    · exact .inr ⟨h0, fun w hw h => hn w hw ((hknown r w i).2 ((hlt hw hi).1 h))⟩

/-- No sequentially consistent execution lets both reads of store buffering return `0`. -/
theorem not_seqConsistent_storeBuffering : ¬ SeqConsistent storeBuffering fun _ => 0 := by
  rintro ⟨pos, -, hb, hr⟩
  have h1 := hb (0 : Fin 4) (1 : Fin 4) ⟨rfl, show (0 : Fin 4) < 1 by decide⟩
  have h2 := hb (2 : Fin 4) (3 : Fin 4) ⟨rfl, show (2 : Fin 4) < 3 by decide⟩
  have key : ∀ w i : Fin 4, ∀ r, storeBuffering.act i = .read r → storeBuffering.act w = .write r 1 →
      pos i ≤ pos w := by
    intro w i r hi hw
    rcases hr i r hi with ⟨w', hw', -⟩ | ⟨-, hn⟩
    · change Fin 4 at w'
      fin_cases w' <;> cases hw'
    · exact not_lt.1 (hn w ⟨1, hw⟩)
  have h3 := key (2 : Fin 4) (1 : Fin 4) true rfl rfl
  have h4 := key (0 : Fin 4) (3 : Fin 4) false rfl rfl
  omega

/-- A world allows store buffering if and only if its lines are not always at the same place. -/
theorem possible_storeBuffering_iff : Possible M storeBuffering (fun _ => 0) ↔ ¬ M.OnePlace :=
  ⟨fun h h' => not_seqConsistent_storeBuffering (h'.seqConsistent h), possible_storeBuffering⟩

/-! ### Registers with one read -/

/-- A signal from the operation `o` has arrived before the operation `o'`. -/
def Execution.Precedes (E : Execution P M) (o o' : P.Op) : Prop :=
  M.arr _ (E.line (P.thread o')) (E.time o) < E.time o'

namespace Execution

variable {E : Execution P M}

theorem Precedes.trans {o o' o'' : P.Op} (h : E.Precedes o o') (h' : E.Precedes o' o'') :
    E.Precedes o o'' :=
  (M.arr_le_of_arr_le h.le _).trans_lt h'

theorem not_precedes_self (o : P.Op) : ¬ E.Precedes o o := by
  rw [Precedes, M.arr_self]; exact lt_irrefl _

theorem precedes_of_before {o o' : P.Op} (h : P.Before o o') : E.Precedes o o' := by
  have : ∀ (p q : M.Line) (s : M.clock p) (t : M.clock q), p = q → (s : ℝ) < t → M.arr p q s < t := by
    rintro p _ s t rfl h; rw [M.arr_self]; exact WithTop.coe_lt_coe.2 h
  exact this _ _ _ _ (congrArg E.line h.1) (E.time_lt o o' h)

theorem Strict.precedes (hS : E.Strict) {r : P.Reg} {w i : P.Op} (hw : P.IsWrite w r)
    (hi : P.act i = .read r) (h : E.Known r w i) : E.Precedes w i := by
  obtain ⟨ℓ, h1, h2⟩ := hS r w i hw hi h
  exact (M.arr_le_of_arr_le (le_of_eq h1) _).trans_lt h2

end Execution

/-- Proposition 4.2, one direction. -/
theorem possible_of_once {M' : World}
    (hwrite : ∀ w w' r, P.IsWrite w r → P.IsWrite w' r → w = w')
    (hread : ∀ i i' r, P.act i = .read r → P.act i' = .read r → i = i')
    (hM' : ¬ M'.OnePlace) (h : Possible M P v) : Possible M' P v := by
  classical
  obtain ⟨E, hS, hE⟩ := exists_strict h
  obtain ⟨p, q, l, u, l', u', hl, hl', h1, h2⟩ := World.exists_miss_window hM'
  obtain ⟨g, hg, hgb⟩ := exists_strictMono_between (A := ℕ) hl
  let rank : P.Op → ℕ := fun o => {x | E.Precedes x o}.ncard
  have hrank : ∀ o o', E.Precedes o o' → rank o < rank o' := fun o o' h =>
    ncard_lt_ncard ⟨fun x hx => hx.trans h, fun h' => E.not_precedes_self o (h' h)⟩ (toFinite _)
  let E' : Execution P M' :=
    { line := fun _ => p
      regLine := fun r => if ∃ i, P.act i = .read r ∧ v i ≠ 0 then p else q
      time := fun o => g (rank o)
      time_lt := fun o o' h => hg (hrank o o' (E.precedes_of_before h))
      land_ne := fun r w w' h h' hne => absurd (hwrite w w' r h h') hne }
  refine ⟨E', fun i r hi => ?_⟩
  by_cases h0 : v i = 0
  · -- if `0` is written, every read returns `0`
    by_cases hz : ∃ w, P.act w = .write r 0
    · obtain ⟨w, hw⟩ := hz
      have h3 : ∀ w', P.IsWrite w' r → w' = w := fun w' h => hwrite w' w r h ⟨_, hw⟩
      rw [h0]
      by_cases hk : E'.Known r w i
      · exact Execution.returns_of_unique hw h3 hk
      by_cases hb : P.Before w i
      · exact .inl ⟨w, hw, hb, hk, fun w' h _ _ => (h3 w' h).le⟩
      · exact .inr ⟨fun w' h hb' => absurd (h3 w' h ▸ hb') hb, .inr ⟨rfl, fun w' h => h3 w' h ▸ hk⟩⟩
    have hown : ∀ w, P.IsWrite w r → ¬ P.Before w i := by
      intro w hw hb
      rcases hE i r hi with ⟨w', hw', -⟩ | ⟨hk, ⟨w', hw', -⟩ | ⟨-, hn⟩⟩
      · exact hz ⟨w', h0 ▸ hw'⟩
      · exact hz ⟨w', h0 ▸ hw'⟩
      · exact hn w hw (hk w hw hb)
    refine .inr ⟨fun w hw hb => absurd hb (hown w hw), .inr ⟨h0, fun w hw => ?_⟩⟩
    have hr : E'.regLine r = q := ite_eq_right fun ⟨i', h, h'⟩ => h' (hread i i' r hi h ▸ h0)
    have key : ∀ (x : M'.Line) (ℓ : M'.clock x), x = q → M'.arr p x (g (rank w)) = ℓ →
        ¬ M'.arr x p ℓ ≤ g (rank i) := by
      rintro _ ℓ rfl h3 h4
      have h5 : l' < ℓ := hl'.trans (WithTop.coe_lt_coe.1
        (h3 ▸ h1.trans_le (M'.arr_mono (hgb (rank w)).1.le)))
      exact absurd ((h2.trans_le (M'.arr_mono h5.le)).trans_le h4)
        (WithTop.coe_lt_coe.2 (hgb _).2).not_gt
    rintro ⟨ℓ, h3, h4⟩
    exact key _ ℓ hr h3 h4
  · obtain ⟨w, hw, hwi⟩ := (hE i r hi).exists_write h0
    have hpre : E.Precedes w i := hwi.elim E.precedes_of_before (hS.precedes ⟨_, hw⟩ hi)
    refine Execution.returns_of_unique hw (fun w' h => hwrite w' w r h ⟨_, hw⟩) ?_
    have hr : E'.regLine r = p := ite_eq_left ⟨i, hi, h0⟩
    have key : ∀ x : M'.Line, x = p → ∃ ℓ : M'.clock x, M'.arr p x (g (rank w)) = ℓ ∧
        M'.arr x p ℓ ≤ g (rank i) := by
      rintro _ rfl
      exact ⟨_, M'.arr_self _ _, by
        rw [M'.arr_self]; exact WithTop.coe_le_coe.2 (hg (hrank w i hpre)).le⟩
    exact key _ hr

end PhysicalMemory
