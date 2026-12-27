module

public import PhysicalMemory.Laws

/-!
# The greatest world

Proposition 5.5 of the memory paper. The set of all histories whose relation is a partial order obeys the
laws, so it belongs to a world, and every outcome that is possible somewhere is possible there.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-! ### Outcomes and histories -/

section Subset

variable {M M' : World}

/-- The events of a pattern can be placed such that no signal arrives exactly at an event. -/
theorem Occurs.exists_generic {Q : Pattern} (hQ : Occurs Q M) : ∃ O : Occurrence Q M, ∀ e f, e ≠ f →
    M.arr _ (O.line (Q.chain f)) (O.time e) ≠ O.time f := by
  obtain ⟨O⟩ := hQ
  obtain ⟨l, u, h1, h2, h3, h4⟩ := Pattern.exists_window O
  obtain ⟨t, ht, hgen⟩ := M.exists_generic (fun e => O.line (Q.chain e)) l u fun e => (h1 e).1.trans (h1 e).2
  refine ⟨⟨O.line, t, fun e f hc hlt => ?_, fun e f h => ?_, fun e f h => ?_⟩, hgen⟩
  · exact lt_of_lt_of_le (show (t e : ℝ) < u e from (ht e).2)
      ((h2 e f hc hlt).trans (show (l f : ℝ) ≤ t f from (ht f).1.le))
  · exact (M.arr_mono (ht e).2.le).trans_lt ((h3 e f h).trans (WithTop.coe_lt_coe.2 (ht f).1))
  · exact (WithTop.coe_lt_coe.2 (ht f).2).trans ((h4 e f h).trans_le (M.arr_mono (ht e).1.le))

/-- A pattern occurs in a world as a part of a history. -/
theorem occurs_of_hist_subset (h : M.Hist ⊆ M'.Hist) {Q : Pattern} (hQ : Occurs Q M) : Occurs Q M' := by
  obtain ⟨O⟩ := hQ
  rcases isEmpty_or_nonempty Q.Event with he | he
  · obtain ⟨p⟩ := M'.nonempty
    exact ⟨⟨fun _ => p, fun e => (he.false e).elim, fun e => (he.false e).elim, fun e => (he.false e).elim,
      fun e => (he.false e).elim⟩⟩
  obtain ⟨O, hgen⟩ := Occurs.exists_generic ⟨O⟩
  obtain ⟨O'⟩ := h (M.pointHistory_mem (chain := Q.chain) (line := O.line) (time := O.time) hgen)
  exact ⟨⟨O'.line, O'.time,
    fun e f hc hlt => O'.time_lt e f hc ((M.arr_lt_iff (congrArg O.line hc)).2 (O.time_lt e f hc hlt)),
    fun e f h => (O'.arr_lt_iff e f).2 (O.reaches e f h),
    fun e f h => O'.lt_arr (e := e) (f := f) (by rintro rfl; exact Q.misses_ne _ _ h rfl)
      (O.misses e f h).not_gt⟩⟩

/-- A history as a pattern. -/
noncomputable def History.toPattern (H : History) : Pattern where
  Chain := H.Used
  Event := H.Event
  finite_chain := inferInstance
  finite := inferInstance
  order := by
    classical
    letI : LinearOrder H.Event := linearOrderOfSTO WellOrderingRel
    exact LinearOrder.lift' (fun e : H.Event =>
      (toLex ({x | H.chain x = H.chain e ∧ H.lt x e}.ncard, e) : ℕ ×ₗ H.Event))
      fun e f h => congrArg Prod.snd (toLex.injective h)
  chain e := ⟨H.chain e, e, rfl⟩
  Reaches e f := H.chain e ≠ H.chain f ∧ H.lt e f
  Misses e f := H.chain e ≠ H.chain f ∧ ¬ H.lt e f
  reaches_ne _ _ h h' := h.1 (congrArg Subtype.val h')
  misses_ne _ _ h h' := h.1 (congrArg Subtype.val h')

theorem History.toPattern_lt {H : History} {e f : H.Event} (hc : H.chain e = H.chain f) (h : H.lt e f) :
    @LT.lt H.toPattern.Event _ e f := by
  let : LinearOrder H.Event := by classical exact linearOrderOfSTO WellOrderingRel
  refine Prod.Lex.toLex_lt_toLex.2 (.inl ?_)
  refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1.trans hc, H.trans_chain x e f hx.1 hc hx.2 h⟩, fun h' => ?_⟩
    (toFinite _)
  exact H.irrefl e (h' ⟨hc, h⟩).2

theorem mem_hist_iff_occurs {H : History} : H ∈ M.Hist ↔ Occurs H.toPattern M := by
  classical
  constructor
  · rintro ⟨O⟩
    refine ⟨⟨fun c : H.Used => O.line c.1, O.time, fun e f hc hlt => ?_, fun e f h => O.reaches e f h.1 h.2,
      fun e f h => O.misses e f h.1 h.2⟩⟩
    have hc : H.chain e = H.chain f := congrArg Subtype.val hc
    have hne : e ≠ f := fun h => by subst h; exact lt_irrefl _ hlt
    refine O.time_lt e f hc ((H.total_chain e f hc hne).resolve_right fun h => ?_)
    exact lt_asymm hlt (History.toPattern_lt hc.symm h)
  · rintro ⟨O⟩
    let line : H.Used → M.Line := O.line
    let chain : H.Event → H.Used := fun e => ⟨H.chain e, e, rfl⟩
    let time : ∀ e, M.clock (line (chain e)) := O.time
    have h1 : ∀ e f, H.lt e f → M.arr _ (line (chain f)) (time e) < time f := by
      intro e f h
      by_cases hc : H.chain e = H.chain f
      · have hc' : chain e = chain f := Subtype.ext hc
        exact (M.arr_lt_iff (congrArg line hc')).2 (O.time_lt e f hc' (History.toPattern_lt hc h))
      · exact O.reaches e f ⟨hc, h⟩
    have h2 : ∀ e f, e ≠ f → ¬ H.lt e f → time f < M.arr _ (line (chain f)) (time e) := by
      intro e f hef h
      by_cases hc : H.chain e = H.chain f
      · have hc' : chain e = chain f := Subtype.ext hc
        exact (M.lt_arr_iff (congrArg line hc')).2 (O.time_lt f e hc'.symm
          (History.toPattern_lt hc.symm ((H.total_chain e f hc hef).resolve_left h)))
      · exact O.misses e f ⟨hc, h⟩
    have hgen : ∀ e f, e ≠ f → M.arr _ (line (chain f)) (time e) ≠ time f := fun e f hef => by
      by_cases h : H.lt e f
      exacts [(h1 e f h).ne, (h2 e f hef h).ne']
    refine M.lawRestriction _ (M.pointHistory_mem hgen) _ ⟨⟨id, fun e f => Subtype.mk.injEq .. |>.to_iff, ?_⟩⟩
    refine fun e f => ⟨fun h => ?_, h1 e f⟩
    by_contra hn
    by_cases hef : e = f
    · subst hef; exact M.arr_self _ _ |>.not_lt h
    · exact lt_asymm h (h2 e f hef hn)

/-- Every outcome possible in `M` is possible in `M'` if and only if every history of `M` occurs in `M'`. -/
theorem possible_imp_iff_hist_subset :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible M' P v) ↔ M.Hist ⊆ M'.Hist :=
  possible_imp_iff_occurs_imp.trans
    ⟨fun h _ hH => mem_hist_iff_occurs.2 (h _ (mem_hist_iff_occurs.1 hH)), fun h _ => occurs_of_hist_subset h⟩

end Subset

/-! ### Constructions of histories -/

/-- One more event `none` on the chain of `c`, after the events of `D` and before those of `U`. -/
def History.insert (H : History) (c : H.Event) (D U : Set H.Event)
    (hD : ∀ a b, H.chain a = H.chain c → H.chain b = H.chain c → H.lt a b → b ∈ D → a ∈ D)
    (hU : ∀ a b, H.chain a = H.chain c → H.chain b = H.chain c → H.lt a b → a ∈ U → b ∈ U)
    (hDU : ∀ a ∈ D, ∀ b ∈ U, H.chain a = H.chain c → H.chain b = H.chain c → H.lt a b)
    (hc : ∀ a, H.chain a = H.chain c → a ∈ D ∨ a ∈ U) : History where
  Chain := H.Chain
  Event := Option H.Event
  finite := inferInstance
  nonempty := inferInstance
  chain x := match x with | some a => H.chain a | none => H.chain c
  lt x y := match x, y with
    | some a, some b => H.lt a b
    | some a, none => a ∈ D
    | none, some b => b ∈ U
    | none, none => False
  irrefl := by rintro (_ | a) h; exacts [h, H.irrefl a h]
  trans_chain := by
    rintro (_ | a) (_ | b) (_ | d) h1 h2 h h'
    · exact h
    · exact h.elim
    · exact H.irrefl b (hDU b h' b h h1.symm h1.symm)
    · exact hU b d h1.symm (h1.trans h2).symm h' h
    · exact h
    · exact hDU a h d h' h1 h2.symm
    · exact hD a b (h1.trans h2) h2 h h'
    · exact H.trans_chain a b d h1 h2 h h'
  total_chain := by
    rintro (_ | a) (_ | b) h hne
    · exact absurd rfl hne
    · exact (hc b h.symm).symm
    · exact hc a h
    · exact H.total_chain a b h fun h' => hne (congrArg some h')

theorem History.insert_spec (H : History) (c : H.Event) (D U : Set H.Event) (hD hU hDU hc) :
    ∃ (g : H.Emb (H.insert c D U hD hU hDU hc)) (x : (H.insert c D U hD hU hDU hc).Event), g.Extends x ∧
      (H.insert c D U hD hU hDU hc).chain x = (H.insert c D U hD hU hDU hc).chain (g c) ∧
      ∀ f, ((H.insert c D U hD hU hDU hc).lt x (g f) ↔ f ∈ U) ∧
        ((H.insert c D U hD hU hDU hc).lt (g f) x ↔ f ∈ D) := by
  refine ⟨⟨some, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, none, ⟨?_, ?_, c, rfl⟩, rfl,
    fun f => ⟨Iff.rfl, Iff.rfl⟩⟩
  · rintro ⟨e, h⟩; cases h
  · rintro (_ | e) h
    exacts [absurd rfl h, ⟨e, rfl⟩]

/-- Two histories side by side, without relations between them. -/
def History.sum (H K : History) : History where
  Chain := H.Chain ⊕ K.Chain
  Event := H.Event ⊕ K.Event
  finite := inferInstance
  nonempty := inferInstance
  chain := Sum.map H.chain K.chain
  lt x y := match x, y with
    | .inl a, .inl b => H.lt a b
    | .inr a, .inr b => K.lt a b
    | _, _ => False
  irrefl := by rintro (a | a) h; exacts [H.irrefl a h, K.irrefl a h]
  trans_chain := by
    rintro (a | a) (b | b) (d | d) h1 h2 h h' <;> first
      | exact h.elim
      | exact h'.elim
      | exact H.trans_chain a b d (Sum.inl_injective h1) (Sum.inl_injective h2) h h'
      | exact K.trans_chain a b d (Sum.inr_injective h1) (Sum.inr_injective h2) h h'
  total_chain := by
    rintro (a | a) (b | b) h hne
    · exact H.total_chain a b (Sum.inl_injective h) fun h' => hne (congrArg _ h')
    · cases h
    · cases h
    · exact K.total_chain a b (Sum.inr_injective h) fun h' => hne (congrArg _ h')

theorem History.sum_spec (H K : History) : ∃ (g : H.Emb (H.sum K)) (h : K.Emb (H.sum K)),
    ∀ e f, (H.sum K).chain (g e) ≠ (H.sum K).chain (h f) :=
  ⟨⟨.inl, fun _ _ => Sum.inl_injective.eq_iff, fun _ _ => Iff.rfl⟩,
    ⟨.inr, fun _ _ => Sum.inr_injective.eq_iff, fun _ _ => Iff.rfl⟩, fun _ _ => Sum.inl_ne_inr⟩

/-- A copy of the chain of `c`, with each event right after the original. -/
def History.copyChain (H : History) (c : H.Event) : History where
  Chain := H.Chain ⊕ Unit
  Event := H.Event ⊕ {e // H.chain e = H.chain c}
  finite := inferInstance
  nonempty := inferInstance
  chain := Sum.map H.chain fun _ => ()
  lt x y := match x, y with
    | .inl a, .inl b => H.lt a b
    | .inr a, .inr b => H.lt a b
    | .inr a, .inl b => H.lt a b
    | .inl a, .inr b => H.lt a b ∨ a = b
  irrefl := by rintro (a | a) h; exacts [H.irrefl a h, H.irrefl a h]
  trans_chain := by
    rintro (a | a) (b | b) (d | d) h1 h2 h h' <;> first
      | exact absurd h1 Sum.inl_ne_inr
      | exact absurd h1 Sum.inr_ne_inl
      | exact absurd h2 Sum.inl_ne_inr
      | exact absurd h2 Sum.inr_ne_inl
      | exact H.trans_chain a b d (Sum.inl_injective h1) (Sum.inl_injective h2) h h'
      | exact H.trans_chain a b d (a.2.trans b.2.symm) (b.2.trans d.2.symm) h h'
  total_chain := by
    rintro (a | a) (b | b) h hne
    · exact H.total_chain a b (Sum.inl_injective h) fun h' => hne (congrArg _ h')
    · cases h
    · cases h
    · exact H.total_chain a b (a.2.trans b.2.symm) fun h' => hne (congrArg _ (Subtype.ext h'))

theorem History.copyChain_spec (H : History) (c : H.Event) :
    ∃ (g : H.Emb (H.copyChain c)) (g' : {e // H.chain e = H.chain c} → (H.copyChain c).Event),
      (∀ y, y ∈ range g ∨ y ∈ range g') ∧
      (∀ e e', (H.copyChain c).chain (g' e) = (H.copyChain c).chain (g' e')) ∧
      (∀ e f, (H.copyChain c).chain (g' e) ≠ (H.copyChain c).chain (g f)) ∧
      (∀ e e', (H.copyChain c).lt (g' e) (g' e') ↔ H.lt e e') ∧
      ∀ e f, ((H.copyChain c).lt (g' e) (g f) ↔ H.lt e f) ∧
        ((H.copyChain c).lt (g f) (g' e) ↔ H.lt f e ∨ f = e) := by
  refine ⟨⟨.inl, fun _ _ => Sum.inl_injective.eq_iff, fun _ _ => Iff.rfl⟩, .inr, ?_, fun _ _ => rfl,
    fun _ _ => Sum.inr_ne_inl, fun _ _ => Iff.rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  rintro (y | y)
  exacts [.inl ⟨y, rfl⟩, .inr ⟨y, rfl⟩]

/-! ### The laws for partial orders -/

/-- All histories whose relation is a partial order. -/
def Posets : Set History := {H | ∀ e f g, H.lt e f → H.lt f g → H.lt e g}

theorem Posets.exists_insert {H : History} (hH : H ∈ Posets) (c : H.Event) (D U : Set H.Event)
    (hD : ∀ a b, H.lt a b → b ∈ D → a ∈ D) (hU : ∀ a b, H.lt a b → a ∈ U → b ∈ U)
    (hDU : ∀ a ∈ D, ∀ b ∈ U, H.lt a b) (hc : ∀ a, H.chain a = H.chain c → a ∈ D ∨ a ∈ U) :
    ∃ L ∈ Posets, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g c) ∧
      ∀ f, (L.lt x (g f) ↔ f ∈ U) ∧ (L.lt (g f) x ↔ f ∈ D) := by
  refine ⟨_, ?_, H.insert_spec c D U (fun a b _ _ => hD a b) (fun a b _ _ => hU a b)
    (fun a h b h' _ _ => hDU a h b h') hc⟩
  rintro (_ | a) (_ | b) (_ | d) h h'
  exacts [h, h.elim, H.irrefl b (hDU b h' b h), hU b d h' h, h, hDU a h d h', hD a b h h', hH a b d h h']

theorem Posets.lawRestriction : LawRestriction Posets := by
  rintro H hH K ⟨g⟩ e f k h h'
  rw [← g.lt_iff] at h h' ⊢
  exact hH _ _ _ h h'

theorem Posets.lawJointEmbedding : LawJointEmbedding Posets := by
  intro H hH K hK
  refine ⟨H.sum K, ?_, H.sum_spec K⟩
  rintro (a | a) (b | b) (d | d) h h' <;> first
    | exact h.elim | exact h'.elim | exact hH a b d h h' | exact hK a b d h h'

theorem Posets.lawDuplication : LawDuplication Posets := by
  constructor
  · intro H hH e
    exact Posets.exists_insert hH e {f | H.lt f e ∨ f = e} {f | H.lt e f}
      (by rintro a b h (h' | rfl); exacts [.inl (hH _ _ _ h h'), .inl h])
      (fun a b h h' => hH _ _ _ h' h)
      (by rintro a (h | rfl) b h'; exacts [hH _ _ _ h h', h'])
      (fun a ha => by
        by_cases hae : a = e
        · exact .inl (.inr hae)
        · exact (H.total_chain a e ha hae).imp .inl id)
  · intro H hH c
    refine ⟨H.copyChain c, ?_, H.copyChain_spec c⟩
    rintro (a | a) (b | b) (d | d) h h'
    · exact hH _ _ _ h h'
    · rcases h' with h' | h'
      exacts [.inl (hH _ _ _ h h'), .inl (h' ▸ h)]
    · rcases h with h | h
      exacts [hH _ _ _ h h', show H.lt a d from h ▸ h']
    · rcases h with h | h
      exacts [.inl (hH _ _ _ h h'), .inl (show H.lt a d from h ▸ h')]
    · exact hH _ _ _ h h'
    · rcases h' with h' | h'
      exacts [hH _ _ _ h h', show H.lt a d from h' ▸ h]
    · exact hH _ _ _ h h'
    · exact hH _ _ _ h h'

theorem Posets.lawInterpolation : LawInterpolation Posets := by
  constructor
  · intro H hH e e' f _ hee hcf hef
    -- `x` comes right before the first event `b` with `e < b` on the chain of `f`
    obtain ⟨L, hL, g, x, h1, h2, h3⟩ := Posets.exists_insert hH f
      {a | (H.lt a e ∨ a = e) ∨ ∃ b, H.chain b = H.chain f ∧ ¬ H.lt e b ∧ (H.lt a b ∨ a = b)}
      {a | ∃ b, H.chain b = H.chain f ∧ H.lt e b ∧ (H.lt b a ∨ b = a)}
      (by
        rintro a b h ((h' | rfl) | ⟨d, h1, h2, h' | rfl⟩)
        exacts [.inl (.inl (hH _ _ _ h h')), .inl (.inl h), .inr ⟨d, h1, h2, .inl (hH _ _ _ h h')⟩,
          .inr ⟨b, h1, h2, .inl h⟩])
      (by
        rintro a b h ⟨d, h1, h2, h' | rfl⟩
        exacts [⟨d, h1, h2, .inl (hH _ _ _ h' h)⟩, ⟨d, h1, h2, .inl h⟩])
      (by
        rintro a ha b ⟨d, h1, h2, hb⟩
        have had : H.lt a d := by
          rcases ha with (h | rfl) | ⟨d', h1', h2', h⟩
          · exact hH _ _ _ h h2
          · exact h2
          · have hdd : H.lt d' d := (H.total_chain d' d (h1'.trans h1.symm) fun h => h2' (h ▸ h2)).resolve_right
              fun h => h2' (hH _ _ _ h2 h)
            rcases h with h | rfl
            exacts [hH _ _ _ h hdd, hdd]
        rcases hb with h | rfl
        exacts [hH _ _ _ had h, had])
      (fun a ha => by
        by_cases h : H.lt e a
        exacts [.inr ⟨a, ha, h, .inr rfl⟩, .inl (.inr ⟨a, ha, h, .inr rfl⟩)])
    refine ⟨L, hL, g, x, h1, h2, (h3 e).2.2 (.inl (.inr rfl)), fun h => ?_⟩
    rcases (h3 e').2.1 h with (h | rfl) | ⟨d, -, h4, h | rfl⟩
    exacts [H.irrefl _ (hH _ _ _ hee h), H.irrefl _ hee, h4 (hH _ _ _ hee h), h4 hee]
  · intro H hH e e' f f' _ _ hcf hef _ hff hn
    -- `x` comes right after the last event `d` with `d < f'` on the chain of `e`
    obtain ⟨L, hL, g, x, h1, h2, h3⟩ := Posets.exists_insert hH e
      {a | ∃ b, H.chain b = H.chain e ∧ H.lt b f' ∧ (H.lt a b ∨ a = b)}
      {a | (H.lt f' a ∨ f' = a) ∨ ∃ b, H.chain b = H.chain e ∧ ¬ H.lt b f' ∧ (H.lt b a ∨ b = a)}
      (by
        rintro a b h ⟨d, h1, h2, h' | rfl⟩
        exacts [⟨d, h1, h2, .inl (hH _ _ _ h h')⟩, ⟨b, h1, h2, .inl h⟩])
      (by
        rintro a b h ((h' | rfl) | ⟨d, h1, h2, h' | rfl⟩)
        exacts [.inl (.inl (hH _ _ _ h' h)), .inl (.inl h), .inr ⟨d, h1, h2, .inl (hH _ _ _ h' h)⟩,
          .inr ⟨d, h1, h2, .inl h⟩])
      (by
        rintro a ⟨d, h1, h2, ha⟩ b hb
        have hdb : H.lt d b := by
          rcases hb with (h | rfl) | ⟨d', h1', h2', h⟩
          · exact hH _ _ _ h2 h
          · exact h2
          · have hdd : H.lt d d' := (H.total_chain d d' (h1.trans h1'.symm) fun h => h2' (h ▸ h2)).resolve_right
              fun h => h2' (hH _ _ _ h h2)
            rcases h with h | rfl
            exacts [hH _ _ _ hdd h, hdd]
        rcases ha with h | rfl
        exacts [hH _ _ _ h hdb, hdb])
      (fun a ha => by
        by_cases h : H.lt a f'
        exacts [.inl ⟨a, ha, h, .inr rfl⟩, .inr (.inr ⟨a, ha, h, .inr rfl⟩)])
    refine ⟨L, hL, g, x, h1, h2, fun h => ?_, (h3 f').1.2 (.inl (.inr rfl))⟩
    rcases (h3 f).1.1 h with (h | rfl) | ⟨d, -, h4, h | rfl⟩
    exacts [H.irrefl _ (hH _ _ _ hff h), H.irrefl _ hff, h4 (hH _ _ _ h hff), h4 hff]

theorem Posets.lawUnboundedness : LawUnboundedness Posets := by
  intro H hH f c _
  obtain ⟨L, hL, g, x, h1, h2, h3⟩ := Posets.exists_insert hH c univ ∅ (fun _ _ _ _ => trivial)
    (fun _ _ _ h => h) (fun _ _ _ h => h.elim) fun _ _ => .inl trivial
  exact ⟨L, hL, g, x, h1, h2, (h3 f).1.not.2 id⟩

theorem Posets.nonempty : Posets.Nonempty :=
  ⟨⟨Unit, Unit, inferInstance, inferInstance, id, fun _ _ => False, fun _ => id, fun _ _ _ _ _ => fun h => h.elim,
    fun _ _ _ h => absurd rfl h⟩, fun _ _ _ h => h.elim⟩

/-- Proposition 5.5. -/
theorem exists_greatest : ∃ M : World, M.Hist = Posets ∧
    ∀ (M' : World) (P : Program) (v : P.Op → ℕ), Possible M' P v → Possible M P v := by
  obtain ⟨M, hM⟩ := exists_hist_eq_iff.2 ⟨Posets.nonempty, fun _ h => h, Posets.lawRestriction,
    Posets.lawJointEmbedding, Posets.lawDuplication, Posets.lawInterpolation, Posets.lawUnboundedness⟩
  exact ⟨M, hM, fun M' => possible_imp_iff_hist_subset.2 (hM ▸ M'.lawOrder)⟩

end PhysicalMemory
