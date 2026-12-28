module

public import PhysicalMemory.Greatest
public import PhysicalMemory.NoBound
public import PhysicalMemory.Examples

/-!
# No law can be omitted

Proposition 5.6 of the memory paper. For each of the six laws there is a set of histories that obeys the
other five and not this one.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- The six laws in order. -/
def Obeys (𝓗 : Set History) : Fin 6 → Prop :=
  ![LawOrder 𝓗, LawRestriction 𝓗, LawJointEmbedding 𝓗, LawDuplication 𝓗, LawInterpolation 𝓗,
    LawUnboundedness 𝓗]

/-- A small history, given by tables. -/
def History.ofTable (n : ℕ) [NeZero n] (ch : Fin n → ℕ) (r : Fin n → Fin n → Bool)
    (h1 : ∀ e, r e e = false)
    (h2 : ∀ e f g, ch e = ch f → ch f = ch g → r e f = true → r f g = true → r e g = true)
    (h3 : ∀ e f, ch e = ch f → e ≠ f → r e f = true ∨ r f e = true) : History where
  Chain := ℕ
  Event := Fin n
  finite := inferInstance
  nonempty := inferInstance
  chain := ch
  lt e f := r e f = true
  irrefl e := by rw [h1]; exact Bool.false_ne_true
  trans_chain := h2
  total_chain := h3

theorem LawRestriction.invariant {𝓗 : Set History} (h : LawRestriction 𝓗) : Invariant 𝓗 := by
  classical
  rintro H hH K ⟨g, hg⟩
  choose k hk using hg
  exact h H hH K ⟨⟨k, fun e f => by rw [← g.chain_iff, hk, hk], fun e f => by rw [← g.lt_iff, hk, hk]⟩⟩

/-- A new first event on the chain of `c`, after the events of `D`, which are on other chains. -/
theorem History.exists_first (H : History) (c : H.Event) (D U : Set H.Event)
    (hD : ∀ a ∈ D, H.chain a ≠ H.chain c) (hU : ∀ a, H.chain a = H.chain c → a ∈ U) :
    ∃ L : History, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g c) ∧
      ∀ f, (L.lt x (g f) ↔ f ∈ U) ∧ (L.lt (g f) x ↔ f ∈ D) :=
  ⟨_, H.insert_spec c D U (fun _ _ _ hb _ h => absurd hb (hD _ h)) (fun _ b _ hb _ _ => hU b hb)
    (fun a h _ _ ha _ => absurd ha (hD a h)) fun a ha => .inr (hU a ha)⟩

/-! ### Law I: all histories -/

theorem independent_order : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ LawRestriction 𝓗 ∧ LawJointEmbedding 𝓗 ∧
    LawDuplication 𝓗 ∧ LawInterpolation 𝓗 ∧ LawUnboundedness 𝓗 ∧ ¬ LawOrder 𝓗 := by
  refine ⟨univ, Posets.nonempty.mono (subset_univ _), fun _ _ _ _ => trivial,
    fun H _ K _ => ⟨_, trivial, H.sum_spec K⟩,
    ⟨fun H _ e => ⟨_, trivial, H.insert_spec e {f | H.lt f e ∨ f = e} {f | H.lt e f} ?_ ?_ ?_ ?_⟩,
      fun H _ c => ⟨_, trivial, H.copyChain_spec c⟩⟩,
    ⟨fun H _ e e' f hc _ hcf _ => ?_, fun H _ e e' f f' _ _ hcf _ hff hlt _ => ?_⟩, fun H _ f c hc => ?_, ?_⟩
  · rintro a b ha hb h (h' | rfl)
    exacts [.inl (H.trans_chain a b e (ha.trans hb.symm) hb h h'), .inl h]
  · exact fun a b ha hb h h' => H.trans_chain e a b ha.symm (ha.trans hb.symm) h' h
  · rintro a (h | rfl) b h' ha hb
    exacts [H.trans_chain a e b ha hb.symm h h', h']
  · intro a ha
    by_cases hae : a = e
    exacts [.inl (.inr hae), (H.total_chain a e ha hae).imp .inl id]
  · obtain ⟨L, g, x, h1, h2, h3⟩ := H.exists_first f {e} {a | H.chain a = H.chain f}
      (by rintro _ rfl; exact hcf.symm) fun _ h => h
    exact ⟨L, trivial, g, x, h1, h2, (h3 e).2.2 rfl, (h3 e').2.not.2 fun h => H.irrefl e (by
      cases (show e' = e from h); assumption)⟩
  · obtain ⟨L, g, x, h1, h2, h3⟩ := H.exists_first e ∅ {a | H.chain a = H.chain e ∨ a = f'}
      (fun _ h => h.elim) fun _ h => .inl h
    refine ⟨L, trivial, g, x, h1, h2, (h3 f).1.not.2 ?_, (h3 f').1.2 (.inr rfl)⟩
    rintro (h | rfl)
    exacts [hcf h, H.irrefl _ hlt]
  · obtain ⟨L, g, x, h1, h2, h3⟩ := H.exists_first c ∅ {a | H.chain a = H.chain c} (fun _ h => h.elim)
      fun _ h => h
    exact ⟨L, trivial, g, x, h1, h2, (h3 f).1.not.2 fun h => hc h.symm⟩
  · intro h
    exact absurd (h (.ofTable 3 (fun i => i) ![![false, true, false], ![false, false, true],
      ![false, false, false]] (by decide) (by decide) (by decide)) trivial
        (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) rfl rfl) Bool.false_ne_true

/-! ### Law II: at least two chains -/

theorem independent_restriction : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ Invariant 𝓗 ∧ LawOrder 𝓗 ∧
    LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧ LawInterpolation 𝓗 ∧ LawUnboundedness 𝓗 ∧
      ¬ LawRestriction 𝓗 := by
  let 𝓗 : Set History := {H | H ∈ Posets ∧ ∃ e f, H.chain e ≠ H.chain f}
  have hext : ∀ {H L : History}, H ∈ 𝓗 → L ∈ Posets → H.Emb L → L ∈ 𝓗 := by
    rintro H L ⟨-, e, f, h⟩ hL g
    exact ⟨hL, g e, g f, (g.chain_iff e f).not.2 h⟩
  let H₂ : History := .ofTable 2 (fun i => i) (fun _ _ => false) (by decide) (by decide) (by decide)
  let H₁ : History := .ofTable 1 (fun i => i) (fun _ _ => false) (by decide) (by decide) (by decide)
  have hH₂ : H₂ ∈ 𝓗 := ⟨fun _ _ _ h => absurd h Bool.false_ne_true, (0 : Fin 2), (1 : Fin 2),
    show (0 : ℕ) ≠ 1 by decide⟩
  refine ⟨𝓗, ⟨H₂, hH₂⟩, ?_, fun H hH => hH.1, fun H hH K hK => ?_,
    ⟨fun H hH e => ?_, fun H hH c => ?_⟩,
    ⟨fun H hH e e' f a b c d => ?_, fun H hH e e' f f' a b c d a' b' c' => ?_⟩, fun H hH f c hc => ?_, ?_⟩
  · rintro H ⟨hH, e, f, h⟩ K ⟨g, hg⟩
    exact ⟨Posets.lawRestriction.invariant H hH K ⟨g, hg⟩, g e, g f, (g.chain_iff e f).not.2 h⟩
  · obtain ⟨L, hL, g, h⟩ := Posets.lawJointEmbedding H hH.1 K hK.1
    exact ⟨L, hext hH hL g, g, h⟩
  · obtain ⟨L, hL, g, h⟩ := Posets.lawDuplication.1 H hH.1 e
    exact ⟨L, hext hH hL g, g, h⟩
  · obtain ⟨L, hL, g, h⟩ := Posets.lawDuplication.2 H hH.1 c
    exact ⟨L, hext hH hL g, g, h⟩
  · obtain ⟨L, hL, g, h⟩ := Posets.lawInterpolation.1 H hH.1 e e' f a b c d
    exact ⟨L, hext hH hL g, g, h⟩
  · obtain ⟨L, hL, g, h⟩ := Posets.lawInterpolation.2 H hH.1 e e' f f' a b c d a' b' c'
    exact ⟨L, hext hH hL g, g, h⟩
  · obtain ⟨L, hL, g, h⟩ := Posets.lawUnboundedness H hH.1 f c hc
    exact ⟨L, hext hH hL g, g, h⟩
  · intro h
    obtain ⟨-, e, f, hne⟩ := h H₂ hH₂ H₁ ⟨⟨fun _ => (0 : Fin 2), fun (e f : Fin 1) => by
      cases Subsingleton.elim e f; exact ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => Iff.rfl⟩⟩
    exact hne (congrArg H₁.chain (Subsingleton.elim (α := Fin 1) e f))

/-! ### Law III: two incomparable worlds -/

theorem independent_jointEmbedding : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧
    LawDuplication 𝓗 ∧ LawInterpolation 𝓗 ∧ LawUnboundedness 𝓗 ∧ ¬ LawJointEmbedding 𝓗 := by
  let X : Type := ({0, 1} : Set ℝ)
  have : Nonempty X := ⟨⟨0, by simp⟩⟩
  let M : World := .isolated (Fin 3)
  let N : World := .rest X
  -- three events without relations, and one event after two that are not related
  let H : History := .ofTable 3 (fun i => i) (fun _ _ => false) (by decide) (by decide) (by decide)
  let K : History := .ofTable 3 ![0, 1, 1] ![![false, false, true], ![false, false, true],
    ![false, false, false]] (by decide) (by decide) (by decide)
  have hsame : ∀ {W : World} {L : History} (O : L.Occurrence W) {e f : L.Event}, e ≠ f →
      O.line (L.chain e) = O.line (L.chain f) → L.lt e f ∨ L.lt f e := by
    intro W L O e f hef h
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact lt_asymm ((W.lt_arr_iff h).1 (O.lt_arr hef h1)) ((W.lt_arr_iff h.symm).1 (O.lt_arr hef.symm h2))
  have hln : ∀ e f : Fin 3, (e : ℕ) ≠ f → Fin.ofNat 3 e ≠ Fin.ofNat 3 f := by decide
  have hH : H ∈ M.Hist := by
    refine ⟨⟨fun c : ℕ => Fin.ofNat 3 c,
      fun _ => ⟨0, trivial⟩, fun _ _ _ h => absurd h Bool.false_ne_true,
      fun _ _ _ h => absurd h Bool.false_ne_true, fun (e : Fin 3) (f : Fin 3) h _ => ?_⟩⟩
    refine (WithTop.coe_lt_top _).trans_eq (isolatedArr_ne (L := Fin 3) (hln e f h) _).symm
  have hK : K ∈ N.Hist := by
    let x : X := ⟨0, by simp⟩
    let y : X := ⟨1, by simp⟩
    have hxy : dist x y = 1 := by change |(0 : ℝ) - 1| = 1; norm_num
    have hyx : dist y x = 1 := (dist_comm _ _).trans hxy
    have hlt : ∀ s t d : ℝ, s + d < t → ((⟨s + d, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) <
        (⟨t, trivial⟩ : (univ : Set ℝ)) := fun _ _ _ h => WithTop.coe_lt_coe.2 h
    refine ⟨⟨fun c : ℕ => if c = 0 then x else y, fun (e : Fin 3) => ⟨if e = 2 then 2 else 0, trivial⟩,
      fun (e : Fin 3) (f : Fin 3) hc h => ?_, fun (e : Fin 3) (f : Fin 3) hc h => ?_,
      fun (e : Fin 3) (f : Fin 3) hc h => ?_⟩⟩
    · fin_cases e <;> fin_cases f <;> first
        | exact absurd h Bool.false_ne_true
        | exact absurd hc (show ¬ ((0 : ℕ) = 1) by decide)
        | exact show ((0 : ℝ) < 2) by norm_num
    · fin_cases e <;> fin_cases f <;> first
        | exact absurd h Bool.false_ne_true
        | exact absurd rfl hc
        | exact WithTop.coe_lt_coe.2 (show (0 : ℝ) + dist x y < 2 by rw [hxy]; norm_num)
    · fin_cases e <;> fin_cases f <;> first
        | exact absurd rfl hc
        | exact absurd rfl h
        | exact WithTop.coe_lt_coe.2 (show (0 : ℝ) < 0 + dist x y by rw [hxy]; norm_num)
        | exact WithTop.coe_lt_coe.2 (show (0 : ℝ) < 0 + dist y x by rw [hyx]; norm_num)
        | exact WithTop.coe_lt_coe.2 (show (0 : ℝ) < 2 + dist y x by rw [hyx]; norm_num)
  obtain ⟨h0, h1, h2, h4, h5, h6⟩ := exists_iUnion_hist_iff.1 ⟨{M, N}, ⟨M, by simp⟩, rfl⟩
  refine ⟨_, h0, h1, h2, h4, h5, h6, fun h3 => ?_⟩
  obtain ⟨L, hL, g, g', -⟩ := h3 H (by simp [hH]) K (by simp [hK])
  have hL : L ∈ M.Hist ∨ L ∈ N.Hist := by simpa using hL
  rcases hL with ⟨⟨O⟩⟩ | ⟨⟨O⟩⟩
  · -- with isolated lines, both events are on the line of the third
    let line : L.Chain → Fin 3 := O.line
    have key : ∀ e f : Fin 3, K.lt e f → line (L.chain (g' e)) = line (L.chain (g' f)) := by
      intro e f h
      by_contra hne
      have h' := (O.arr_lt_iff _ _).2 ((g'.lt_iff e f).2 h)
      exact not_top_lt ((isolatedArr_ne (L := Fin 3) hne _).symm.trans_lt h')
    have h7 := hsame O (e := g' (0 : Fin 3)) (f := g' (1 : Fin 3))
      (g'.injective.ne (show (0 : Fin 3) ≠ 1 by decide)) ((key 0 2 rfl).trans (key 1 2 rfl).symm)
    exact h7.elim (fun h => Bool.false_ne_true ((g'.lt_iff (0 : Fin 3) (1 : Fin 3)).1 h))
      fun h => Bool.false_ne_true ((g'.lt_iff (1 : Fin 3) (0 : Fin 3)).1 h)
  · -- two of three events are on one of two lines
    have : Fintype X := (Set.toFinite _).fintype
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (α := Fin 3) (β := X)
      (fun i : Fin 3 => (O.line (L.chain (g i)) : X)) (by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          Set.ncard_pair (zero_ne_one' ℝ)]
        decide)
    have h7 := hsame O (g.injective.ne hij) h
    exact h7.elim (fun h => Bool.false_ne_true ((g.lt_iff i j).1 h))
      fun h => Bool.false_ne_true ((g.lt_iff j i).1 h)

/-! ### Law IV: no signals -/

theorem independent_duplication : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧
    LawJointEmbedding 𝓗 ∧ LawInterpolation 𝓗 ∧ LawUnboundedness 𝓗 ∧ ¬ LawDuplication 𝓗 := by
  let 𝓗 : Set History := {H | ∀ e f, H.lt e f → H.chain e = H.chain f}
  let H₁ : History := .ofTable 1 (fun i => i) (fun _ _ => false) (by decide) (by decide) (by decide)
  have hH₁ : H₁ ∈ 𝓗 := fun _ _ h => absurd h Bool.false_ne_true
  refine ⟨𝓗, ⟨H₁, hH₁⟩, fun H hH e f g h h' => H.trans_chain e f g (hH _ _ h) (hH _ _ h') h h', ?_,
    fun H hH K hK => ⟨H.sum K, ?_, H.sum_spec K⟩,
    ⟨fun H hH e e' f _ _ hcf h => absurd (hH e f h).symm hcf,
      fun H hH e e' f f' _ _ hcf h => absurd (hH e f h).symm hcf⟩, fun H hH f c hc => ?_, fun h => ?_⟩
  · rintro H hH K ⟨g⟩ e f h
    exact (g.chain_iff e f).1 (hH _ _ ((g.lt_iff e f).2 h))
  · rintro (a | a) (b | b) h
    exacts [congrArg Sum.inl (hH a b h), h.elim, h.elim, congrArg Sum.inr (hK a b h)]
  · obtain ⟨L, g, x, h1, h2, h3⟩ := H.exists_first c ∅ {a | H.chain a = H.chain c} (fun _ h => h.elim)
      fun _ h => h
    refine ⟨L, fun a b h => ?_, g, x, h1, h2, (h3 f).1.not.2 fun h => hc h.symm⟩
    by_cases ha : a = x <;> by_cases hb : b = x
    · rw [ha, hb]
    · subst ha
      obtain ⟨b, rfl⟩ := h1.2.1 b hb
      exact h2.trans ((g.chain_iff _ _).2 ((h3 b).1.1 h)).symm
    · subst hb
      obtain ⟨a, rfl⟩ := h1.2.1 a ha
      exact ((h3 a).2.1 h).elim
    · obtain ⟨a, rfl⟩ := h1.2.1 a ha
      obtain ⟨b, rfl⟩ := h1.2.1 b hb
      exact (g.chain_iff _ _).2 (hH a b ((g.lt_iff a b).1 h))
  · obtain ⟨L, hL, g, g', -, -, hc, -, hlt⟩ := h.2 H₁ hH₁ (0 : Fin 1)
    exact hc ⟨(0 : Fin 1), rfl⟩ (0 : Fin 1)
      (hL _ _ ((hlt ⟨(0 : Fin 1), rfl⟩ (0 : Fin 1)).2.2 (.inr rfl))).symm

/-! ### Law V: orders without N -/

/-- There are no four events with `a < c`, `b < c`, `b < d` and no other relations. -/
def History.NFree (H : History) : Prop := ∀ a b c d, H.lt a c → H.lt b c → H.lt b d →
  ¬ H.lt a b → ¬ H.lt b a → ¬ H.lt a d → ¬ H.lt d a → ¬ H.lt c d → ¬ H.lt d c → False

/-- Replacing an event by a chain does not produce an N. -/
theorem History.NFree.of_blowUp {H L : History} (hH : H.NFree) (π : L.Event → H.Event)
    (h1 : ∀ x y, π x ≠ π y → (L.lt x y ↔ H.lt (π x) (π y)))
    (h2 : ∀ x y, π x = π y → x ≠ y → L.lt x y ∨ L.lt y x) : L.NFree := by
  intro a b c d hac hbc hbd hab hba had hda hcd hdc
  have h3 : ∀ x y, x ≠ y → ¬ L.lt x y → ¬ L.lt y x → π x ≠ π y := fun x y hxy h h' h'' =>
    (h2 x y h'' hxy).elim h h'
  have nab : π a ≠ π b := h3 a b (by rintro rfl; exact had hbd) hab hba
  have nad : π a ≠ π d := h3 a d (by rintro rfl; exact hba hbd) had hda
  have ncd : π c ≠ π d := h3 c d (by rintro rfl; exact had hac) hcd hdc
  have nac : π a ≠ π c := fun h => hba ((h1 b a nab.symm).2 (h ▸ (h1 b c (h ▸ nab.symm)).1 hbc))
  have nbc : π b ≠ π c := fun h => hab ((h1 a b nab).2 (h ▸ (h1 a c nac).1 hac))
  have nbd : π b ≠ π d := fun h => hdc ((h1 d c ncd.symm).2 (h ▸ (h1 b c nbc).1 hbc))
  exact hH (π a) (π b) (π c) (π d) ((h1 _ _ nac).1 hac) ((h1 _ _ nbc).1 hbc) ((h1 _ _ nbd).1 hbd)
    ((h1 _ _ nab).not.1 hab) ((h1 _ _ nab.symm).not.1 hba) ((h1 _ _ nad).not.1 had)
    ((h1 _ _ nad.symm).not.1 hda) ((h1 _ _ ncd).not.1 hcd) ((h1 _ _ ncd.symm).not.1 hdc)

/-- The partial orders without N obey all laws except law V. -/
theorem nFree_laws : let 𝓗 : Set History := {H | H ∈ Posets ∧ H.NFree}
    𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧ LawUnboundedness 𝓗 ∧
      ¬ LawInterpolation 𝓗 := by
  intro 𝓗
  -- two chains `0 < 1` and `2 < 3`, where `0` and `1` are before `3`
  let H₀ : History := .ofTable 4 ![0, 0, 1, 1] ![![false, true, false, true], ![false, false, false, true],
    ![false, false, false, true], ![false, false, false, false]] (by decide) (by decide) (by decide)
  have hH₀ : H₀ ∈ 𝓗 := by
    constructor
    · change ∀ e f g : Fin 4, _ = true → _ = true → _ = true
      decide
    · have key : ∀ a b c d : Fin 4, let r : Fin 4 → Fin 4 → Bool := ![![false, true, false, true],
          ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]]
          (r a c && r b c && r b d && !r a b && !r b a && !r a d && !r d a && !r c d && !r d c) = false := by
        decide
      intro a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
      have h := key a b c d
      simp only [show _ = true from h1, show _ = true from h2, show _ = true from h3,
        Bool.eq_false_iff.2 h4, Bool.eq_false_iff.2 h5, Bool.eq_false_iff.2 h6, Bool.eq_false_iff.2 h7,
        Bool.eq_false_iff.2 h8, Bool.eq_false_iff.2 h9] at h
      exact absurd h (by decide)
  refine ⟨⟨H₀, hH₀⟩, fun H hH => hH.1, ?_, fun H hH K hK => ?_, ⟨fun H hH e => ?_, fun H hH c => ?_⟩,
    fun H hH f c hc => ?_, fun h => ?_⟩
  · rintro H ⟨hH, hN⟩ K ⟨g⟩
    refine ⟨Posets.lawRestriction H hH K ⟨g⟩, fun a b c d => ?_⟩
    simp only [← g.lt_iff]
    exact hN _ _ _ _
  · refine ⟨H.sum K, ⟨?_, ?_⟩, H.sum_spec K⟩
    · rintro (a | a) (b | b) (d | d) h h' <;> first
        | exact h.elim | exact h'.elim | exact hH.1 a b d h h' | exact hK.1 a b d h h'
    · rintro (a | a) (b | b) (c | c) (d | d) h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> first
        | exact h1.elim | exact h2.elim | exact h3.elim | exact hH.2 a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
        | exact hK.2 a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  · obtain ⟨L, hL, g, x, hx, hc, hlt⟩ := Posets.lawDuplication.1 H hH.1 e
    refine ⟨L, ⟨hL, ?_⟩, g, x, hx, hc, hlt⟩
    have hπ : ∀ y, ∃ p, y = g p ∨ (y = x ∧ p = e) := fun y => by
      by_cases h : y = x
      · exact ⟨e, .inr ⟨h, rfl⟩⟩
      · obtain ⟨p, h⟩ := hx.2.1 y h; exact ⟨p, .inl h.symm⟩
    choose π hπ using hπ
    refine hH.2.of_blowUp π (fun y z h => ?_) fun y z h hyz => ?_
    · rcases hπ y with hy | ⟨hy, hy'⟩ <;> rcases hπ z with hz | ⟨hz, hz'⟩
      · rw [hy, hz, g.lt_iff, ← hy, ← hz]
      · rw [hz'] at h ⊢; rw [hy, hz, (hlt _).2, ← hy]; exact or_iff_left h
      · rw [hy'] at h ⊢; rw [hy, hz, (hlt _).1, ← hz]
      · exact absurd (hy'.trans hz'.symm) h
    · rcases hπ y with hy | ⟨hy, hy'⟩ <;> rcases hπ z with hz | ⟨hz, hz'⟩
      · exact absurd (hy.trans ((congrArg g h).trans hz.symm)) hyz
      · refine .inl ?_; rw [hy, hz]; exact (hlt _).2.2 (.inr (h.trans hz'))
      · refine .inr ?_; rw [hy, hz]; exact (hlt _).2.2 (.inr (h.symm.trans hy'))
      · exact absurd (hy.trans hz.symm) hyz
  · obtain ⟨L, hL, g, g', hx, hc, hc', hl, hlt⟩ := Posets.lawDuplication.2 H hH.1 c
    refine ⟨L, ⟨hL, ?_⟩, g, g', hx, hc, hc', hl, hlt⟩
    have hπ : ∀ y, ∃ p, y = g p ∨ ∃ h, y = g' ⟨p, h⟩ := fun y => by
      rcases hx y with ⟨p, h⟩ | ⟨⟨p, h'⟩, h⟩
      exacts [⟨p, .inl h.symm⟩, ⟨p, .inr ⟨h', h.symm⟩⟩]
    choose π hπ using hπ
    refine hH.2.of_blowUp π (fun y z h => ?_) fun y z h hyz => ?_
    · rcases hπ y with hy | ⟨hy', hy⟩ <;> rcases hπ z with hz | ⟨hz', hz⟩
      · rw [hy, hz, g.lt_iff, ← hy, ← hz]
      · rw [hy, hz, (hlt _ _).2, ← hy, ← hz]; exact or_iff_left h
      · rw [hy, hz, (hlt _ _).1, ← hy, ← hz]
      · rw [hy, hz, hl, ← hy, ← hz]
    · rcases hπ y with hy | ⟨hy', hy⟩ <;> rcases hπ z with hz | ⟨hz', hz⟩
      · exact absurd (hy.trans ((congrArg g h).trans hz.symm)) hyz
      · refine .inl ?_; rw [hy, hz]; exact (hlt _ _).2.2 (.inr h)
      · refine .inr ?_; rw [hy, hz]; exact (hlt _ _).2.2 (.inr h.symm)
      · exact absurd (hy.trans ((congrArg g' (Subtype.ext h)).trans hz.symm)) hyz
  · obtain ⟨L, hL, g, x, h1, h2, h3⟩ := Posets.exists_insert hH.1 c univ ∅ (fun _ _ _ _ => trivial)
      (fun _ _ _ h => h) (fun _ _ _ h => h.elim) fun _ _ => .inl trivial
    refine ⟨L, ⟨hL, ?_⟩, g, x, h1, h2, (h3 f).1.not.2 id⟩
    -- the new event is after all others
    have hlast : ∀ y, ¬ L.lt x y := fun y => by
      by_cases hy : y = x
      · subst hy; exact L.irrefl _
      · obtain ⟨p, rfl⟩ := h1.2.1 y hy; exact (h3 p).1.not.2 id
    have hall : ∀ y, y ≠ x → L.lt y x := fun y hy => by
      obtain ⟨p, rfl⟩ := h1.2.1 y hy; exact (h3 p).2.2 trivial
    intro a b c d hac hbc hbd hab hba had hda hcd hdc
    have ha : a ≠ x := by rintro rfl; exact hlast _ hac
    have hb : b ≠ x := by rintro rfl; exact hlast _ hbc
    have hcd' : c ≠ d := by rintro rfl; exact had hac
    have hc : c ≠ x := by rintro rfl; exact hdc (hall d hcd'.symm)
    have hd : d ≠ x := by rintro rfl; exact hcd (hall c hcd')
    obtain ⟨a, rfl⟩ := h1.2.1 a ha
    obtain ⟨b, rfl⟩ := h1.2.1 b hb
    obtain ⟨c, rfl⟩ := h1.2.1 c hc
    obtain ⟨d, rfl⟩ := h1.2.1 d hd
    rw [g.lt_iff] at hac hbc hbd hab hba had hda hcd hdc
    exact hH.2 a b c d hac hbc hbd hab hba had hda hcd hdc
  · obtain ⟨L, ⟨hL, hN⟩, g, x, hx, hc, h1, h2⟩ := h.1 H₀ hH₀ (0 : Fin 4) (1 : Fin 4) (3 : Fin 4) rfl rfl
      (show (1 : ℕ) ≠ 0 by decide) rfl
    have t : ∀ i j : Fin 4, H₀.lt i j → L.lt (g i) (g j) := fun i j h => (g.lt_iff i j).2 h
    have n : ∀ i j : Fin 4, ¬ H₀.lt i j → ¬ L.lt (g i) (g j) := fun i j h => (g.lt_iff i j).not.2 h
    have h23 : L.chain (g (2 : Fin 4)) = L.chain x :=
      ((g.chain_iff (2 : Fin 4) (3 : Fin 4)).2 rfl).trans hc.symm
    have h02 := n 0 2 Bool.false_ne_true
    have h2x : L.lt (g (2 : Fin 4)) x := (L.total_chain _ _ h23 (by rintro rfl; exact h02 h1)).resolve_right
      fun h => h02 (hL _ _ _ h1 h)
    exact hN (g (2 : Fin 4)) (g (0 : Fin 4)) x (g (1 : Fin 4)) h2x h1 (t 0 1 rfl)
      (n 2 0 Bool.false_ne_true) h02 (n 2 1 Bool.false_ne_true) (n 1 2 Bool.false_ne_true)
      (fun h => n 2 1 Bool.false_ne_true (hL _ _ _ h2x h)) h2

/-! ### Law VI: a line whose whole history lies in the past of an event -/

open Classical in

theorem independent_interpolation : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧
    LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧ LawUnboundedness 𝓗 ∧ ¬ LawInterpolation 𝓗 := ⟨_, nFree_laws⟩

/-- All signals to the line `1` arrive when they are sent, and no others. -/
noncomputable def funnelArr (p q : Fin 3) (s : (univ : Set ℝ)) : WithTop (univ : Set ℝ) :=
  if p = q ∨ q = 1 then s else ⊤

theorem funnelArr_eq {p q : Fin 3} (h : p = q ∨ q = 1) (s) : funnelArr p q s = s := ite_eq_left h

theorem funnelArr_ne {p q : Fin 3} (h : ¬ (p = q ∨ q = 1)) (s) : funnelArr p q s = ⊤ := ite_eq_right h

theorem funnelArr_lt {p q : Fin 3} {s t : (univ : Set ℝ)} :
    funnelArr p q s < t ↔ (p = q ∨ q = 1) ∧ (s : ℝ) < t := by
  by_cases h : p = q ∨ q = 1
  · rw [funnelArr_eq h, WithTop.coe_lt_coe]; exact (and_iff_right h).symm
  · rw [funnelArr_ne h]; exact ⟨fun h => absurd h not_top_lt, fun h' => absurd h'.1 h⟩

theorem lt_funnelArr {p q : Fin 3} {s t : (univ : Set ℝ)} (h : p = q ∨ q = 1 → (t : ℝ) < s) :
    t < funnelArr p q s := by
  by_cases h' : p = q ∨ q = 1
  · rw [funnelArr_eq h', WithTop.coe_lt_coe]; exact h h'
  · rw [funnelArr_ne h']; exact WithTop.coe_lt_top _

/-- Three lines, with signals only to the line `1`. -/
noncomputable def World.funnel : World where
  Line := Fin 3
  nonempty := inferInstance
  clock _ := univ
  clock_isOpen _ := isOpen_univ
  clock_ordConnected _ := ordConnected_univ
  clock_nonempty _ := univ_nonempty
  arr := funnelArr
  arr_self _ s := funnelArr_eq (.inl rfl) s
  arr_isArrival p q := by
    by_cases h : p = q ∨ q = 1
    · rw [show funnelArr p q = fun s : (univ : Set ℝ) => (s : WithTop (univ : Set ℝ)) from
        funext (funnelArr_eq h)]
      exact ⟨by simp [IsLowerSet], by simp, fun _ _ _ _ h => WithTop.coe_lt_coe.2 h,
        fun _ t _ _ => ⟨t, rfl⟩, by simp⟩
    · rw [show funnelArr p q = fun _ => ⊤ from funext (funnelArr_ne h)]
      exact ⟨by simp [IsLowerSet], by simp, fun _ h => absurd rfl h,
        fun _ _ _ ⟨_, h⟩ => absurd h WithTop.top_ne_coe, by simp⟩
  relay p q r s t h := by
    by_cases hpq : p = q ∨ q = 1
    · rw [funnelArr_eq hpq] at h
      cases WithTop.coe_injective h
      by_cases hqr : q = r ∨ r = 1
      · rw [funnelArr_eq hqr, funnelArr_eq (hqr.elim (fun h => h ▸ hpq) .inr)]
      · rw [funnelArr_ne hqr]; exact le_top
    · exact absurd ((funnelArr_ne hpq s).symm.trans h) WithTop.top_ne_coe

/-- The line `0` exists before the time `0`, and the line `2` after it. -/
def funnelTimes (p : Fin 3) : Set (univ : Set ℝ) := {t | (p = 0 → (t : ℝ) < 0) ∧ (p = 2 → (0 : ℝ) < t)}

theorem openIn_funnelTimes : World.funnel.OpenIn funnelTimes := by
  intro (p : Fin 3) (t : (univ : Set ℝ)) ht
  suffices h : ∃ l u : ℝ, l < t ∧ (t : ℝ) < u ∧ ∀ s : ℝ, l ≤ s → s ≤ u → (p = 0 → s < 0) ∧ (p = 2 → 0 < s) by
    obtain ⟨l, u, h1, h2, h3⟩ := h
    exact ⟨(⟨l, trivial⟩ : (univ : Set ℝ)), (⟨u, trivial⟩ : (univ : Set ℝ)), h1, h2, fun s h h' => h3 _ h h'⟩
  by_cases h0 : p = 0
  · have h := ht.1 h0
    exact ⟨t - 1, t / 2, by linarith, by linarith, fun s _ _ => ⟨fun _ => by linarith, fun h2 => by
      rw [h0] at h2; exact absurd h2 (by decide)⟩⟩
  by_cases h2 : p = 2
  · have h := ht.2 h2
    exact ⟨t / 2, t + 1, by linarith, by linarith, fun s _ _ => ⟨fun h => absurd h h0, fun _ => by linarith⟩⟩
  exact ⟨t - 1, t + 1, by linarith, by linarith, fun s _ _ => ⟨fun h => absurd h h0, fun h => absurd h h2⟩⟩

theorem independent_unboundedness : ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧
    LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧ LawInterpolation 𝓗 ∧ ¬ LawUnboundedness 𝓗 := by
  let M := World.funnel
  -- the events `c`, `h` and the chain `f₀ < f₁ < f`, where `c` reaches `f₁` and `f`, and `h` reaches `f`
  let H : History := .ofTable 5 ![0, 1, 2, 2, 2] ![![false, false, false, true, true],
    ![false, false, false, false, true], ![false, false, false, true, true],
    ![false, false, false, false, true], ![false, false, false, false, false]]
    (by decide) (by decide) (by decide)
  have hH : H ∈ M.HistIn funnelTimes := by
    let line : ℕ → Fin 3 := fun c => if c = 0 then 0 else if c = 1 then 2 else 1
    let time : Fin 5 → ℤ := ![-2, 1, -3, -1, 2]
    have h1 : ∀ e f : Fin 5, H.lt e f → time e < time f := by
      change ∀ e f : Fin 5, _ = true → _; decide
    have h2 : ∀ e f : Fin 5, H.lt e f → line (H.chain e) = line (H.chain f) ∨ line (H.chain f) = 1 := by
      change ∀ e f : Fin 5, _ = true → _ = _ ∨ _ = (1 : Fin 3); decide
    have h3 : ∀ e f : Fin 5, e ≠ f → ¬ H.lt e f →
        (line (H.chain e) = line (H.chain f) ∨ line (H.chain f) = 1) → time f < time e := by
      change ∀ e f : Fin 5, _ → ¬ (_ = true) → (_ = _ ∨ _ = (1 : Fin 3)) → _; decide
    have h4 : ∀ e : Fin 5, (line (H.chain e) = 0 → time e < 0) ∧ (line (H.chain e) = 2 → 0 < time e) := by
      decide
    refine ⟨⟨line, fun e : Fin 5 => ⟨time e, trivial⟩, fun e f _ h => ?_, fun e f _ h => ?_, fun e f hc h => ?_⟩,
      fun e => ⟨fun h => Int.cast_lt_zero.2 ((h4 e).1 h), fun h => Int.cast_pos.2 ((h4 e).2 h)⟩⟩
    · exact show ((time e : ℤ) : ℝ) < (time f : ℤ) from Int.cast_lt.2 (h1 e f h)
    · exact funnelArr_lt.2 ⟨h2 e f h, Int.cast_lt.2 (h1 e f h)⟩
    · refine lt_funnelArr fun h' => Int.cast_lt.2 (h3 e f (fun h => hc (congrArg _ h)) h h')
  refine ⟨_, ⟨H, hH⟩, M.lawOrder_in, M.lawRestriction_in, M.lawJointEmbedding_in openIn_funnelTimes,
    M.lawDuplication_in openIn_funnelTimes, M.lawInterpolation_in ?_ ?_, fun h => ?_⟩
  · intro p
    exact ⟨fun x hx y hy z hz => ⟨fun h => lt_of_le_of_lt (show (z : ℝ) ≤ y from hz.2) (hy.1 h),
      fun h => lt_of_lt_of_le (hx.2 h) (show (x : ℝ) ≤ z from hz.1)⟩⟩
  · intro (p : Fin 3) (q : Fin 3) s h hpq
    have hq : q = 1 := by
      by_contra hq
      exact h (funnelArr_ne (by rintro (h | h); exacts [hpq h, hq h]) s)
    subst hq
    exact eq_univ_of_forall fun t => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · obtain ⟨L, ⟨O, hO⟩, g, x, hx, hcx, hxf⟩ := h H hH (4 : Fin 5) (0 : Fin 5) (show (0 : ℕ) ≠ 2 by decide)
    let l : L.Event → Fin 3 := fun e => O.line (L.chain e)
    let t : L.Event → ℝ := fun e => (O.time e : (univ : Set ℝ))
    have hlt : ∀ a b, L.lt a b ↔ (l a = l b ∨ l b = 1) ∧ t a < t b := fun a b =>
      (O.arr_lt_iff a b).symm.trans (funnelArr_lt (p := l a) (q := l b))
    have hsame : ∀ a b, a ≠ b → l a = l b → L.lt a b ∨ L.lt b a := by
      intro a b hab h
      rcases lt_trichotomy (t a) (t b) with h' | h' | h'
      · exact .inl ((hlt a b).2 ⟨.inl h, h'⟩)
      · refine absurd ?_ (O.generic a b hab)
        exact (funnelArr_eq (p := l a) (q := l b) (.inl h) _).trans (congrArg _ (Subtype.ext h'))
      · exact .inr ((hlt b a).2 ⟨.inl h.symm, h'⟩)
    have y : ∀ i j : Fin 5, H.lt i j → (l (g i) = l (g j) ∨ l (g j) = 1) ∧ t (g i) < t (g j) :=
      fun i j h => (hlt _ _).1 ((g.lt_iff i j).2 h)
    have n : ∀ i j : Fin 5, ¬ H.lt i j → ¬ L.lt (g i) (g j) := fun i j h => (g.lt_iff i j).not.2 h
    have d : ∀ i j : Fin 5, i ≠ j → ¬ H.lt i j → ¬ H.lt j i → l (g i) ≠ l (g j) := fun i j hij h h' h'' =>
      (hsame _ _ (g.injective.ne hij) h'').elim (n i j h) (n j i h')
    have hl : ∀ i j : Fin 5, H.chain i = H.chain j → l (g i) = l (g j) := fun i j h =>
      congrArg O.line ((g.chain_iff i j).2 h)
    have h01 := d 0 1 (by decide) Bool.false_ne_true Bool.false_ne_true
    have h02 := d 0 2 (by decide) Bool.false_ne_true Bool.false_ne_true
    have h12 := d 1 2 (by decide) Bool.false_ne_true Bool.false_ne_true
    have h23 := hl 2 3 rfl
    have h24 := hl 2 4 rfl
    have h4 : l (g (4 : Fin 5)) = 1 := (y 0 4 rfl).1.resolve_left (h24 ▸ h02)
    have h3 : l (g (3 : Fin 5)) = 1 := h23.symm.trans (h24.trans h4)
    have h2 : l (g (2 : Fin 5)) = 1 := h23.trans h3
    rw [h2] at h02 h12
    have hlx : l x = l (g (0 : Fin 5)) := congrArg O.line hcx
    have c3 : ∀ a b : Fin 3, a ≠ b → a ≠ 1 → b ≠ 1 → a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0 := by decide
    rcases c3 _ _ h01 h02 h12 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · -- `c` is on the line `0`, so `x` is before the time `0`, and `f` is after it
      have a1 : t x < 0 := (hO x).1 (hlx.trans h0)
      have a2 : 0 < t (g (1 : Fin 5)) := (hO _).2 h1
      exact hxf ((hlt _ _).2 ⟨.inr h4, a1.trans (a2.trans (y 1 4 rfl).2)⟩)
    · -- otherwise `h` would reach `f₁`
      have a1 : 0 < t (g (0 : Fin 5)) := (hO _).2 h0
      have a2 : t (g (1 : Fin 5)) < 0 := (hO _).1 h1
      exact n 1 3 Bool.false_ne_true ((hlt _ _).2 ⟨.inr h3, a2.trans (a1.trans (y 0 3 rfl).2)⟩)

/-! ### The proposition -/

/-- For each law there is a set of histories that obeys the other five and not this one. -/
theorem exists_obeys_iff_ne (i : Fin 6) :
    ∃ 𝓗 : Set History, 𝓗.Nonempty ∧ Invariant 𝓗 ∧ ∀ j, Obeys 𝓗 j ↔ j ≠ i := by
  have key : ∀ 𝓗 : Set History, (∀ j, Obeys 𝓗 j ↔ j ≠ i) ↔
      (LawOrder 𝓗 ↔ 0 ≠ i) ∧ (LawRestriction 𝓗 ↔ 1 ≠ i) ∧ (LawJointEmbedding 𝓗 ↔ 2 ≠ i) ∧
        (LawDuplication 𝓗 ↔ 3 ≠ i) ∧ (LawInterpolation 𝓗 ↔ 4 ≠ i) ∧ (LawUnboundedness 𝓗 ↔ 5 ≠ i) :=
    fun 𝓗 => ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩, fun ⟨h0, h1, h2, h3, h4, h5⟩ j => by
      fin_cases j; exacts [h0, h1, h2, h3, h4, h5]⟩
  simp only [key]
  fin_cases i
  · obtain ⟨𝓗, h, h1, h2, h3, h4, h5, h0⟩ := independent_order
    exact ⟨𝓗, h, h1.invariant, by simp [h0, h1, h2, h3, h4, h5]⟩
  · obtain ⟨𝓗, h, hi, h0, h2, h3, h4, h5, h1⟩ := independent_restriction
    exact ⟨𝓗, h, hi, by simp [h0, h1, h2, h3, h4, h5]⟩
  · obtain ⟨𝓗, h, h0, h1, h3, h4, h5, h2⟩ := independent_jointEmbedding
    exact ⟨𝓗, h, h1.invariant, by simp [h0, h1, h2, h3, h4, h5]⟩
  · obtain ⟨𝓗, h, h0, h1, h2, h4, h5, h3⟩ := independent_duplication
    exact ⟨𝓗, h, h1.invariant, by simp [h0, h1, h2, h3, h4, h5]⟩
  · obtain ⟨𝓗, h, h0, h1, h2, h3, h5, h4⟩ := independent_interpolation
    exact ⟨𝓗, h, h1.invariant, by simp [h0, h1, h2, h3, h4, h5]⟩
  · obtain ⟨𝓗, h, h0, h1, h2, h3, h4, h5⟩ := independent_unboundedness
    exact ⟨𝓗, h, h1.invariant, by simp [h0, h1, h2, h3, h4, h5]⟩

end PhysicalMemory
