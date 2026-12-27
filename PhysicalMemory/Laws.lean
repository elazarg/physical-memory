module

public import PhysicalMemory.Frame
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The laws characterize the worlds

Theorem 5.1 and Corollary 5.4 of the memory paper. The chains of a frame become the lines of a world. By
Cantor's theorem the events of a chain have the rational numbers as times, and the arrival time of a signal
is given by the pairs of events that are related.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- The clock of all lines below. -/
local notation "𝕋" => (univ : Set ℝ)

theorem le_of_forall_coe_lt {x y : WithTop 𝕋} (h : ∀ u : 𝕋, y < u → x < u) : x ≤ y := by
  by_contra hn
  have hlt := not_le.1 hn
  obtain ⟨y', rfl⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
  by_cases hx : x = ⊤
  · subst hx
    exact absurd (h ⟨(y' : ℝ) + 1, trivial⟩ (WithTop.coe_lt_coe.2 (show (y' : ℝ) < y' + 1 by linarith)))
      not_top_lt
  · obtain ⟨x', rfl⟩ := WithTop.ne_top_iff_exists.1 hx
    exact lt_irrefl _ (h x' hlt)

/-- A function with values in the extended line is determined by the relation "arrives before". -/
theorem exists_arrival (R : ℝ → ℝ → Prop) (hup : ∀ s t t', R s t → t ≤ t' → R s t')
    (hopen : ∀ s t, R s t → ∃ t' < t, R s t') (hbdd : ∀ s, ∃ b, ∀ t, R s t → b ≤ t) :
    ∃ α : 𝕋 → WithTop 𝕋, ∀ s t : 𝕋, α s < t ↔ R s t := by
  classical
  have h : ∀ s : 𝕋, ∃ x : WithTop 𝕋, ∀ t : 𝕋, x < t ↔ R s t := by
    intro s
    by_cases hs : ∃ t, R s t
    · have hb : BddBelow {t | R s t} := let ⟨b, hb⟩ := hbdd s; ⟨b, fun t ht => hb t ht⟩
      refine ⟨((⟨sInf {t | R s t}, trivial⟩ : 𝕋) : WithTop 𝕋), fun t => ?_⟩
      rw [WithTop.coe_lt_coe]
      change sInf {t | R s t} < (t : ℝ) ↔ _
      rw [csInf_lt_iff hb hs]
      constructor
      · rintro ⟨t', h, h'⟩; exact hup _ _ _ h h'.le
      · intro h; obtain ⟨t', h1, h2⟩ := hopen _ _ h; exact ⟨t', h2, h1⟩
    · exact ⟨⊤, fun t => iff_of_false not_top_lt fun h => hs ⟨t, h⟩⟩
  choose α hα using h
  exact ⟨α, hα⟩

/-- Distinct elements of infinite sets. -/
theorem exists_injective_mem {ι α : Type*} [Finite ι] {A : ι → Set α} (hA : ∀ i, (A i).Infinite) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  have := Fintype.ofFinite ι
  choose t ht1 ht2 using fun i => (hA i).exists_subset_card_eq (Fintype.card ι)
  obtain ⟨f, hf, h⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc s.card ≤ Fintype.card ι := Finset.card_le_univ s
        _ = (t i).card := (ht2 i).symm
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem t hi))
  exact ⟨f, hf, fun i => ht1 i (h i)⟩

/-! ### Splitting chains -/

/-- The same events and the same order, divided into other chains. -/
def History.withChain {C : Type} (K : History) (c : K.Event → C)
    (htrans : ∀ e f g, K.lt e f → K.lt f g → K.lt e g)
    (htotal : ∀ e f, c e = c f → e ≠ f → K.lt e f ∨ K.lt f e) : History where
  Chain := C
  Event := K.Event
  finite := K.finite
  nonempty := K.nonempty
  chain := c
  lt := K.lt
  irrefl := K.irrefl
  trans_chain e f g _ _ := htrans e f g
  total_chain := htotal

/-- By the second part of law IV, a chain can be split into several chains. -/
theorem LawDuplication.mem_of_withChain {𝓗 : Set History} (h2 : LawRestriction 𝓗) (h4 : LawDuplication 𝓗)
    {C : Type} {K : History} {c : K.Event → C} {htrans htotal} (h : K.withChain c htrans htotal ∈ 𝓗)
    (hc : ∀ e f, K.chain e = K.chain f → c e = c f) : K ∈ 𝓗 := by
  classical
  have := Fintype.ofFinite K.Event
  -- the chains in `T` are split off
  let cT (T : Finset K.Chain) (e : K.Event) : C ⊕ K.Chain :=
    if K.chain e ∈ T then .inr (K.chain e) else .inl (c e)
  have h1 : ∀ T e, K.chain e ∈ T → cT T e = .inr (K.chain e) := fun T e h => ite_eq_left h
  have h1' : ∀ T e, K.chain e ∉ T → cT T e = .inl (c e) := fun T e h => ite_eq_right h
  have hcoarse : ∀ T e f, cT T e = cT T f → c e = c f := by
    intro T e f h
    by_cases he : K.chain e ∈ T <;> by_cases hf : K.chain f ∈ T
    · rw [h1 T e he, h1 T f hf] at h; exact hc _ _ (Sum.inr_injective h)
    · rw [h1 T e he, h1' T f hf] at h; cases h
    · rw [h1' T e he, h1 T f hf] at h; cases h
    · rw [h1' T e he, h1' T f hf] at h; exact Sum.inl_injective h
  have key : ∀ T, K.withChain (cT T) htrans (fun e f h => htotal e f (hcoarse T e f h)) ∈ 𝓗 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine h2 _ h _ ⟨⟨id, fun e f => ?_, fun _ _ => Iff.rfl⟩⟩
      change c e = c f ↔ cT ∅ e = cT ∅ f
      rw [h1' ∅ e (by simp), h1' ∅ f (by simp), Sum.inl_injective.eq_iff]
    | insert k T hk ih =>
      by_cases hx : ∃ x, K.chain x = k
      · obtain ⟨x₀, rfl⟩ := hx
        obtain ⟨L, hL, g, g', -, hc1, hc2, hl1, hl2⟩ := h4.2 _ ih x₀
        have hmem : ∀ e : K.Event, K.chain e = K.chain x₀ → cT T e = cT T x₀ := fun e h => by
          rw [h1' T e (h ▸ hk), h1' T x₀ hk, hc _ _ h]
        let y : K.Event → L.Event := fun e =>
          if h : K.chain e = K.chain x₀ then g' ⟨e, hmem e h⟩ else g e
        have hy : ∀ e (h : K.chain e = K.chain x₀), y e = g' ⟨e, hmem e h⟩ := fun e h => dite_eq_left h
        have hy' : ∀ e, K.chain e ≠ K.chain x₀ → y e = g e := fun e h => dite_eq_right h
        have hin : ∀ e, K.chain e = K.chain x₀ → cT (insert (K.chain x₀) T) e = .inr (K.chain e) :=
          fun e h => h1 _ e (by rw [h]; exact Finset.mem_insert_self _ _)
        have hout : ∀ e, K.chain e ≠ K.chain x₀ → cT (insert (K.chain x₀) T) e = cT T e := fun e h => by
          by_cases he : K.chain e ∈ T
          · rw [h1 _ e (Finset.mem_insert_of_mem he), h1 T e he]
          · rw [h1' _ e (by simp [h, he]), h1' T e he]
        have hne : ∀ e, K.chain e ≠ K.chain x₀ → cT T e ≠ .inr (K.chain x₀) := fun e h h' => by
          by_cases he : K.chain e ∈ T
          · rw [h1 T e he] at h'; exact h (Sum.inr_injective h')
          · rw [h1' T e he] at h'; cases h'
        refine h2 _ hL _ ⟨⟨y, fun e f => ?_, fun e f => ?_⟩⟩
        · change _ ↔ cT _ e = cT _ f
          by_cases he : K.chain e = K.chain x₀ <;> by_cases hf : K.chain f = K.chain x₀
          · rw [hy e he, hy f hf, hin e he, hin f hf, he, hf]
            exact iff_of_true (hc1 _ _) rfl
          · rw [hy e he, hy' f hf, hin e he, hout f hf, he]
            exact iff_of_false (hc2 _ _) (hne f hf).symm
          · rw [hy' e he, hy f hf, hout e he, hin f hf, hf]
            exact iff_of_false (hc2 _ _).symm (hne e he)
          · rw [hy' e he, hy' f hf, hout e he, hout f hf]
            exact g.chain_iff e f
        · change _ ↔ K.lt e f
          by_cases he : K.chain e = K.chain x₀ <;> by_cases hf : K.chain f = K.chain x₀
          · rw [hy e he, hy f hf]; exact hl1 _ _
          · rw [hy e he, hy' f hf]; exact (hl2 _ _).1
          · rw [hy' e he, hy f hf]
            exact (hl2 _ _).2.trans (or_iff_left fun h => he (h ▸ hf))
          · rw [hy' e he, hy' f hf]; exact g.lt_iff e f
      · refine h2 _ ih _ ⟨⟨id, fun e f => ?_, fun _ _ => Iff.rfl⟩⟩
        have : ∀ e, cT (insert k T) e = cT T e := fun e => by
          have he : K.chain e ≠ k := fun h => hx ⟨e, h⟩
          simp only [cT, Finset.mem_insert, he, false_or]
        change cT T e = cT T f ↔ cT _ e = cT _ f
        exact iff_of_eq (congrArg₂ (· = ·) (this e).symm (this f).symm)
  refine h2 _ (key (Finset.univ.image K.chain)) _ ⟨⟨id, fun e f => ?_, fun _ _ => Iff.rfl⟩⟩
  change cT _ e = cT _ f ↔ _
  rw [h1 _ e (by simp), h1 _ f (by simp), Sum.inr_injective.eq_iff]

/-! ### The world of a frame -/

namespace Frame

variable {𝓗 : Set History} (F : Frame 𝓗)

/-- The chains of the frame. -/
abbrev Line : Type := {c : ℕ // ∃ e, F.chain e = c}

/-- By Cantor's theorem, the events of a chain are ordered like the rational numbers. -/
theorem exists_rat (p : F.Line) : ∃ ev : ℚ → F.Event, (∀ a, F.chain (ev a) = p) ∧
    (∀ a b, F.lt (ev a) (ev b) ↔ a < b) ∧ ∀ e, F.chain e = p → ∃ a, ev a = e := by
  classical
  have := F.countable
  let A : Type := {e // F.chain e = p}
  let r : A → A → Prop := fun a b => F.lt a b
  let o : LinearOrder A :=
    { le := fun a b => a = b ∨ F.lt a b
      lt := r
      le_refl := fun a => .inl rfl
      le_trans := by
        rintro a b c (rfl | h) (rfl | h')
        exacts [.inl rfl, .inr h', .inr h, .inr (F.trans _ _ _ h h')]
      le_antisymm := by
        rintro a b (rfl | h) (h' | h')
        exacts [rfl, rfl, h'.symm, absurd (F.trans _ _ _ h h') (F.irrefl _)]
      lt_iff_le_not_ge := fun a b => by
        refine ⟨fun h => ⟨.inr h, ?_⟩, fun ⟨h, h'⟩ => h.resolve_left fun h => h' (.inl h.symm)⟩
        rintro (rfl | h')
        exacts [F.irrefl _ h, F.irrefl _ (F.trans _ _ _ h h')]
      le_total := fun a b => by
        by_cases h : a = b
        · exact .inl (.inl h)
        · exact (F.total a b (a.2.trans b.2.symm) fun h' => h (Subtype.ext h')).imp .inr .inr
      toDecidableLE := Classical.decRel _ }
  have : Countable A := inferInstanceAs (Countable {e // F.chain e = p})
  have : Nonempty A := let ⟨e, h⟩ := p.2; ⟨⟨e, h⟩⟩
  have : NoMaxOrder A := ⟨fun a => let ⟨x, hx, h, _⟩ := F.after a a; ⟨⟨x, hx.trans a.2⟩, h⟩⟩
  have : NoMinOrder A := ⟨fun a => let ⟨x, hx, h, _⟩ := F.before a a; ⟨⟨x, hx.trans a.2⟩, h⟩⟩
  have : DenselyOrdered A := ⟨fun a b hab => by
    obtain ⟨x, hx, h, h'⟩ := F.after a b
    have hne : (b : F.Event) ≠ a := fun h'' => F.irrefl (a : F.Event) (by
      have h3 : F.lt a b := hab
      rwa [h''] at h3)
    exact ⟨⟨x, hx.trans a.2⟩, h, (h' hne).1.2 hab⟩⟩
  obtain ⟨i⟩ : Nonempty (ℚ ≃o A) := Order.iso_of_countable_dense ℚ A
  exact ⟨fun a => i a, fun a => (i a).2, fun a b => i.lt_iff_lt, fun e he =>
    ⟨i.symm ⟨e, he⟩, congrArg Subtype.val (i.apply_symm_apply _)⟩⟩

theorem exists_world (h2 : LawRestriction 𝓗) (h4 : LawDuplication 𝓗) :
    ∃ M : World, M.Hist ⊆ 𝓗 ∧ ∀ H, F.Contains H → H ∈ M.Hist := by
  classical
  choose ev hev hlt hsurj using F.exists_rat
  have hle : ∀ p a b e, a ≤ b → F.lt (ev p b) e → F.lt (ev p a) e := by
    intro p a b e h h'
    rcases h.eq_or_lt with rfl | h
    exacts [h', F.trans _ _ _ ((hlt p a b).2 h) h']
  have hle' : ∀ p a b e, a ≤ b → F.lt e (ev p a) → F.lt e (ev p b) := by
    intro p a b e h h'
    rcases h.eq_or_lt with rfl | h
    exacts [h', F.trans _ _ _ h' ((hlt p a b).2 h)]
  have hchain : ∀ {p q : F.Line} {a b}, p ≠ q → F.chain (ev p a) ≠ F.chain (ev q b) := fun h h' =>
    h (Subtype.ext ((hev _ _).symm.trans (h'.trans (hev _ _))))
  have hat : ∀ (p : F.Line) e, (∃ a, F.chain e = F.chain (ev p a)) → ∃ a, ev p a = e := fun p e ⟨a, h⟩ =>
    hsurj p e (h.trans (hev p a))
  -- a signal sent at `s` arrives before `t`
  let R (p q : F.Line) (s t : ℝ) : Prop := ∃ a b : ℚ, s < a ∧ (b : ℝ) < t ∧ F.lt (ev p a) (ev q b)
  have hRself : ∀ p s t, R p p s t ↔ s < t := by
    intro p s t
    constructor
    · rintro ⟨a, b, h1, h2, h⟩
      exact h1.trans ((Rat.cast_lt.2 ((hlt p a b).1 h)).trans h2)
    · intro h
      obtain ⟨a, h1, h2⟩ := exists_rat_btwn h
      obtain ⟨b, h3, h4⟩ := exists_rat_btwn h2
      exact ⟨a, b, h1, h4, (hlt p a b).2 (Rat.cast_lt.1 h3)⟩
  have hbdd : ∀ p q s, ∃ b, ∀ t, R p q s t → b ≤ t := by
    intro p q s
    by_cases hpq : p = q
    · subst hpq; exact ⟨s, fun t h => ((hRself p s t).1 h).le⟩
    obtain ⟨a₀, ha₀⟩ := exists_rat_lt s
    -- an event that `ev p a₀` does not reach
    obtain ⟨b, hb⟩ : ∃ b, ¬ F.lt (ev p a₀) (ev q b) := by
      by_cases h : F.lt (ev p a₀) (ev q 0)
      · obtain ⟨x, hx1, hx2, hx3⟩ := F.before (ev p a₀) (ev q 0)
        have hx := ((hx3 fun h' => hchain hpq (congrArg F.chain h'.symm)).1).2 h
        obtain ⟨y, hy1, -, hy2⟩ := F.between x (ev p a₀) (ev q 0) hx1 hx2
          (fun h' => hchain hpq (hx1.symm.trans h'.symm)) hx
        obtain ⟨b, rfl⟩ := hat q y ⟨0, hy1⟩
        exact ⟨b, hy2⟩
      · exact ⟨0, h⟩
    refine ⟨b, ?_⟩
    rintro t ⟨a, b', h1, h2, h⟩
    have h3 : b < b' := lt_of_not_ge fun h' =>
      hb (hle' q b' b _ h' (hle p a₀ a _ (Rat.cast_le.1 (ha₀.trans h1).le) h))
    exact ((Rat.cast_lt.2 h3).trans h2).le
  choose α hα using fun p q => exists_arrival (R p q)
    (fun s t t' ⟨a, b, h1, h2, h⟩ h' => ⟨a, b, h1, h2.trans_le h', h⟩)
    (fun s t ⟨a, b, h1, h2, h⟩ => let ⟨t', h3, h4⟩ := exists_between h2; ⟨t', h4, a, b, h1, h3, h⟩)
    (hbdd p q)
  have hdom : ∀ p q s, α p q s ≠ ⊤ ↔ ∃ t : 𝕋, R p q s t := by
    intro p q s
    constructor
    · intro h
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.1 h
      refine ⟨⟨(y : ℝ) + 1, trivial⟩, (hα p q s _).1 (hy ▸ WithTop.coe_lt_coe.2 ?_)⟩
      exact show (y : ℝ) < y + 1 by linarith
    · rintro ⟨t, h⟩
      exact ((hα p q s t).2 h).ne_top
  have hself : ∀ p s, α p p s = s := by
    intro p s
    have h : ∀ t : 𝕋, α p p s < t ↔ (s : WithTop 𝕋) < t := fun t => by
      rw [hα, hRself, WithTop.coe_lt_coe]; exact Iff.rfl
    exact le_antisymm (le_of_forall_coe_lt fun u => (h u).2) (le_of_forall_coe_lt fun u => (h u).1)
  have hmono : ∀ p q, Monotone (α p q) := by
    intro p q s s' h
    refine le_of_forall_coe_lt fun u hu => ?_
    obtain ⟨a, b, h1, h2, h3⟩ := (hα p q s' u).1 hu
    exact (hα p q s u).2 ⟨a, b, lt_of_le_of_lt h h1, h2, h3⟩
  -- relations between events are relations between their times
  have hrel : ∀ p q (a b : ℚ), F.lt (ev p a) (ev q b) →
      α p q ⟨a, trivial⟩ < ((⟨b, trivial⟩ : 𝕋) : WithTop 𝕋) := by
    intro p q a b h
    have hne : ev q b ≠ ev p a := fun h' => F.irrefl _ (h' ▸ h)
    obtain ⟨x, hx1, hx2, hx3⟩ := F.after (ev p a) (ev q b)
    have hx := (hx3 hne).1.2 h
    obtain ⟨a', rfl⟩ := hat p x ⟨a, hx1⟩
    obtain ⟨y, hy1, hy2, hy3⟩ := F.before (ev q b) (ev p a')
    have hy := (hy3 fun h' => F.irrefl _ (h' ▸ hx)).2.2 hx
    obtain ⟨b', rfl⟩ := hat q y ⟨b, hy1⟩
    exact (hα p q _ _).2 ⟨a', b', Rat.cast_lt.2 ((hlt p a a').1 hx2), Rat.cast_lt.2 ((hlt q b' b).1 hy2), hy⟩
  have hrel' : ∀ p q (a b : ℚ), ev p a ≠ ev q b → ¬ F.lt (ev p a) (ev q b) →
      ((⟨b, trivial⟩ : 𝕋) : WithTop 𝕋) < α p q ⟨a, trivial⟩ := by
    intro p q a b hne h
    obtain ⟨x, hx1, hx2, hx3⟩ := F.after (ev q b) (ev p a)
    have hx := (hx3 hne).2.not.2 h
    obtain ⟨b', rfl⟩ := hat q x ⟨b, hx1⟩
    have h1 : ¬ α p q ⟨a, trivial⟩ < ((⟨b', trivial⟩ : 𝕋) : WithTop 𝕋) := by
      rw [hα]
      rintro ⟨a₁, b₁, h1, h2, h3⟩
      exact hx (hle p a a₁ _ (Rat.cast_le.1 h1.le) (hle' q b₁ b' _ (Rat.cast_le.1 h2.le) h3))
    have h2 : (⟨(b : ℝ), trivial⟩ : 𝕋) < ⟨(b' : ℝ), trivial⟩ :=
      show (b : ℝ) < b' from Rat.cast_lt.2 ((hlt q b b').1 hx2)
    exact (WithTop.coe_lt_coe.2 h2).trans_le (not_lt.1 h1)
  have hstrict : ∀ p q, p ≠ q → ∀ s s' : 𝕋, s < s' → α p q s' ≠ ⊤ → α p q s < α p q s' := by
    intro p q hpq s s' hss h
    obtain ⟨t, a, b, h1, h2, h3⟩ := (hdom p q s').1 h
    obtain ⟨a₁, h4, h5⟩ := exists_rat_btwn (show (s : ℝ) < s' from hss)
    obtain ⟨a₂, h6, h7⟩ := exists_rat_btwn h5
    have h8 : a₁ < a₂ := Rat.cast_lt.1 h6
    have h9 : a₂ < a := Rat.cast_lt.1 (h7.trans h1)
    obtain ⟨x, hx1, hx2, hx3⟩ := F.between (ev p a₁) (ev p a₂) (ev q b) (by rw [hev, hev])
      ((hlt p _ _).2 h8) (hchain hpq).symm (hle p _ _ _ (h8.trans h9).le h3)
    obtain ⟨g, rfl⟩ := hat q x ⟨b, hx1⟩
    have h10 := (hmono p q (show s ≤ ⟨(a₁ : ℝ), trivial⟩ from h4.le)).trans_lt (hrel p q a₁ g hx2)
    refine h10.trans_le (not_lt.1 fun h' => ?_)
    obtain ⟨a', b', h11, h12, h13⟩ := (hα p q s' _).1 h'
    exact hx3 (hle p a₂ a' _ (Rat.cast_le.1 (h7.trans h11).le) (hle' q b' g _ (Rat.cast_le.1 h12.le) h13))
  have hran : ∀ p q, p ≠ q → {t : 𝕋 | ∃ s, α p q s = t} = {t : 𝕋 | ∃ s : 𝕋, R p q s t} := by
    intro p q hpq
    ext t
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨⟨(s : ℝ) - 1, trivial⟩, (hα p q _ t).1 (hs ▸ hstrict p q hpq _ s ?_ (hs ▸ WithTop.coe_ne_top))⟩
      exact show (s : ℝ) - 1 < s by linarith
    · rintro ⟨s₀, a₀, b₀, h1, h2, h3⟩
      -- the last moment whose signal arrives before `t`
      have hub : ∀ b : ℚ, (t : ℝ) < b → ∃ a', ¬ F.lt (ev p a') (ev q b) := fun b _ => by
        obtain ⟨x, hx1, hx2⟩ := F.unbounded (ev q b) (ev p 0) (hchain hpq)
        obtain ⟨a', rfl⟩ := hat p x ⟨0, hx1⟩
        exact ⟨a', hx2⟩
      have hbd : BddAbove {s | R p q s t} := by
        obtain ⟨b, hb⟩ := exists_rat_gt (t : ℝ)
        obtain ⟨a', ha'⟩ := hub b hb
        refine ⟨a', ?_⟩
        rintro s ⟨a, b', h4, h5, h6⟩
        have : a < a' := lt_of_not_ge fun h =>
          ha' (hle p a' a _ h (hle' q b' b _ (Rat.cast_le.1 (h5.trans hb).le) h6))
        exact (h4.trans (Rat.cast_lt.2 this)).le
      refine ⟨⟨sSup {s | R p q s t}, trivial⟩, le_antisymm (le_of_forall_coe_lt fun u hu => ?_)
        (not_lt.1 fun h => ?_)⟩
      · have hu : (t : ℝ) < u := show t < u from WithTop.coe_lt_coe.1 hu
        obtain ⟨b₁, h4, h5⟩ := exists_rat_btwn hu
        obtain ⟨b₂, h6, h7⟩ := exists_rat_btwn h5
        obtain ⟨a', ha'⟩ := hub b₂ (h4.trans h6)
        have h8 : F.lt (ev p a₀) (ev q b₁) := hle' q b₀ b₁ _ (Rat.cast_le.1 (h2.trans h4).le) h3
        have h9 : F.lt (ev q b₁) (ev q b₂) := (hlt q _ _).2 (Rat.cast_lt.1 h6)
        have h10 : a₀ < a' := lt_of_not_ge fun h => ha' (hle p a' a₀ _ h (F.trans _ _ _ h8 h9))
        obtain ⟨x, hx1, hx2, hx3⟩ := F.between' (ev p a₀) (ev p a') (ev q b₁) (ev q b₂) (by rw [hev, hev])
          ((hlt p _ _).2 h10) (hchain hpq).symm h8 (by rw [hev, hev]) h9 ha'
        obtain ⟨g, rfl⟩ := hat p x ⟨a₀, hx1⟩
        have h14 : (⟨(b₂ : ℝ), trivial⟩ : 𝕋) < u := h7
        have hne : {s | R p q s t}.Nonempty := ⟨s₀, a₀, b₀, h1, h2, h3⟩
        suffices h15 : sSup {s | R p q s t} ≤ g from
          lt_of_le_of_lt (hmono p q (show _ ≤ (⟨(g : ℝ), trivial⟩ : 𝕋) from h15))
            ((hrel p q g b₂ hx3).trans (WithTop.coe_lt_coe.2 h14))
        refine csSup_le hne ?_
        rintro s ⟨a, b, h11, h12, h13⟩
        refine (h11.trans_le (Rat.cast_le.2 (not_lt.1 fun h => hx2 ?_))).le
        exact hle p g a _ h.le (hle' q b b₁ _ (Rat.cast_le.1 (h12.trans h4).le) h13)
      · obtain ⟨a, b, h4, h5, h6⟩ := (hα p q _ t).1 h
        obtain ⟨s, h7, h8⟩ := exists_between h4
        exact absurd (le_csSup hbd ⟨a, b, h8, h5, h6⟩) h7.not_ge
  let M : World :=
    { Line := F.Line
      nonempty := let ⟨e⟩ := F.nonempty; ⟨⟨F.chain e, e, rfl⟩⟩
      clock := fun _ => univ
      clock_isOpen := fun _ => isOpen_univ
      clock_ordConnected := fun _ => ordConnected_univ
      clock_nonempty := fun _ => univ_nonempty
      arr := α
      arr_self := hself
      arr_isArrival := fun p q => by
        by_cases hpq : p = q
        · subst hpq
          rw [show α p p = fun s : 𝕋 => (s : WithTop 𝕋) from funext (hself p)]
          exact ⟨by simp [IsLowerSet], by simp, fun _ _ _ _ h => WithTop.coe_lt_coe.2 h,
            fun _ t _ _ => ⟨t, rfl⟩, by simp⟩
        refine ⟨fun s s' h hs => ?_, ?_, fun s hs s' hs' h => hstrict p q hpq s s' h hs', ?_, ?_⟩
        · exact ne_top_of_le_ne_top hs (hmono p q h)
        · rw [isOpen_iff_mem_nhds]
          intro s hs
          obtain ⟨t, a, b, h1, h2, h3⟩ := (hdom p q s).1 hs
          filter_upwards [Iio_mem_nhds (show s < (⟨(a : ℝ), trivial⟩ : 𝕋) from h1)] with s' hs'
          exact (hdom p q s').2 ⟨t, a, b, hs', h2, h3⟩
        · rw [hran p q hpq]
          rintro t t' h ⟨s, a, b, h1, h2, h3⟩
          exact ⟨s, a, b, h1, lt_of_lt_of_le h2 h, h3⟩
        · rw [hran p q hpq, isOpen_iff_mem_nhds]
          rintro t ⟨s, a, b, h1, h2, h3⟩
          filter_upwards [Ioi_mem_nhds (show (⟨(b : ℝ), trivial⟩ : 𝕋) < t from h2)] with t' ht'
          exact ⟨s, a, b, h1, ht', h3⟩
      relay := fun p q r s t hst => by
        refine le_of_forall_coe_lt fun u hu => ?_
        obtain ⟨a, b, h1, h2, h3⟩ := (hα q r t u).1 hu
        obtain ⟨c, d, h4, h5, h6⟩ := (hα p q s ⟨(a : ℝ), trivial⟩).1 (hst ▸ WithTop.coe_lt_coe.2 h1)
        exact (hα p r s u).2 ⟨c, b, h4, h2, F.trans _ _ _ h6 (hle q d a _ (Rat.cast_le.1 h5.le) h3)⟩ }
  refine ⟨M, ?_, ?_⟩
  · rintro K ⟨O⟩
    obtain ⟨l, u, h1, h2', h3⟩ := O.exists_window
    let line : K.Chain → F.Line := O.line
    let l' : K.Event → ℝ := fun e => l e
    let u' : K.Event → ℝ := fun e => u e
    obtain ⟨x, hx, hxA⟩ := exists_injective_mem (A := fun e => {q : ℚ | l' e < q ∧ (q : ℝ) < u' e}) (by
      intro e
      obtain ⟨q₁, h4, h5⟩ := exists_rat_btwn (show l' e < u' e from (h1 e).1.trans (h1 e).2)
      obtain ⟨q₂, h6, h7⟩ := exists_rat_btwn h5
      refine (Ioo_infinite (Rat.cast_lt.1 h6)).mono fun q hq => ⟨?_, ?_⟩
      · exact h4.trans (Rat.cast_lt.2 hq.1)
      · exact (Rat.cast_lt.2 hq.2).trans h7)
    let φ : K.Event → F.Event := fun e => ev (line (K.chain e)) (x e)
    have hφ : ∀ e f, e ≠ f → φ e ≠ φ f := by
      intro e f hef h
      by_cases hl : line (K.chain e) = line (K.chain f)
      · have h' : ev (line (K.chain f)) (x e) = ev (line (K.chain f)) (x f) :=
          (congrArg (ev · (x e)) hl).symm.trans h
        rcases lt_trichotomy (x e) (x f) with h4 | h4 | h4
        · exact F.irrefl _ (h' ▸ (hlt (line (K.chain f)) _ _).2 h4)
        · exact hef (hx h4)
        · exact F.irrefl _ (h' ▸ (hlt (line (K.chain f)) _ _).2 h4)
      · exact hchain hl (congrArg F.chain h)
    have hφlt : ∀ e f, F.lt (φ e) (φ f) ↔ K.lt e f := by
      intro e f
      by_cases hef : e = f
      · subst hef; exact iff_of_false (F.irrefl _) (K.irrefl _)
      constructor
      · intro h
        by_contra hn
        have h4 := hrel _ _ _ _ h
        have h5 : ((⟨(x f : ℝ), trivial⟩ : 𝕋) : WithTop 𝕋) < u f :=
          WithTop.coe_lt_coe.2 (show ((x f : ℚ) : ℝ) < u' f from (hxA f).2)
        have h6 := hmono (line (K.chain e)) (line (K.chain f))
          (show l e ≤ (⟨(x e : ℝ), trivial⟩ : 𝕋) from (hxA e).1.le)
        exact lt_asymm h4 (h5.trans ((h3 e f hef hn).trans_le h6))
      · intro h
        by_contra hn
        have h4 := hrel' _ _ _ _ (hφ e f hef) hn
        have h5 : ((l f : 𝕋) : WithTop 𝕋) < (⟨(x f : ℝ), trivial⟩ : 𝕋) :=
          WithTop.coe_lt_coe.2 (show l' f < ((x f : ℚ) : ℝ) from (hxA f).1)
        have h6 := hmono (line (K.chain e)) (line (K.chain f))
          (show (⟨(x e : ℝ), trivial⟩ : 𝕋) ≤ u e from (hxA e).2.le)
        exact lt_asymm h4 ((h6.trans_lt (h2' e f h)).trans h5)
    have htrans : ∀ e f g, K.lt e f → K.lt f g → K.lt e g := fun e f g h h' => O.lt_trans h h'
    have htotal : ∀ e f, line (K.chain e) = line (K.chain f) → e ≠ f → K.lt e f ∨ K.lt f e := by
      intro e f h hef
      rw [← hφlt, ← hφlt]
      exact F.total _ _ ((hev _ _).trans ((congrArg _ h).trans (hev _ _).symm)) (hφ e f hef)
    refine LawDuplication.mem_of_withChain h2 h4 (K := K) (c := fun e => line (K.chain e))
      (htrans := htrans) (htotal := htotal) (F.mem _ φ (fun e f => ?_) hφlt) fun e f h => congrArg line h
    change F.chain (ev _ _) = F.chain (ev _ _) ↔ line (K.chain e) = line (K.chain f)
    rw [hev, hev]
    exact Subtype.coe_injective.eq_iff
  · rintro H ⟨φ, hc, hl⟩
    let L : H.Event → F.Line := fun e => ⟨F.chain (φ e), φ e, rfl⟩
    choose x hx using fun e => hsurj (L e) (φ e) rfl
    let line : H.Chain → F.Line := fun c =>
      if h : ∃ e, H.chain e = c then L h.choose else L H.nonempty.some
    have hline : ∀ e, line (H.chain e) = L e := fun e => by
      have h : ∃ e', H.chain e' = H.chain e := ⟨e, rfl⟩
      exact (dite_eq_left h).trans (Subtype.ext ((hc _ _).2 h.choose_spec))
    refine ⟨{ line := line
              time := fun e => ⟨(x e : ℝ), trivial⟩
              time_lt := fun e f hef h => ?_
              reaches := fun e f hef h => ?_
              misses := fun e f hef h => ?_ }⟩
    · have hLL : L f = L e := Subtype.ext ((hc f e).2 hef.symm)
      have h' := (hl e f).2 h
      rw [← hx e, ← hx f, hLL] at h'
      exact Rat.cast_lt.2 ((hlt _ _ _).1 h')
    · change α (line (H.chain e)) (line (H.chain f)) _ < _
      rw [hline, hline]
      exact hrel _ _ _ _ (by rw [hx, hx]; exact (hl e f).2 h)
    · change _ < α (line (H.chain e)) (line (H.chain f)) _
      rw [hline, hline]
      refine hrel' _ _ _ _ (by rw [hx, hx]; exact fun h' => hef ((hc e f).1 (congrArg _ h'))) ?_
      rw [hx, hx]; exact (hl e f).not.2 h

end Frame

/-- The proof of Theorem 5.1 and of Corollary 5.4. -/
theorem exists_world_of_laws {𝓗 : Set History} (h1 : LawOrder 𝓗) (h2 : LawRestriction 𝓗)
    (h4 : LawDuplication 𝓗) (h5 : LawInterpolation 𝓗) (h6 : LawUnboundedness 𝓗) {H : History}
    (hH : H ∈ 𝓗) : ∃ M : World, H ∈ M.Hist ∧ M.Hist ⊆ 𝓗 ∧ (LawJointEmbedding 𝓗 → M.Hist = 𝓗) := by
  obtain ⟨F, hF, hF'⟩ := exists_frame h1 h2 h4 h5 h6 hH
  obtain ⟨M, hM, hM'⟩ := F.exists_world h2 h4
  exact ⟨M, hM' H hF, hM, fun h3 => hM.antisymm fun K hK => hM' K (hF' h3 K hK)⟩

/-- Theorem 5.1. -/
theorem exists_hist_eq_iff {𝓗 : Set History} : (∃ M : World, M.Hist = 𝓗) ↔
    𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧
      LawInterpolation 𝓗 ∧ LawUnboundedness 𝓗 := by
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨M.hist_nonempty, M.lawOrder, M.lawRestriction, M.lawJointEmbedding, M.lawDuplication,
      M.lawInterpolation, M.lawUnboundedness⟩
  · rintro ⟨⟨H, hH⟩, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨M, -, -, h⟩ := exists_world_of_laws h1 h2 h4 h5 h6 hH
    exact ⟨M, h h3⟩

/-- Corollary 5.4. -/
theorem exists_iUnion_hist_iff {𝓗 : Set History} :
    (∃ S : Set World, S.Nonempty ∧ ⋃ M ∈ S, M.Hist = 𝓗) ↔
      𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawDuplication 𝓗 ∧ LawInterpolation 𝓗 ∧
        LawUnboundedness 𝓗 := by
  constructor
  · rintro ⟨S, ⟨M₀, hM₀⟩, rfl⟩
    have hsub : ∀ M ∈ S, M.Hist ⊆ ⋃ M ∈ S, M.Hist := fun M hM => subset_biUnion_of_mem (u := World.Hist) hM
    have hmem : ∀ {H}, H ∈ ⋃ M ∈ S, M.Hist → ∃ M ∈ S, H ∈ M.Hist := fun h => by simpa using h
    refine ⟨M₀.hist_nonempty.mono (hsub M₀ hM₀), fun H hH => ?_, fun H hH K hK => ?_,
      ⟨fun H hH e => ?_, fun H hH c => ?_⟩, ⟨fun H hH e e' f a b c d => ?_,
        fun H hH e e' f f' a b c d a' b' c' => ?_⟩, fun H hH f c a => ?_⟩ <;>
      obtain ⟨M, hM, hH⟩ := hmem hH
    · exact M.lawOrder H hH
    · exact hsub M hM (M.lawRestriction H hH K hK)
    · obtain ⟨L, hL, h⟩ := M.lawDuplication.1 H hH e
      exact ⟨L, hsub M hM hL, h⟩
    · obtain ⟨L, hL, h⟩ := M.lawDuplication.2 H hH c
      exact ⟨L, hsub M hM hL, h⟩
    · obtain ⟨L, hL, h⟩ := M.lawInterpolation.1 H hH e e' f a b c d
      exact ⟨L, hsub M hM hL, h⟩
    · obtain ⟨L, hL, h⟩ := M.lawInterpolation.2 H hH e e' f f' a b c d a' b' c'
      exact ⟨L, hsub M hM hL, h⟩
    · obtain ⟨L, hL, h⟩ := M.lawUnboundedness H hH f c a
      exact ⟨L, hsub M hM hL, h⟩
  · rintro ⟨⟨H₀, hH₀⟩, h1, h2, h4, h5, h6⟩
    have key := fun H (hH : H ∈ 𝓗) => exists_world_of_laws h1 h2 h4 h5 h6 hH
    refine ⟨{M | M.Hist ⊆ 𝓗}, let ⟨M, _, h, _⟩ := key H₀ hH₀; ⟨M, h⟩, subset_antisymm ?_ fun H hH => ?_⟩
    · exact iUnion₂_subset fun M hM => hM
    · obtain ⟨M, h, h', -⟩ := key H hH
      exact mem_biUnion (show M ∈ {M | M.Hist ⊆ 𝓗} from h') h

end PhysicalMemory
