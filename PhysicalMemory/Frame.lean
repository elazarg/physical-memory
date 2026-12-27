module

public import PhysicalMemory.History
public import Mathlib.Order.Ideal
public import Mathlib.Tactic.DeriveCountable

/-!
# One countable history that contains all others

The first half of the proof of Theorem 5.1 of the memory paper. From a set of histories that obeys the laws we
construct a countable set of events with chains and an order, a `Frame`, in which all extensions that the
laws promise are present. The finite histories, with numbers as names of events and chains, are ordered by
extension, and a frame is the union of an ideal that meets countably many cofinal sets.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- A countable history in which all extensions are present, and whose finite parts belong to `𝓗`. In `after`
and `before`, the event `x` relates to one given event `f` as `e` does. -/
structure Frame (𝓗 : Set History) where
  Event : Type
  countable : Countable Event
  nonempty : Nonempty Event
  chain : Event → ℕ
  lt : Event → Event → Prop
  irrefl : ∀ e, ¬ lt e e
  trans : ∀ e f g, lt e f → lt f g → lt e g
  total : ∀ e f, chain e = chain f → e ≠ f → lt e f ∨ lt f e
  after : ∀ e f, ∃ x, chain x = chain e ∧ lt e x ∧ (f ≠ e → (lt x f ↔ lt e f) ∧ (lt f x ↔ lt f e))
  before : ∀ e f, ∃ x, chain x = chain e ∧ lt x e ∧ (f ≠ e → (lt x f ↔ lt e f) ∧ (lt f x ↔ lt f e))
  between : ∀ e e' f, chain e = chain e' → lt e e' → chain f ≠ chain e → lt e f →
    ∃ x, chain x = chain f ∧ lt e x ∧ ¬ lt e' x
  between' : ∀ e e' f f', chain e = chain e' → lt e e' → chain f ≠ chain e → lt e f →
    chain f = chain f' → lt f f' → ¬ lt e' f' → ∃ x, chain x = chain e ∧ ¬ lt x f ∧ lt x f'
  unbounded : ∀ f c, chain c ≠ chain f → ∃ x, chain x = chain c ∧ ¬ lt x f
  mem : ∀ (K : History) (φ : K.Event → Event), (∀ e f, chain (φ e) = chain (φ f) ↔ K.chain e = K.chain f) →
    (∀ e f, lt (φ e) (φ f) ↔ K.lt e f) → K ∈ 𝓗

/-- The history `H` is a part of the frame. -/
def Frame.Contains {𝓗 : Set History} (F : Frame 𝓗) (H : History) : Prop :=
  ∃ φ : H.Event → F.Event, (∀ e f, F.chain (φ e) = F.chain (φ f) ↔ H.chain e = H.chain f) ∧
    ∀ e f, F.lt (φ e) (φ f) ↔ H.lt e f

/-- By law IV there is also a duplicate right before a given event. -/
theorem LawDuplication.before {𝓗 : Set History} (h : LawDuplication 𝓗) {H : History} (hH : H ∈ 𝓗)
    (e : H.Event) : ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), L.chain x = L.chain (g e) ∧ L.lt x (g e) ∧
      ∀ f, f ≠ e → (L.lt x (g f) ↔ H.lt e f) ∧ (L.lt (g f) x ↔ H.lt f e) := by
  classical
  obtain ⟨L, hL, g, x, -, hc, hx⟩ := h.1 H hH e
  -- exchange the names of `e` and its duplicate
  let g' : H.Event → L.Event := Function.update g e x
  have he : g' e = x := Function.update_self ..
  have hf : ∀ f, f ≠ e → g' f = g f := fun f h => Function.update_of_ne h ..
  have hch : ∀ f, L.chain (g' f) = L.chain (g f) := fun f => by
    by_cases h : f = e
    · subst h; rw [he, hc]
    · rw [hf f h]
  refine ⟨L, hL, ⟨g', fun a b => by rw [hch, hch, g.chain_iff], fun a b => ?_⟩, g e, ?_, ?_, fun f h => ?_⟩
  · by_cases ha : a = e <;> by_cases hb : b = e
    · subst ha; subst hb
      exact iff_of_false (L.irrefl _) (H.irrefl _)
    · subst ha; rw [he, hf b hb]; exact (hx b).1
    · subst hb; rw [he, hf a ha, (hx a).2]; exact or_iff_left ha
    · rw [hf a ha, hf b hb, g.lt_iff]
  · exact (hch e).symm
  · change L.lt (g e) (g' e)
    rw [he]; exact (hx e).2.2 (.inr rfl)
  · change (L.lt (g e) (g' f) ↔ _) ∧ (L.lt (g' f) (g e) ↔ _)
    rw [hf f h]; exact ⟨g.lt_iff _ _, g.lt_iff _ _⟩

/-- Lemma 5.3. The other chain is the chain of `c`. -/
theorem exists_not_reached {𝓗 : Set History} (h2 : LawRestriction 𝓗) (h4 : LawDuplication 𝓗)
    (h5 : LawInterpolation 𝓗) {H : History} (hH : H ∈ 𝓗) (e c : H.Event) (hec : H.chain c ≠ H.chain e) :
    ∃ L ∈ 𝓗, ∃ (g : H.Emb L) (x : L.Event), g.Extends x ∧ L.chain x = L.chain (g c) ∧ ¬ L.lt (g e) x := by
  have hne : c ≠ e := fun h => hec (congrArg _ h)
  by_cases hlt : H.lt e c
  · -- a duplicate `y` of `e` right before `e`, and `x` after the arrival of `y` and before that of `e`
    obtain ⟨K, hK, k, y, hyc, hye, hy⟩ := h4.before hH e
    obtain ⟨L, hL, g, x, hx, hxc, -, hxe⟩ := h5.1 K hK y (k e) (k c) hyc hye
      (fun h => hec ((k.chain_iff _ _).1 (h.trans hyc))) ((hy c hne).1.2 hlt)
    -- drop `y`
    let N : History :=
      { Chain := L.Chain
        Event := {z // z ∈ range (g ∘ k) ∨ z = x}
        finite := inferInstance
        nonempty := ⟨x, .inr rfl⟩
        chain := fun z => L.chain z
        lt := fun a b => L.lt a b
        irrefl := fun a => L.irrefl a
        trans_chain := fun a b d => L.trans_chain a b d
        total_chain := fun a b h h' => L.total_chain a b h fun h'' => h' (Subtype.ext h'') }
    refine ⟨N, h2 L hL N ⟨⟨Subtype.val, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩,
      ⟨fun a => ⟨g (k a), .inl ⟨a, rfl⟩⟩, fun a b => (g.chain_iff _ _).trans (k.chain_iff _ _),
        fun a b => (g.lt_iff _ _).trans (k.lt_iff _ _)⟩, ⟨x, .inr rfl⟩, ⟨?_, ?_, c, hxc⟩, hxc, hxe⟩
    · rintro ⟨a, ha⟩
      exact hx.1 ⟨k a, congrArg Subtype.val ha⟩
    · rintro ⟨z, ⟨a, rfl⟩ | rfl⟩ hz
      exacts [⟨a, rfl⟩, absurd rfl hz]
  · -- a duplicate of `c`
    obtain ⟨L, hL, g, x, hx, hc, h⟩ := h4.1 H hH c
    exact ⟨L, hL, g, x, hx, hc, fun h' => ((h e).2.1 h').elim hlt hne.symm⟩

/-- An injective map to the numbers extends along an injective map between finite types. -/
theorem exists_injective_extend {A B : Type*} [Finite B] {g : A → B} (hg : Function.Injective g)
    {k : A → ℕ} (hk : Function.Injective k) :
    ∃ k' : B → ℕ, Function.Injective k' ∧ ∀ x, k' (g x) = k x := by
  classical
  have := Finite.of_injective g hg
  obtain ⟨n, ⟨ι⟩⟩ := Finite.exists_equiv_fin B
  obtain ⟨N, hN⟩ := (finite_range k).bddAbove
  have hN' : ∀ x, k x ≤ N := fun x => hN ⟨x, rfl⟩
  let k' : B → ℕ := fun y => if h : ∃ x, g x = y then k h.choose else N + 1 + ι y
  have h1 : ∀ x, k' (g x) = k x := fun x => by
    have h : ∃ x', g x' = g x := ⟨x, rfl⟩
    exact (dite_eq_left h).trans (congrArg k (hg h.choose_spec))
  have h2 : ∀ y, (¬ ∃ x, g x = y) → k' y = N + 1 + ι y := fun y h => dite_eq_right h
  refine ⟨k', fun y y' h => ?_, h1⟩
  by_cases hy : ∃ x, g x = y <;> by_cases hy' : ∃ x, g x = y'
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    rw [h1, h1] at h
    rw [hk h]
  · obtain ⟨x, rfl⟩ := hy
    rw [h1, h2 _ hy'] at h
    have := hN' x
    omega
  · obtain ⟨x, rfl⟩ := hy'
    rw [h1, h2 _ hy] at h
    have := hN' x
    omega
  · rw [h2 _ hy, h2 _ hy'] at h
    exact ι.injective (Fin.ext (by omega))

/-- An ideal that contains `p₀` and answers countably many requests: if `A i` holds somewhere in the ideal,
then so does `W i`. -/
theorem exists_ideal {P ι : Type*} [Preorder P] [Countable ι] (p₀ : P) (A W : ι → P → Prop)
    (hA : ∀ i p q, p ≤ q → A i p → A i q) (hW : ∀ i p, A i p → ∃ q ≥ p, W i q) :
    ∃ I : Order.Ideal P, p₀ ∈ I ∧ ∀ i, ∀ p ∈ I, A i p → ∃ q ∈ I, W i q := by
  classical
  have := Encodable.ofCountable ι
  let D : ι → Order.Cofinal P := fun i =>
    { carrier := {p | W i p ∨ ∀ q ≥ p, ¬ A i q}
      isCofinal := fun p => by
        by_cases h : ∃ q ≥ p, A i q
        · obtain ⟨q, hq, h⟩ := h
          obtain ⟨r, hr, h⟩ := hW i q h
          exact ⟨r, .inl h, hq.le.trans hr⟩
        · exact ⟨p, .inr fun q hq h' => h ⟨q, hq, h'⟩, le_rfl⟩ }
  refine ⟨Order.idealOfCofinals p₀ D, Order.mem_idealOfCofinals p₀ D, fun i p hp h => ?_⟩
  obtain ⟨q, hq, hqI⟩ := Order.cofinal_meets_idealOfCofinals p₀ D i
  refine ⟨q, hqI, hq.resolve_right fun hn => ?_⟩
  obtain ⟨r, -, h1, h2⟩ := (Order.idealOfCofinals p₀ D).directed p hp q hqI
  exact hn r h2 (hA i p r h1 h)

/-- A history of `𝓗` whose events and chains have numbers as names. Outside `S` the values have no meaning. -/
structure Cond (𝓗 : Set History) where
  S : Finset ℕ
  ch : ℕ → ℕ
  lt : ℕ → ℕ → Prop
  exists_name : ∃ H ∈ 𝓗, ∃ k : H.Event → ℕ, Function.Injective k ∧ (∀ n, n ∈ S ↔ ∃ x, k x = n) ∧
    (∀ x y, ch (k x) = ch (k y) ↔ H.chain x = H.chain y) ∧ ∀ x y, lt (k x) (k y) ↔ H.lt x y

namespace Cond

variable {𝓗 : Set History}

instance : Preorder (Cond 𝓗) where
  le p q := p.S ⊆ q.S ∧ (∀ n ∈ p.S, q.ch n = p.ch n) ∧ ∀ m ∈ p.S, ∀ n ∈ p.S, q.lt m n ↔ p.lt m n
  le_refl p := ⟨subset_rfl, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl⟩
  le_trans p q r h h' := ⟨h.1.trans h'.1, fun n hn => (h'.2.1 n (h.1 hn)).trans (h.2.1 n hn),
    fun m hm n hn => (h'.2.2 m (h.1 hm) n (h.1 hn)).trans (h.2.2 m hm n hn)⟩

/-- The names `k` of the events of `H` give the condition `p`. -/
structure Names (p : Cond 𝓗) (H : History) (k : H.Event → ℕ) : Prop where
  inj : Function.Injective k
  mem_iff : ∀ n, n ∈ p.S ↔ ∃ x, k x = n
  ch_iff : ∀ x y, p.ch (k x) = p.ch (k y) ↔ H.chain x = H.chain y
  lt_iff : ∀ x y, p.lt (k x) (k y) ↔ H.lt x y

theorem names (p : Cond 𝓗) : ∃ H ∈ 𝓗, ∃ k, p.Names H k :=
  let ⟨H, hH, k, h1, h2, h3, h4⟩ := p.exists_name; ⟨H, hH, k, h1, h2, h3, h4⟩

/-- The chains that have events. -/
abbrev _root_.PhysicalMemory.History.Used (H : History) : Type := {c : H.Chain // ∃ e, H.chain e = c}

instance (H : History) : Finite H.Used :=
  Finite.of_surjective (fun e => ⟨H.chain e, e, rfl⟩) fun ⟨_, e, h⟩ => ⟨e, Subtype.ext h⟩

/-- Any choice of names gives a condition. -/
theorem exists_of_names {L : History} (hL : L ∈ 𝓗) {k : L.Event → ℕ} (hk : Function.Injective k)
    {m : L.Used → ℕ} (hm : Function.Injective m) :
    ∃ p : Cond 𝓗, p.Names L k ∧ ∀ y, p.ch (k y) = m ⟨L.chain y, y, rfl⟩ := by
  classical
  have := Fintype.ofFinite L.Event
  let ch : ℕ → ℕ := Function.extend k (fun y => m ⟨L.chain y, y, rfl⟩) 0
  let lt : ℕ → ℕ → Prop := fun n n' => ∃ x y, k x = n ∧ k y = n' ∧ L.lt x y
  have hch : ∀ y, ch (k y) = m ⟨L.chain y, y, rfl⟩ := fun y => hk.extend_apply ..
  have h1 : ∀ x y, ch (k x) = ch (k y) ↔ L.chain x = L.chain y := fun x y => by
    rw [hch, hch, hm.eq_iff, Subtype.mk.injEq]
  have h2 : ∀ x y, lt (k x) (k y) ↔ L.lt x y := fun x y =>
    ⟨fun ⟨x', y', hx, hy, h⟩ => hk hx ▸ hk hy ▸ h, fun h => ⟨x, y, rfl, rfl, h⟩⟩
  have h3 : ∀ n, n ∈ Finset.univ.image k ↔ ∃ x, k x = n := by simp
  exact ⟨⟨_, ch, lt, L, hL, k, hk, h3, h1, h2⟩, ⟨hk, h3, h1, h2⟩, hch⟩

/-- If the history of a condition is a part of `L`, then some larger condition has the history `L`. -/
theorem exists_extend {p : Cond 𝓗} {H L : History} {k : H.Event → ℕ} (hp : p.Names H k) (hL : L ∈ 𝓗)
    (g : H.Emb L) : ∃ q ≥ p, ∃ k' : L.Event → ℕ, q.Names L k' ∧ ∀ x, k' (g x) = k x := by
  obtain ⟨k', hk', hkk⟩ := exists_injective_extend g.injective hp.inj
  let gc : H.Used → L.Used := fun c => ⟨L.chain (g c.2.choose), _, rfl⟩
  have hgc : Function.Injective gc := fun c c' h => by
    have := (g.chain_iff _ _).1 (congrArg Subtype.val h)
    rw [c.2.choose_spec, c'.2.choose_spec] at this
    exact Subtype.ext this
  let kc : H.Used → ℕ := fun c => p.ch (k c.2.choose)
  have hkc : Function.Injective kc := fun c c' h => by
    have := (hp.ch_iff _ _).1 h
    rw [c.2.choose_spec, c'.2.choose_spec] at this
    exact Subtype.ext this
  obtain ⟨m, hm, hmm⟩ := exists_injective_extend hgc hkc
  obtain ⟨q, hq, hqc⟩ := exists_of_names hL hk' hm
  have hchain : ∀ x, q.ch (k x) = p.ch (k x) := fun x => by
    have hx : ∃ e, H.chain e = H.chain x := ⟨x, rfl⟩
    have h1 : (⟨L.chain (g x), g x, rfl⟩ : L.Used) = gc ⟨H.chain x, x, rfl⟩ :=
      Subtype.ext ((g.chain_iff _ _).2 hx.choose_spec.symm)
    rw [show q.ch (k x) = q.ch (k' (g x)) by rw [hkk], hqc, h1, hmm]
    exact (hp.ch_iff _ _).2 hx.choose_spec
  refine ⟨q, ⟨fun n hn => ?_, fun n hn => ?_, fun n hn n' hn' => ?_⟩, k', hq, hkk⟩
  · obtain ⟨x, rfl⟩ := (hp.mem_iff n).1 hn
    exact (hq.mem_iff _).2 ⟨g x, hkk x⟩
  · obtain ⟨x, rfl⟩ := (hp.mem_iff n).1 hn
    exact hchain x
  · obtain ⟨x, rfl⟩ := (hp.mem_iff n).1 hn
    obtain ⟨y, rfl⟩ := (hp.mem_iff n').1 hn'
    rw [← hkk, ← hkk, hq.lt_iff, g.lt_iff, hkk, hkk, hp.lt_iff]

theorem Names.mem {p : Cond 𝓗} {H : History} {k : H.Event → ℕ} (hp : p.Names H k) (x : H.Event) :
    k x ∈ p.S := (hp.mem_iff _).2 ⟨x, rfl⟩

/-! ### Requests -/

/-- The extensions that the laws promise. The arguments are names of events. -/
inductive Request
  | after (e f : ℕ)
  | before (e f : ℕ)
  | between (e e' f : ℕ)
  | between' (e e' f f' : ℕ)
  | unbounded (f c : ℕ)
  deriving Countable

/-- The request applies to `p`. -/
def Asks (p : Cond 𝓗) : Request → Prop
  | .after e f | .before e f => e ∈ p.S ∧ f ∈ p.S
  | .between e e' f => e ∈ p.S ∧ e' ∈ p.S ∧ f ∈ p.S ∧
      p.ch e = p.ch e' ∧ p.lt e e' ∧ p.ch f ≠ p.ch e ∧ p.lt e f
  | .between' e e' f f' => e ∈ p.S ∧ e' ∈ p.S ∧ f ∈ p.S ∧ f' ∈ p.S ∧
      p.ch e = p.ch e' ∧ p.lt e e' ∧ p.ch f ≠ p.ch e ∧ p.lt e f ∧ p.ch f = p.ch f' ∧ p.lt f f' ∧ ¬ p.lt e' f'
  | .unbounded f c => f ∈ p.S ∧ c ∈ p.S ∧ p.ch c ≠ p.ch f

/-- The event `x` answers the request. -/
def Answers (p : Cond 𝓗) (x : ℕ) : Request → Prop
  | .after e f => p.ch x = p.ch e ∧ p.lt e x ∧ (f ≠ e → (p.lt x f ↔ p.lt e f) ∧ (p.lt f x ↔ p.lt f e))
  | .before e f => p.ch x = p.ch e ∧ p.lt x e ∧ (f ≠ e → (p.lt x f ↔ p.lt e f) ∧ (p.lt f x ↔ p.lt f e))
  | .between e e' f => p.ch x = p.ch f ∧ p.lt e x ∧ ¬ p.lt e' x
  | .between' e _ f f' => p.ch x = p.ch e ∧ ¬ p.lt x f ∧ p.lt x f'
  | .unbounded f c => p.ch x = p.ch c ∧ ¬ p.lt x f

theorem Asks.mono {p q : Cond 𝓗} (h : p ≤ q) {r : Request} (hr : p.Asks r) : q.Asks r := by
  obtain ⟨h1, h2, h3⟩ := h
  cases r with
  | after e f | before e f => exact ⟨h1 hr.1, h1 hr.2⟩
  | between e e' f =>
    obtain ⟨a, b, c, h⟩ := hr
    refine ⟨h1 a, h1 b, h1 c, ?_⟩
    rwa [h2 _ a, h2 _ b, h2 _ c, h3 _ a _ b, h3 _ a _ c]
  | between' e e' f f' =>
    obtain ⟨a, b, c, d, h⟩ := hr
    refine ⟨h1 a, h1 b, h1 c, h1 d, ?_⟩
    rwa [h2 _ a, h2 _ b, h2 _ c, h2 _ d, h3 _ a _ b, h3 _ a _ c, h3 _ c _ d, h3 _ b _ d]
  | unbounded f c =>
    obtain ⟨a, b, h⟩ := hr
    refine ⟨h1 a, h1 b, ?_⟩
    rwa [h2 _ a, h2 _ b]

theorem Answers.mono {p q : Cond 𝓗} (h : p ≤ q) {r : Request} (hr : p.Asks r) {x : ℕ} (hx : x ∈ p.S)
    (ha : p.Answers x r) : q.Answers x r := by
  obtain ⟨-, h2, h3⟩ := h
  cases r with
  | after e f | before e f =>
    obtain ⟨he, hf⟩ := hr
    simp only [Answers, h2 _ hx, h2 _ he, h3 _ he _ hx, h3 _ hx _ he, h3 _ hx _ hf, h3 _ he _ hf, h3 _ hf _ hx,
      h3 _ hf _ he]
    exact ha
  | between e e' f =>
    obtain ⟨he, he', hf, -⟩ := hr
    simp only [Answers, h2 _ hx, h2 _ hf, h3 _ he _ hx, h3 _ he' _ hx]
    exact ha
  | between' e e' f f' =>
    obtain ⟨he, he', hf, hf', -⟩ := hr
    simp only [Answers, h2 _ hx, h2 _ he, h3 _ hx _ hf, h3 _ hx _ hf']
    exact ha
  | unbounded f c =>
    obtain ⟨hf, hc, -⟩ := hr
    simp only [Answers, h2 _ hx, h2 _ hc, h3 _ hx _ hf]
    exact ha

theorem Asks.exists_answer (h4 : LawDuplication 𝓗) (h5 : LawInterpolation 𝓗) (h6 : LawUnboundedness 𝓗)
    {p : Cond 𝓗} {r : Request} (hr : p.Asks r) : ∃ q ≥ p, ∃ x ∈ q.S, q.Answers x r := by
  obtain ⟨H, hH, k, hk⟩ := p.names
  -- it is enough to find the event in a larger history
  have key : ∀ L ∈ 𝓗, ∀ (g : H.Emb L) (x : L.Event), (∀ (q : Cond 𝓗) (k' : L.Event → ℕ), q.Names L k' →
      (∀ y, k' (g y) = k y) → q.Answers (k' x) r) → ∃ q ≥ p, ∃ x ∈ q.S, q.Answers x r := by
    intro L hL g x h
    obtain ⟨q, hq, k', hk', hkk⟩ := exists_extend hk hL g
    exact ⟨q, hq, k' x, hk'.mem x, h q k' hk' hkk⟩
  cases r with
  | after e f =>
    obtain ⟨he, hf⟩ := hr
    obtain ⟨e, rfl⟩ := (hk.mem_iff _).1 he
    obtain ⟨f, rfl⟩ := (hk.mem_iff _).1 hf
    obtain ⟨L, hL, g, x, -, hc, hx⟩ := h4.1 H hH e
    refine key L hL g x fun q k' hq hkk => ?_
    simp only [Answers, ← hkk, hq.ch_iff, hq.lt_iff, g.lt_iff, hq.inj.ne_iff, g.injective.ne_iff]
    exact ⟨hc, (hx e).2.2 (.inr rfl), fun h => ⟨(hx f).1, (hx f).2.trans (or_iff_left h)⟩⟩
  | before e f =>
    obtain ⟨he, hf⟩ := hr
    obtain ⟨e, rfl⟩ := (hk.mem_iff _).1 he
    obtain ⟨f, rfl⟩ := (hk.mem_iff _).1 hf
    obtain ⟨L, hL, g, x, hc, hlt, hx⟩ := h4.before hH e
    refine key L hL g x fun q k' hq hkk => ?_
    simp only [Answers, ← hkk, hq.ch_iff, hq.lt_iff, g.lt_iff, hq.inj.ne_iff, g.injective.ne_iff]
    exact ⟨hc, hlt, hx f⟩
  | between e e' f =>
    obtain ⟨he, he', hf, h⟩ := hr
    obtain ⟨e, rfl⟩ := (hk.mem_iff _).1 he
    obtain ⟨e', rfl⟩ := (hk.mem_iff _).1 he'
    obtain ⟨f, rfl⟩ := (hk.mem_iff _).1 hf
    simp only [hk.lt_iff, ne_eq, hk.ch_iff] at h
    obtain ⟨L, hL, g, x, -, hc, hx⟩ := h5.1 H hH e e' f h.1 h.2.1 h.2.2.1 h.2.2.2
    refine key L hL g x fun q k' hq hkk => ?_
    simp only [Answers, ← hkk, hq.ch_iff, hq.lt_iff]
    exact ⟨hc, hx⟩
  | between' e e' f f' =>
    obtain ⟨he, he', hf, hf', h⟩ := hr
    obtain ⟨e, rfl⟩ := (hk.mem_iff _).1 he
    obtain ⟨e', rfl⟩ := (hk.mem_iff _).1 he'
    obtain ⟨f, rfl⟩ := (hk.mem_iff _).1 hf
    obtain ⟨f', rfl⟩ := (hk.mem_iff _).1 hf'
    simp only [hk.lt_iff, ne_eq, hk.ch_iff] at h
    obtain ⟨L, hL, g, x, -, hc, hx⟩ := h5.2 H hH e e' f f' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2
    refine key L hL g x fun q k' hq hkk => ?_
    simp only [Answers, ← hkk, hq.ch_iff, hq.lt_iff]
    exact ⟨hc, hx⟩
  | unbounded f c =>
    obtain ⟨hf, hc, h⟩ := hr
    obtain ⟨f, rfl⟩ := (hk.mem_iff _).1 hf
    obtain ⟨c, rfl⟩ := (hk.mem_iff _).1 hc
    simp only [ne_eq, hk.ch_iff] at h
    obtain ⟨L, hL, g, x, -, hc, hx⟩ := h6 H hH f c h
    refine key L hL g x fun q k' hq hkk => ?_
    simp only [Answers, ← hkk, hq.ch_iff, hq.lt_iff]
    exact ⟨hc, hx⟩

/-! ### Including all histories -/

/-- A finite history written with numbers. There are countably many. -/
abbrev Code : Type := Σ n : ℕ, (Fin n → Fin n) × (Fin n → Fin n → Bool)

/-- The code describes `H`. -/
def Code.Of (c : Code) (H : History) : Prop :=
  ∃ x : Fin c.1 → H.Event, Function.Surjective x ∧ (∀ i j, c.2.1 i = c.2.1 j ↔ H.chain (x i) = H.chain (x j)) ∧
    ∀ i j, c.2.2 i j ↔ H.lt (x i) (x j)

theorem Code.exists_of (H : History) : ∃ c : Code, c.Of H := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin H.Event
  let r : H.Event → H.Event := fun a => (show ∃ b, H.chain b = H.chain a from ⟨a, rfl⟩).choose
  have hr : ∀ a, H.chain (r a) = H.chain a := fun a =>
    (show ∃ b, H.chain b = H.chain a from ⟨a, rfl⟩).choose_spec
  have hr' : ∀ a b, H.chain a = H.chain b → r a = r b := fun a b h => by simp only [r, h]
  refine ⟨⟨n, fun i => e (r (e.symm i)), fun i j => decide (H.lt (e.symm i) (e.symm j))⟩, e.symm,
    e.symm.surjective, fun i j => ?_, fun i j => by simp⟩
  rw [e.injective.eq_iff]
  exact ⟨fun h => by rw [← hr, h, hr], hr' _ _⟩

/-- The condition contains the history of the code. -/
def Includes (p : Cond 𝓗) (c : Code) : Prop :=
  ∃ k : Fin c.1 → ℕ, (∀ i, k i ∈ p.S) ∧ (∀ i j, p.ch (k i) = p.ch (k j) ↔ c.2.1 i = c.2.1 j) ∧
    ∀ i j, p.lt (k i) (k j) ↔ c.2.2 i j

theorem exists_includes (h3 : LawJointEmbedding 𝓗) (p : Cond 𝓗) {c : Code} {K : History} (hK : K ∈ 𝓗)
    (hc : c.Of K) : ∃ q ≥ p, q.Includes c := by
  obtain ⟨H, hH, k, hk⟩ := p.names
  obtain ⟨L, hL, g, h, -⟩ := h3 H hH K hK
  obtain ⟨q, hq, k', hk', -⟩ := exists_extend hk hL g
  obtain ⟨x, -, hx1, hx2⟩ := hc
  exact ⟨q, hq, fun i => k' (h (x i)), fun i => hk'.mem _,
    fun i j => by rw [hk'.ch_iff, h.chain_iff, hx1], fun i j => by rw [hk'.lt_iff, h.lt_iff, hx2]⟩

end Cond

/-! ### The frame -/

theorem exists_frame {𝓗 : Set History} (h1 : LawOrder 𝓗) (h2 : LawRestriction 𝓗) (h4 : LawDuplication 𝓗)
    (h5 : LawInterpolation 𝓗) (h6 : LawUnboundedness 𝓗) {H₀ : History} (hH₀ : H₀ ∈ 𝓗) :
    ∃ F : Frame 𝓗, F.Contains H₀ ∧ (LawJointEmbedding 𝓗 → ∀ H ∈ 𝓗, F.Contains H) := by
  classical
  -- the first condition
  obtain ⟨k₀, hk₀, -⟩ := exists_injective_extend (A := Empty) (B := H₀.Event) (g := Empty.elim)
    (fun x => x.elim) (k := Empty.elim) fun x => x.elim
  obtain ⟨m₀, hm₀, -⟩ := exists_injective_extend (A := Empty) (B := H₀.Used) (g := Empty.elim)
    (fun x => x.elim) (k := Empty.elim) fun x => x.elim
  obtain ⟨p₀, hp₀, -⟩ := Cond.exists_of_names hH₀ hk₀ hm₀
  obtain ⟨I, hI₀, hI⟩ := exists_ideal p₀
    (Sum.elim (fun r p => Cond.Asks p r) fun (c : Cond.Code) _ => LawJointEmbedding 𝓗 ∧ ∃ H ∈ 𝓗, c.Of H)
    (Sum.elim (fun r q => q.Asks r ∧ ∃ x ∈ q.S, q.Answers x r) fun c q => q.Includes c)
    (by
      rintro (r | c) p q hpq h
      · exact Cond.Asks.mono hpq h
      · exact h)
    (by
      rintro (r | c) p h
      · obtain ⟨q, hq, h'⟩ := Cond.Asks.exists_answer h4 h5 h6 h
        exact ⟨q, hq, Cond.Asks.mono hq h, h'⟩
      · obtain ⟨h3, K, hK, hc⟩ := h
        exact Cond.exists_includes h3 p hK hc)
  -- the union of the ideal
  let E : Type := {n : ℕ // ∃ p ∈ I, n ∈ p.S}
  let ch : E → ℕ := fun n => n.2.choose.ch n
  let lt : E → E → Prop := fun m n => ∃ p ∈ I, m.1 ∈ p.S ∧ n.1 ∈ p.S ∧ p.lt m n
  have hch : ∀ (n : E), ∀ p ∈ I, n.1 ∈ p.S → ch n = p.ch n := by
    intro n p hp hn
    obtain ⟨r, -, h, h'⟩ := I.directed _ n.2.choose_spec.1 p hp
    exact (h.2.1 n n.2.choose_spec.2).symm.trans (h'.2.1 n hn)
  have hlt : ∀ (m n : E), ∀ p ∈ I, m.1 ∈ p.S → n.1 ∈ p.S → (lt m n ↔ p.lt m n) := by
    intro m n p hp hm hn
    refine ⟨?_, fun h => ⟨p, hp, hm, hn, h⟩⟩
    rintro ⟨q, hq, hm', hn', h⟩
    obtain ⟨r, -, h1, h2⟩ := I.directed q hq p hp
    exact (h2.2.2 m hm n hn).1 ((h1.2.2 m hm' n hn').2 h)
  have hfin : ∀ F : Finset E, ∃ p ∈ I, ∀ n ∈ F, n.1 ∈ p.S := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨p₀, hI₀, by simp⟩
    | insert a F _ ih =>
      obtain ⟨p, hp, h⟩ := ih
      obtain ⟨q, hq, ha⟩ := a.2
      obtain ⟨r, hr, h1, h2⟩ := I.directed p hp q hq
      refine ⟨r, hr, fun n hn => ?_⟩
      rcases Finset.mem_insert.1 hn with rfl | hn
      exacts [h2.1 ha, h1.1 (h n hn)]
  have hne : Nonempty E := by
    obtain ⟨x⟩ := H₀.nonempty
    exact ⟨⟨k₀ x, p₀, hI₀, hp₀.mem x⟩⟩
  -- finitely many events are events of one history
  have hhist : ∀ F : Finset E, ∃ p ∈ I, (∀ n ∈ F, n.1 ∈ p.S) ∧ ∃ H ∈ 𝓗, ∃ k, p.Names H k ∧
      ∀ n ∈ F, ∃ x, k x = n.1 := fun F => by
    obtain ⟨p, hp, h⟩ := hfin F
    obtain ⟨H, hH, k, hk⟩ := p.names
    exact ⟨p, hp, h, H, hH, k, hk, fun n hn => (hk.mem_iff _).1 (h n hn)⟩
  -- if a request applies, there is an answer in a condition that also contains the given events
  have hget : ∀ (r : Cond.Request) (F : Finset E), (∀ p ∈ I, (∀ n ∈ F, n.1 ∈ p.S) → Cond.Asks p r) →
      ∃ q ∈ I, (∀ n ∈ F, n.1 ∈ q.S) ∧ ∃ x : E, x.1 ∈ q.S ∧ q.Answers x.1 r := by
    intro r F h
    obtain ⟨p, hp, hF⟩ := hfin F
    obtain ⟨p', hp', hr, x, hx, ha⟩ := hI (.inl r) p hp (h p hp hF)
    obtain ⟨q, hq, h1, h2⟩ := I.directed p hp p' hp'
    exact ⟨q, hq, fun n hn => h1.1 (hF n hn), ⟨x, p', hp', hx⟩, h2.1 hx, ha.mono h2 hr hx⟩
  let F : Frame 𝓗 :=
    { Event := E
      countable := inferInstance
      nonempty := hne
      chain := ch
      lt := lt
      irrefl := fun e => by
        obtain ⟨p, hp, hF, H, hH, k, hk, hx⟩ := hhist {e}
        obtain ⟨x, hx⟩ := hx e (by simp)
        rw [hlt e e p hp (hF e (by simp)) (hF e (by simp)), ← hx, hk.lt_iff]
        exact H.irrefl x
      trans := fun e f g h h' => by
        obtain ⟨p, hp, hF, H, hH, k, hk, hx⟩ := hhist {e, f, g}
        have he := hF e (by simp)
        have hf := hF f (by simp)
        have hg := hF g (by simp)
        obtain ⟨x, hx1⟩ := hx e (by simp)
        obtain ⟨y, hx2⟩ := hx f (by simp)
        obtain ⟨z, hx3⟩ := hx g (by simp)
        rw [hlt _ _ p hp he hf, ← hx1, ← hx2, hk.lt_iff] at h
        rw [hlt _ _ p hp hf hg, ← hx2, ← hx3, hk.lt_iff] at h'
        rw [hlt _ _ p hp he hg, ← hx1, ← hx3, hk.lt_iff]
        exact h1 H hH x y z h h'
      total := fun e f hc hne => by
        obtain ⟨p, hp, hF, H, hH, k, hk, hx⟩ := hhist {e, f}
        have he := hF e (by simp)
        have hf := hF f (by simp)
        obtain ⟨x, hx1⟩ := hx e (by simp)
        obtain ⟨y, hx2⟩ := hx f (by simp)
        rw [hch _ p hp he, hch _ p hp hf, ← hx1, ← hx2, hk.ch_iff] at hc
        rw [hlt _ _ p hp he hf, hlt _ _ p hp hf he, ← hx1, ← hx2, hk.lt_iff, hk.lt_iff]
        exact H.total_chain x y hc fun h => hne (Subtype.ext (hx1.symm.trans (h ▸ hx2)))
      after := fun e f => by
        obtain ⟨q, hq, hF, x, hx, h⟩ := hget (.after e f) {e, f} fun p _ h => ⟨h e (by simp), h f (by simp)⟩
        have he := hF e (by simp)
        have hf := hF f (by simp)
        refine ⟨x, ?_⟩
        rw [hch _ q hq hx, hch _ q hq he, hlt _ _ q hq he hx, hlt _ _ q hq hx hf, hlt _ _ q hq he hf,
          hlt _ _ q hq hf hx, hlt _ _ q hq hf he]
        exact ⟨h.1, h.2.1, fun h' => h.2.2 fun h'' => h' (Subtype.ext h'')⟩
      before := fun e f => by
        obtain ⟨q, hq, hF, x, hx, h⟩ := hget (.before e f) {e, f} fun p _ h => ⟨h e (by simp), h f (by simp)⟩
        have he := hF e (by simp)
        have hf := hF f (by simp)
        refine ⟨x, ?_⟩
        rw [hch _ q hq hx, hch _ q hq he, hlt _ _ q hq hx he, hlt _ _ q hq hx hf, hlt _ _ q hq he hf,
          hlt _ _ q hq hf hx, hlt _ _ q hq hf he]
        exact ⟨h.1, h.2.1, fun h' => h.2.2 fun h'' => h' (Subtype.ext h'')⟩
      between := fun e e' f a b c d => by
        obtain ⟨q, hq, hF, x, hx, h⟩ := hget (.between e e' f) {e, e', f} fun p hp h => by
          have he := h e (by simp)
          have he' := h e' (by simp)
          have hf := h f (by simp)
          refine ⟨he, he', hf, ?_⟩
          rw [← hch _ p hp he, ← hch _ p hp he', ← hch _ p hp hf, ← hlt _ _ p hp he he', ← hlt _ _ p hp he hf]
          exact ⟨a, b, c, d⟩
        have he := hF e (by simp)
        have he' := hF e' (by simp)
        have hf := hF f (by simp)
        refine ⟨x, ?_⟩
        rw [hch _ q hq hx, hch _ q hq hf, hlt _ _ q hq he hx, hlt _ _ q hq he' hx]
        exact h
      between' := fun e e' f f' a b c d a' b' c' => by
        obtain ⟨q, hq, hF, x, hx, h⟩ := hget (.between' e e' f f') {e, e', f, f'} fun p hp h => by
          have he := h e (by simp)
          have he' := h e' (by simp)
          have hf := h f (by simp)
          have hf' := h f' (by simp)
          refine ⟨he, he', hf, hf', ?_⟩
          rw [← hch _ p hp he, ← hch _ p hp he', ← hch _ p hp hf, ← hch _ p hp hf', ← hlt _ _ p hp he he',
            ← hlt _ _ p hp he hf, ← hlt _ _ p hp hf hf', ← hlt _ _ p hp he' hf']
          exact ⟨a, b, c, d, a', b', c'⟩
        have he := hF e (by simp)
        have hf := hF f (by simp)
        have hf' := hF f' (by simp)
        refine ⟨x, ?_⟩
        rw [hch _ q hq hx, hch _ q hq he, hlt _ _ q hq hx hf, hlt _ _ q hq hx hf']
        exact h
      unbounded := fun f c a => by
        obtain ⟨q, hq, hF, x, hx, h⟩ := hget (.unbounded f c) {f, c} fun p hp h => by
          have hf := h f (by simp)
          have hc := h c (by simp)
          refine ⟨hf, hc, ?_⟩
          rw [← hch _ p hp hf, ← hch _ p hp hc]
          exact a
        have hf := hF f (by simp)
        have hc := hF c (by simp)
        refine ⟨x, ?_⟩
        rw [hch _ q hq hx, hch _ q hq hc, hlt _ _ q hq hx hf]
        exact h
      mem := fun K φ hc hl => by
        have := Fintype.ofFinite K.Event
        obtain ⟨p, hp, hF, H, hH, k, hk, hx⟩ := hhist (Finset.univ.image φ)
        have hF' := fun e => hF (φ e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
        choose y hy using fun e => hx (φ e) (Finset.mem_image_of_mem _ (Finset.mem_univ e))
        refine h2 H hH K ⟨⟨y, fun e f => ?_, fun e f => ?_⟩⟩
        · rw [← hk.ch_iff, hy, hy, ← hch _ p hp (hF' e), ← hch _ p hp (hF' f), hc]
        · rw [← hk.lt_iff, hy, hy, ← hlt _ _ p hp (hF' e) (hF' f), hl] }
  refine ⟨F, ⟨fun x => ⟨k₀ x, p₀, hI₀, hp₀.mem x⟩, fun e f => ?_, fun e f => ?_⟩, fun h3 H hH => ?_⟩
  · change ch _ = ch _ ↔ _
    rw [hch _ p₀ hI₀ (hp₀.mem e), hch _ p₀ hI₀ (hp₀.mem f)]
    exact hp₀.ch_iff e f
  · change lt _ _ ↔ _
    rw [hlt _ _ p₀ hI₀ (hp₀.mem e) (hp₀.mem f)]
    exact hp₀.lt_iff e f
  · obtain ⟨c, hc⟩ := Cond.Code.exists_of H
    obtain ⟨q, hq, k, hk1, hk2, hk3⟩ := hI (.inr c) p₀ hI₀ ⟨h3, H, hH, hc⟩
    obtain ⟨x, hx, hx1, hx2⟩ := hc
    choose i hi using hx
    refine ⟨fun e => ⟨k (i e), q, hq, hk1 _⟩, fun e f => ?_, fun e f => ?_⟩
    · change ch _ = ch _ ↔ _
      rw [hch _ q hq (hk1 _), hch _ q hq (hk1 _)]
      exact (hk2 _ _).trans ((hx1 _ _).trans (by rw [hi, hi]))
    · change lt _ _ ↔ _
      rw [hlt _ _ q hq (hk1 _) (hk1 _)]
      exact (hk3 _ _).trans ((hx2 _ _).trans (by rw [hi, hi]))

end PhysicalMemory
