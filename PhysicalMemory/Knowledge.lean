module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation

/-!
# What a fixed family of broadcasts can make known

An observer is an agent at a specified time, or a group pooling its records.
It sees a fixed set of channels. A source knows the whole input and may send
an arbitrary finite word on each channel. See `notes/DISCLOSURE.md`.

The first criterion uses a deterministic source. The second allows private
coins and asks for exactly the prescribed possible inputs at *each* concrete
history. The modal language can mention inputs, not the extra private coins.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge

open Relation

variable {I C H X A : Type}

/-- A step can use any member of the group. -/
def Path (R : I → X → X → Prop) (G : Set I) : X → X → Prop :=
  ReflTransGen fun x y => ∃ i ∈ G, R i x y

/-- Individual observations and pooled observations can both be indices.
Common knowledge uses paths of arbitrary finite length. -/
inductive Formula (I H : Type) where
  | fact (p : H → Prop)
  | neg (φ : Formula I H)
  | conj (φ ψ : Formula I H)
  | knows (i : I) (φ : Formula I H)
  | common (G : Set I) (φ : Formula I H)

def Holds (π : X → H) (R : I → X → X → Prop) : Formula I H → X → Prop
  | .fact p, x => p (π x)
  | .neg φ, x => ¬ Holds π R φ x
  | .conj φ ψ, x => Holds π R φ x ∧ Holds π R ψ x
  | .knows i φ, x => ∀ y, R i x y → Holds π R φ y
  | .common G φ, x => ∀ y, Path R G x y → Holds π R φ y

/-- Exactly the target alternatives must remain possible from each history. -/
def Projects (π : X → H) (R : I → X → X → Prop) (T : I → H → H → Prop) : Prop :=
  ∀ i x h, T i (π x) h ↔ ∃ y, π y = h ∧ R i x y

variable {π : X → H} {R : I → X → X → Prop} {T : I → H → H → Prop}

theorem Projects.path (hp : Projects π R T) (G : Set I) (x : X) (h : H) :
    Path T G (π x) h ↔ ∃ y, π y = h ∧ Path R G x y := by
  constructor
  · intro p
    induction p with
    | refl => exact ⟨x, rfl, .refl⟩
    | tail _ step ih =>
      obtain ⟨y, rfl, hy⟩ := ih
      obtain ⟨i, hi, ht⟩ := step
      obtain ⟨z, hz, hr⟩ := (hp i y _).mp ht
      exact ⟨z, hz, .tail hy ⟨i, hi, hr⟩⟩
  · rintro ⟨y, rfl, p⟩
    induction p with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i, hi, hr⟩ := step
      exact .tail ih ⟨i, hi, (hp i _ _).mpr ⟨_, rfl, hr⟩⟩

/-- The one-step condition is exact for the full language, including arbitrary nesting. -/
theorem projects_iff :
    Projects π R T ↔ ∀ (φ : Formula I H) x, Holds π R φ x ↔ Holds id T φ (π x) := by
  constructor
  · intro hp φ
    induction φ with
    | fact => exact fun _ => Iff.rfl
    | neg _ ih => exact fun x => not_congr (ih x)
    | conj _ _ ih ig => exact fun x => and_congr (ih x) (ig x)
    | knows i _ ih =>
      intro x
      simp only [Holds]
      constructor
      · intro h y hy
        obtain ⟨z, rfl, hz⟩ := (hp i x y).mp hy
        exact (ih z).mp (h z hz)
      · exact fun h y hy => (ih y).mpr (h _ ((hp i x _).mpr ⟨y, rfl, hy⟩))
    | common G _ ih =>
      intro x
      simp only [Holds]
      constructor
      · intro h y hy
        obtain ⟨z, rfl, hz⟩ := (hp.path G x y).mp hy
        exact (ih z).mp (h z hz)
      · exact fun h y hy => (ih y).mpr (h _ ((hp.path G x _).mpr ⟨y, rfl, hy⟩))
  · intro ha i x h
    have he := ha (.knows i (.neg (.fact fun k => k = h))) x
    simp only [Holds, id_eq] at he
    constructor
    · intro ht
      by_contra hn
      exact he.mp (fun y hy heq => hn ⟨y, heq, hy⟩) h ht rfl
    · rintro ⟨y, rfl, hy⟩
      by_contra hn
      exact he.mpr (fun z hz heq => hn (heq ▸ hz)) y hy rfl

/-- Channel sets are fixed independently of the input. -/
def Agree (S : Set C) (a b : C → A) : Prop := ∀ c ∈ S, a c = b c

variable (V : I → Set C) (E : I → Setoid H)

/-! ## Unrestricted assignments

One pass through a list of observers can change every coordinate except
those seen by all of them. Over a promised subset of the inputs the
intermediate assignment in `splice` may be missing.
-/

private def Shared (l : List I) : Set C := {c | ∀ i ∈ l, c ∈ V i}

private theorem splice {x y : C → A} {i : I} {l : List I}
    (h : Agree (Shared V (i :: l)) x y) :
    ∃ z, Agree (V i) x z ∧ Agree (Shared V l) z y := by
  classical
  refine ⟨fun c => if c ∈ V i then x c else y c, fun c hc => (ite_eq_left hc).symm, ?_⟩
  intro c hc
  dsimp only
  split
  · rename_i hi
    exact h c (List.forall_mem_cons.mpr ⟨hi, hc⟩)
  · rfl

private theorem agree_nil {x y : C → A} : Agree (Shared V []) x y ↔ x = y :=
  ⟨fun h => funext fun c => h c (fun _ hi => (List.not_mem_nil hi).elim),
   fun h c _ => congrFun h c⟩

private theorem sweep (G : Set I) (l : List I) (hl : ∀ i ∈ l, i ∈ G) (x y : C → A)
    (h : Agree (Shared V l) x y) : Path (fun i => Agree (V i)) G x y := by
  induction l generalizing x with
  | nil => rw [(agree_nil V).mp h]; exact .refl
  | cons i l ih =>
    obtain ⟨z, hx, hy⟩ := splice V h
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp hl
    exact ReflTransGen.head ⟨i, hi, hx⟩ (ih ht z hy)

private theorem one_pass (l : List I) (φ : Formula I (C → A)) (x : C → A) :
    Holds id (fun i => Agree (V i)) (l.foldr Formula.knows φ) x ↔
      ∀ y, Agree (Shared V l) x y → Holds id (fun i => Agree (V i)) φ y := by
  induction l generalizing x with
  | nil => simp [agree_nil]
  | cons i l ih =>
    simp only [List.foldr_cons, Holds, ih]
    constructor
    · intro hp y hy
      obtain ⟨z, hx, hz⟩ := splice V hy
      exact hp z hx y hz
    · intro hp z hx y hy
      apply hp y
      intro c hc
      obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp hc
      exact (hx c hi).trans (hy c ht)

/-- For the full product of input coordinates, nested individual knowledge
along any list equals common knowledge among the agents in the list. -/
theorem iterated_iff_common (l : List I) (φ : Formula I (C → A)) (x : C → A) :
    Holds id (fun i => Agree (V i)) (l.foldr Formula.knows φ) x ↔
      Holds id (fun i => Agree (V i)) (.common {i | i ∈ l} φ) x := by
  rw [one_pass, Holds]
  constructor
  · intro hp y hy
    apply hp y
    intro c hc
    clear hp
    induction hy with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, hi, he⟩ := step
      exact ih.trans (he c (hc i hi))
  · exact fun hp y hy => hp y (sweep V _ l (fun _ hi => hi) x y hy)

/-! ## Exact disclosure -/

/-- Every observer gets exactly its prescribed partition. -/
def Deterministic : Prop :=
  ∃ A : Type, Finite A ∧ ∃ f : H → C → A,
    ∀ i h k, (E i).r h k ↔ Agree (V i) (f h) (f k)

/-- The connected components for the audience of one channel. -/
def Component (c : C) : H → H → Prop :=
  EqvGen fun h k => ∃ i, c ∈ V i ∧ (E i).r h k

theorem deterministic_iff [Finite H] :
    Deterministic V E ↔ ∀ i h k, (∀ c ∈ V i, Component V E c h k) → (E i).r h k := by
  constructor
  · rintro ⟨A, _, f, hf⟩ i h k hconn
    refine (hf i h k).mpr fun c hc => ?_
    have hstep := hconn c hc
    clear hconn
    induction hstep with
    | rel h k hrel =>
      obtain ⟨j, hj, he⟩ := hrel
      exact (hf j h k).mp he c hj
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ig => exact ih.trans ig
  · intro hsep
    let f (h : H) (c : C) := {k | Component V E c h k}
    refine ⟨Set H, inferInstance, f, fun i h k => ⟨?_, ?_⟩⟩
    · intro he c hc
      have hs : Component V E c h k := .rel _ _ ⟨i, hc, he⟩
      ext z
      exact ⟨fun hz => .trans _ _ _ (.symm _ _ hs) hz, fun hz => .trans _ _ _ hs hz⟩
    · intro ha
      apply hsep i h k
      intro c hc
      have hk : k ∈ f k c := EqvGen.refl _
      exact (show k ∈ f h c from (ha c hc).symm ▸ hk)

/-- Extra histories may differ in the private choices of the source.
The condition is pointwise, including after the observer has seen the actual words. -/
def WithCoins : Prop :=
  ∃ X A : Type, Finite X ∧ Finite A ∧ ∃ (π : X → H) (f : X → C → A),
    Function.Surjective π ∧
      Projects π (fun i x y => Agree (V i) (f x) (f y)) (fun i => (E i).r)

/-- Seeing more channels can only refine the partition. Seeing none conveys nothing. -/
def MonotoneViews : Prop :=
  (∀ i, V i = ∅ → ∀ h k, (E i).r h k) ∧
  (∀ i j, V i ⊆ V j → ∀ h k, (E j).r h k → (E i).r h k)

theorem necessary : WithCoins V E → MonotoneViews V E := by
  rintro ⟨X, A, _, _, π, f, hπ, hp⟩
  constructor
  · intro i hi h k
    obtain ⟨x, rfl⟩ := hπ h
    obtain ⟨y, rfl⟩ := hπ k
    exact (hp i x _).mpr ⟨y, rfl, fun c hc => by simp [hi] at hc⟩
  · intro i j hsub h k hk
    obtain ⟨x, rfl⟩ := hπ h
    obtain ⟨y, rfl, hy⟩ := (hp j x k).mp hk
    exact (hp i x _).mpr ⟨y, rfl, fun c hc => hy c (hsub hc)⟩

/- Each observer gets a separate column of the message table. The sum
down that column on the channels it receives names its class. -/
private abbrev Word (H : Type) := H → ZMod 2

private noncomputable def label (i : I) (h : H) : Word H := by
  classical
  exact fun k => if (E i).r h k then 1 else 0

private theorem label_eq (i : I) (h k : H) :
    label E i h = label E i k ↔ (E i).r h k := by
  classical
  constructor
  · intro he
    by_contra hn
    have hk := congrFun he k
    simp [label, hn] at hk
  · intro hr
    funext z
    have e := (E i).iseqv
    have hz : (E i).r h z ↔ (E i).r k z :=
      ⟨e.trans (e.symm hr), e.trans hr⟩
    simp only [label, hz]

section Sharing

variable [Finite C]

private noncomputable def total (S : Set C) (f : C → Word H) : Word H :=
  ∑ c ∈ (Set.toFinite S).toFinset, f c

private theorem same_total {S : Set C} {f g : C → Word H} (he : ∀ c ∈ S, f c = g c) :
    total S f = total S g :=
  Finset.sum_congr rfl fun c hc => he c (by simpa using hc)

private def Valid (h : H) (a : C → I → Word H) : Prop :=
  ∀ i, (V i).Nonempty → total (V i) (fun c => a c i) = label E i h

/-- Keep the entries on S. In each incomplete column, change a single unseen entry. -/
private theorem extend (S : Set C) (a : C → I → Word H) (k : H)
    (hok : ∀ i, V i ⊆ S → (V i).Nonempty →
      total (V i) (fun c => a c i) = label E i k) :
    ∃ b, Valid V E k b ∧ Agree S a b := by
  classical
  have ex (i : I) : ∃ f : C → Word H, ((V i).Nonempty → total (V i) f = label E i k) ∧
      ∀ c ∈ S, a c i = f c := by
    by_cases h : V i ⊆ S
    · exact ⟨_, hok i h, fun _ _ => rfl⟩
    obtain ⟨d, hd, hn⟩ := Set.not_subset.mp h
    let δ := label E i k - total (V i) (fun c => a c i)
    refine ⟨fun c => a c i + if c = d then δ else 0, fun _ => ?_, ?_⟩
    · simp [total, Finset.sum_add_distrib, hd, δ]
    · intro c hc
      have hne : c ≠ d := fun hcd => hn (hcd ▸ hc)
      simp [hne]
  choose f hf hf' using ex
  exact ⟨fun c i => f i c, hf, fun c hc => funext fun i => hf' i c hc⟩

theorem withCoins_iff [Finite H] [Finite I] : WithCoins V E ↔ MonotoneViews V E := by
  refine ⟨necessary V E, fun hm => ?_⟩
  let A := I → Word H
  let X := {p : H × (C → A) // Valid V E p.1 p.2}
  let π : X → H := fun x => x.1.1
  let f : X → C → A := fun x => x.1.2
  refine ⟨X, A, inferInstance, inferInstance, π, f, ?_, ?_⟩
  · intro h
    obtain ⟨b, hb, _⟩ := extend V E ∅ 0 h
      (fun _ hs ⟨c,hc⟩ => (Set.notMem_empty c (hs hc)).elim)
    exact ⟨⟨(h,b), hb⟩, rfl⟩
  · intro i x k
    constructor
    · intro hk
      obtain ⟨b, hb, he⟩ := extend V E (V i) (f x) k fun j hs hne =>
        (x.2 j hne).trans ((label_eq E j _ _).mpr (hm.2 j i hs _ _ hk))
      exact ⟨⟨(k,b), hb⟩, rfl, he⟩
    · rintro ⟨y, rfl, hy⟩
      rcases Set.eq_empty_or_nonempty (V i) with he | he
      · exact hm.1 i he _ _
      apply (label_eq E i _ _).mp
      exact (x.2 i he).symm.trans ((same_total (fun c hc => congrFun (hy c hc) i)).trans (y.2 i he))

end Sharing

/-- A word visible to two different observers has no variation over a
fixed input. An exclusively visible word may still vary. -/
def StableShared (π : X → H) (f : X → C → A) : Prop :=
  ∀ i j, i ≠ j → ∀ c ∈ V i, c ∈ V j → ∀ x y, π x = π y → f x c = f y c

/-- If coins help at all, some pair must share an extra observation.
This is about common information conditional on one fixed original input. -/
theorem deterministic_of_stable [Finite H] (π : X → H) (f : X → C → A)
    (hπ : Function.Surjective π)
    (hp : Projects π (fun i x y => Agree (V i) (f x) (f y)) (fun i => (E i).r))
    (hs : StableShared V π f) : Deterministic V E := by
  obtain ⟨g, hg⟩ := hπ.hasRightInverse
  apply (deterministic_iff V E).mpr
  intro i h k joint
  have mono (c : C) (hc : c ∈ V i) : (E i).r h k ∨ f (g h) c = f (g k) c := by
    have p := joint c hc
    clear joint
    by_cases hshared : ∃ j, i ≠ j ∧ c ∈ V j
    · obtain ⟨j, hij, hj⟩ := hshared
      right
      induction p with
      | rel h k he =>
        obtain ⟨l, hl, hk⟩ := he
        obtain ⟨y, hy, hy'⟩ := (hp l (g h) k).mp (by rw [hg h]; exact hk)
        exact (hy' c hl).trans (hs i j hij c hc hj y (g k) (hy.trans (hg k).symm))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ig => exact ih.trans ig
    · left
      induction p with
      | rel _ _ he =>
        obtain ⟨j, hj, hk⟩ := he
        obtain rfl : i = j := by_contra fun hn => hshared ⟨j, hn, hj⟩
        exact hk
      | refl => exact (E i).iseqv.refl _
      | symm _ _ _ ih => exact (E i).iseqv.symm ih
      | trans _ _ _ _ _ ih ig => exact (E i).iseqv.trans ih ig
  by_contra hn
  apply hn
  have h' := (hp i (g h) k).mpr ⟨g k, hg k, fun c hc => (mono c hc).resolve_left hn⟩
  rwa [hg h] at h'

end PhysicalMemory.Knowledge
