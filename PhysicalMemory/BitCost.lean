module

public import PhysicalMemory.Knowledge
public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

/-!
# How many bits does private delivery take?

One word for each reader, with every combination possible. A single
sender can use private randomness. Slots have fixed audiences. The
claims concern support, including the number of distinct transmitted
vectors over *each* input. See BIT-COST.md.

For each intended reader i, join two other readers when both can miss
one slot heard by i. Fix one order of the readers for all these graphs.
Each vertex with no earlier neighbour contributes the length of word i
to a lower bound on the total transmission. The first such vertex in
each graph pays for the input itself. The others force distinct histories.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge.Delivery

open Finset

variable {I C : Type}

/-- Bits in the independent input words, with zero lengths allowed. -/
abbrev Input (w : I → ℕ) := (i : I) → Fin (w i) → Bool

/-- A nonempty support at each input, with exactly the prescribed
possible inputs at every individual record. -/
def Exact (V : I → Set C) (w : I → ℕ) (H : Input w → Set (C → Bool)) : Prop :=
  (∀ x, (H x).Nonempty) ∧ ∀ i x a, a ∈ H x → ∀ y,
    x i = y i ↔ ∃ b ∈ H y, Agree (V i) a b

/-- Slots missed by j and heard by some member of T. -/
def Cut (V : I → Set C) (j : I) (T : Finset I) : Set C :=
  {c | c ∉ V j ∧ ∃ i ∈ T, c ∈ V i}

variable {V : I → Set C} {w : I → ℕ} {H : Input w → Set (C → Bool)}

private theorem bool_card : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]

private theorem input_card [Fintype I] (w : I → ℕ) :
    Nat.card (Input w) = 2 ^ ∑ i, w i := by
  unfold Input
  rw [Nat.card_pi, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ ↦ by rw [Nat.card_fun, bool_card, Nat.card_fin]

private abbrev Choices (w : I → ℕ) (T : Finset I) := Input (fun i : T ↦ w i)

private theorem choices_card (w : I → ℕ) (T : Finset I) :
    Nat.card (Choices w T) = 2 ^ ∑ i ∈ T, w i := by
  rw [input_card, sum_subtype T (fun _ ↦ Iff.rfl)]

private noncomputable def change (x : Input w) {T : Finset I} (u : Choices w T) :
    Input w := by
  classical
  exact fun i ↦ if h : i ∈ T then u ⟨i,h⟩ else x i

private theorem vary (h : Exact V w H) {x : Input w} {a : C → Bool} (ha : a ∈ H x)
    {j : I} {T : Finset I} (hj : j ∉ T) (u : Choices w T) :
    ∃ b ∈ H (change x u), Agree (V j) a b :=
  (h.2 j x a ha _).mp (by simp [change, hj])

private theorem distinguish (h : Exact V w H) {x : Input w} {a b b' : C → Bool}
    {j : I} {T : Finset I} {u v : Choices w T}
    (hb : b ∈ H (change x u)) (hb' : b' ∈ H (change x v))
    (e : Agree (V j) a b) (e' : Agree (V j) a b')
    (hc : Agree (Cut V j T) b b') : u = v := by
  classical
  funext i
  have eq : change x u i = change x v i := by
    apply (h.2 i _ b hb _).mpr
    refine ⟨b', hb', fun c hci ↦ ?_⟩
    by_cases hcj : c ∈ V j
    · exact (e c hcj).symm.trans (e' c hcj)
    · exact hc c ⟨hcj, i, i.property, hci⟩
  simpa [change, i.property] using eq

/-- A group of intended readers needs at least its total demand in
slots unseen by any one outsider. -/
theorem cut_bound [Finite C] (h : Exact V w H) {j : I} {T : Finset I} (hj : j ∉ T) :
    ∑ i ∈ T, w i ≤ Nat.card (Cut V j T) := by
  let x : Input w := fun _ _ ↦ false
  obtain ⟨a,ha⟩ := h.1 x
  choose b hb e using vary h ha hj
  let f : Choices w T → (Cut V j T → Bool) := fun u c ↦ b u c
  have hf : Function.Injective f := fun u v he ↦
    distinguish h (hb u) (hb v) (e u) (e v) fun c hc ↦ congrFun he ⟨c,hc⟩
  have bound := Nat.card_le_card_of_injective f hf
  rw [choices_card, Nat.card_fun, bool_card] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- Reset the input while retaining S. For each word to be changed,
some other reader sees S. Two successive such readers suffice. -/
private theorem restore (h : Exact V w H) {x y : Input w} {a : C → Bool} (ha : a ∈ H x)
    (S : Set C) (free : ∀ i, x i ≠ y i → ∃ k, k ≠ i ∧ S ⊆ V k) :
    ∃ b ∈ H y, Agree S a b := by
  classical
  by_cases eq : x = y
  · exact ⟨a, eq ▸ ha, fun _ _ ↦ rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! he
    exact eq (funext he)
  obtain ⟨k,_,sk⟩ := free i hi
  by_cases e : x k = y k
  · obtain ⟨b,hb,hb'⟩ := (h.2 k x a ha y).mp e
    exact ⟨b, hb, fun c hc ↦ hb' c (sk hc)⟩
  obtain ⟨l,hl,sl⟩ := free k e
  let z := Function.update x k (y k)
  obtain ⟨b,hb,hb'⟩ := (h.2 l x a ha z).mp (by simp [z, hl])
  obtain ⟨d,hd,hd'⟩ := (h.2 k z b hb y).mp (by simp [z])
  exact ⟨d,hd,fun c hc ↦ (hb' c (sl hc)).trans (hd' c (sk hc))⟩

variable [LinearOrder I]

/-- For reader i select any other readers j with no earlier neighbour:
whenever j misses a slot heard by i, everyone earlier hears it. -/
def Ordered (V : I → Set C) (s : I → Finset I) : Prop :=
  ∀ i j, j ∈ s i → j ≠ i ∧ ∀ k < j, ∀ c ∈ V i, c ∈ V j ∨ c ∈ V k

variable [Fintype I] {s : I → Finset I}

private def branch (pos : ∀ i, (s i).Nonempty) (j : I) : Finset I :=
  univ.filter fun i ↦ j ∈ (s i).erase ((s i).min' (pos i))

private theorem branch_mem {pos : ∀ i, (s i).Nonempty} {i j : I} (h : i ∈ branch pos j) :
    j ∈ (s i).erase ((s i).min' (pos i)) :=
  (mem_filter.mp h).2

private theorem earlier (ord : Ordered V s) {pos : ∀ i, (s i).Nonempty}
    {j k : I} (hk : k < j) : Cut V j (branch pos j) ⊆ V k := by
  rintro c ⟨hcj,i,hi,hci⟩
  exact ((ord i j (mem_of_mem_erase (branch_mem hi))).2 k hk c hci).resolve_left hcj

private theorem alternatives (ord : Ordered V s) {pos : ∀ i, (s i).Nonempty}
    {j i : I} (hi : i ∈ branch pos j) : ∃ k < j, k ≠ i :=
  ⟨_, (s i).min'_lt_of_mem_erase_min' (pos i) (branch_mem hi),
    (ord i _ ((s i).min'_mem (pos i))).1⟩

/-- Assign all branch variables at once. The selected columns determine
the variables indexed by the selected steps. Add steps in descending
order, so restoration preserves all the columns already used. -/
private theorem encode (h : Exact V w H) (ord : Ordered V s)
    (pos : ∀ i, (s i).Nonempty) (x : Input w) (S : Finset I) :
    ∃ f : ((j : I) → Choices w (branch pos j)) → (C → Bool),
      (∀ u, f u ∈ H x) ∧
      ∀ u v, (∀ j ∈ S, Agree (Cut V j (branch pos j)) (f u) (f v)) →
        ∀ j ∈ S, u j = v j := by
  induction S using Finset.induction_on_min with
  | empty =>
    obtain ⟨a,ha⟩ := h.1 x
    exact ⟨fun _ ↦ a, fun _ ↦ ha, fun _ _ _ _ hj ↦ (notMem_empty _ hj).elim⟩
  | insert j S hj ih =>
    obtain ⟨f,hf,readf⟩ := ih
    have hjj : j ∉ branch pos j := fun he ↦
      (ord j j (mem_of_mem_erase (branch_mem he))).1 rfl
    let A := (k : I) → Choices w (branch pos k)
    let old : A → A := fun u k ↦ if k ∈ S then u k else fun _ _ ↦ false
    choose b hb eb using fun u ↦ vary h (hf (old u)) hjj (u j)
    let R := {c | ∃ k ∈ insert j S, c ∈ Cut V k (branch pos k)}
    have back (u : A) (i) (he : change x (u j) i ≠ x i) : ∃ l, l ≠ i ∧ R ⊆ V l := by
      have hi : i ∈ branch pos j := by
        by_contra hnot
        exact he (by simp [change, hnot])
      obtain ⟨l,hl,hli⟩ := alternatives ord hi
      refine ⟨l,hli,?_⟩
      rintro c ⟨k,hk,hc⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact earlier ord hl hc
      · exact earlier ord (hl.trans (hj k hk)) hc
    choose g hg eg using fun u ↦ restore h (hb u) R (back u)
    refine ⟨g,hg,?_⟩
    intro u v he
    have eq (k) (hk : k ∈ insert j S) : Agree (Cut V k (branch pos k)) (b u) (b v) := by
      intro c hc
      have hR : c ∈ R := ⟨k,hk,hc⟩
      exact (eg u c hR).trans ((he k hk c hc).trans (eg v c hR).symm)
    have known : ∀ k ∈ S, old u k = old v k := by
      apply readf
      intro k hk c hc
      have hm : c ∈ V j := earlier ord (hj k hk) hc
      exact (eb u c hm).trans ((eq k (mem_insert_of_mem hk) c hc).trans (eb v c hm).symm)
    have same : old u = old v := by
      funext k
      by_cases hk : k ∈ S
      · exact known k hk
      · simp [old, hk]
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · have e : Agree (V k) (f (old u)) (b v) := same.symm ▸ eb v
      exact distinguish h (hb u) (hb v) (eb u) e (eq k (mem_insert_self ..))
    · simpa [old, hk] using known k hk

private theorem branch_count (w : I → ℕ) (pos : ∀ i, (s i).Nonempty) :
    Nat.card ((j : I) → Choices w (branch pos j)) =
      2 ^ ∑ i, ((s i).card - 1) * w i := by
  rw [Nat.card_pi]
  simp_rw [choices_card]
  rw [prod_pow_eq_pow_sum]
  congr 1
  simp_rw [branch, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    card_erase_of_mem ((s i).min'_mem (pos i)), smul_eq_mul]

omit [LinearOrder I] [Fintype I] in
private theorem recover_input (h : Exact V w H) {x y : Input w} {a : C → Bool}
    (hx : a ∈ H x) (hy : a ∈ H y) : x = y :=
  funext fun i ↦ (h.2 i x a hx y).mpr ⟨a,hy,fun _ _ ↦ rfl⟩

omit [LinearOrder I] [Fintype I] in
private theorem embed [Finite C] (h : Exact V w H) {r : ℕ}
    (many : ∀ x, 2 ^ r ≤ Nat.card (H x)) :
    ∃ g : Input w × Fin (2 ^ r) ↪ (C → Bool), ∀ x u, g (x,u) ∈ H x := by
  classical
  have large (x : Input w) : Nonempty (Fin (2 ^ r) ↪ H x) := by
    let _ := Fintype.ofFinite (H x)
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact many x
  let f (x) := (large x).some
  let g : Input w × Fin (2 ^ r) → (C → Bool) := fun p ↦ (f p.1 p.2).val
  have hg : Function.Injective g := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have ex : x = y := by
      funext i
      exact (h.2 i x _ (f x u).property y).mpr
        ⟨_, (f y v).property, fun c _ ↦ congrFun he c⟩
    subst y
    have : u = v := (f x).injective (Subtype.ext he)
    rw [this]
  exact ⟨⟨g,hg⟩,fun x u ↦ (f x u).property⟩

omit [LinearOrder I] in
/-- A lower bound on the number of histories over every input gives a
bit bound, since the full vector determines the input. -/
theorem bits_of_histories [Finite C] (h : Exact V w H) {r : ℕ}
    (many : ∀ x, 2 ^ r ≤ Nat.card (H x)) : (∑ i, w i) + r ≤ Nat.card C := by
  obtain ⟨g,_⟩ := embed h many
  have bound := Nat.card_le_card_of_injective g g.injective
  rw [Nat.card_prod, input_card, Nat.card_fin, ← pow_add,
      Nat.card_fun, bool_card] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

omit [LinearOrder I] in
/-- At the resulting bit bound every vector occurs, and every input
has exactly the same number of histories. -/
theorem saturated [Finite C] (h : Exact V w H) {r : ℕ}
    (many : ∀ x, 2 ^ r ≤ Nat.card (H x)) (tight : Nat.card C = (∑ i, w i) + r) :
    (∀ x, Nat.card (H x) = 2 ^ r) ∧ (∀ a, ∃! x, a ∈ H x) := by
  obtain ⟨g,hg⟩ := embed h many
  have surj : Function.Surjective g := (g.injective.bijective_of_nat_card_le (by
    rw [Nat.card_prod, input_card, Nat.card_fin, ← pow_add, Nat.card_fun, bool_card, tight])).2
  constructor
  · intro x
    let f : Fin (2 ^ r) → H x := fun u ↦ ⟨g (x,u),hg x u⟩
    have onto : Function.Surjective f := by
      rintro ⟨a,ha⟩
      obtain ⟨⟨y,u⟩,he⟩ := surj a
      have hy : a ∈ H y := he ▸ hg y u
      have e := recover_input h hy ha
      subst y
      exact ⟨u,Subtype.ext he⟩
    exact le_antisymm ((Nat.card_le_card_of_surjective f onto).trans_eq (Nat.card_fin _)) (many x)
  · intro a
    obtain ⟨⟨x,u⟩,he⟩ := surj a
    have hx : a ∈ H x := he ▸ hg x u
    exact ⟨x,hx,fun _ hy ↦ recover_input h hy hx⟩

/-- One order shared by the graphs of all readers gives simultaneous
weighted lower bounds. Each set s i can omit eligible vertices. -/
theorem ordered_bounds [Finite C] (h : Exact V w H) (ord : Ordered V s)
    (pos : ∀ i, (s i).Nonempty) :
    (∑ i, (s i).card * w i) ≤ Nat.card C ∧
    ∀ x, 2 ^ ∑ i, ((s i).card - 1) * w i ≤ Nat.card (H x) := by
  have many (x) : 2 ^ ∑ i, ((s i).card - 1) * w i ≤ Nat.card (H x) := by
    obtain ⟨f,hf,readf⟩ := encode h ord pos x univ
    rw [← branch_count w pos]
    apply Nat.card_le_card_of_injective (fun u ↦ ⟨f u,hf u⟩)
    intro u v he
    have e : f u = f v := congrArg Subtype.val he
    exact funext fun j ↦ readf u v (fun _ _ _ _ ↦ congrFun e _) j (mem_univ _)
  refine ⟨?_,many⟩
  have bound := bits_of_histories h many
  rw [← sum_add_distrib] at bound
  refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) bound
  rw [← one_add_mul]
  have := card_pos.mpr (pos i)
  congr 1
  omega

/-- All available sites reaching each reader, pulled back to the
chosen slots. Repeated sites are allowed. -/
def pull {B : Type} (V : I → Set C) (g : B → C) (i : I) : Set B :=
  {b | g b ∈ V i}

omit [Fintype I] in
theorem Ordered.pull {B : Type} (ord : Ordered V s) (g : B → C) :
    Ordered (pull V g) s := fun i j hj ↦
  ⟨(ord i j hj).1, fun k hk b hb ↦ (ord i j hj).2 k hk (g b) hb⟩

/-- The readers of one site. -/
noncomputable def audience (V : I → Set C) (c : C) : Finset I := by
  classical
  exact univ.filter fun i ↦ c ∈ V i

omit [LinearOrder I] in
@[simp] theorem mem_audience {c : C} {i : I} : i ∈ audience V c ↔ c ∈ V i := by
  classical
  simp [audience]

variable {n : ℕ}

private theorem all_earlier (A : Finset (Fin n)) (skip : ∀ i ∈ A, i.val ≤ A.card)
    {j : Fin n} (miss : j ∉ A) (hj : j.val ≤ A.card) {k : Fin n} (hk : k < j) :
    k ∈ A := by
  have hn : A.card < n := by
    have le := card_le_card (show A ⊆ univ.erase j from fun i hi ↦
      mem_erase.mpr ⟨fun e ↦ miss (e ▸ hi), mem_univ _⟩)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at le
    omega
  let b : Fin n := ⟨A.card,hn⟩
  have hbj : j ≤ b := hj
  have eq : A = (Iic b).erase j := by
    apply eq_of_subset_of_card_le
    · exact fun i hi ↦ mem_erase.mpr ⟨fun e ↦ miss (e ▸ hi), mem_Iic.mpr (skip i hi)⟩
    · rw [card_erase_of_mem (mem_Iic.mpr hbj), Fin.card_Iic]
      exact le_rfl
  rw [eq]
  exact mem_erase.mpr ⟨hk.ne,mem_Iic.mpr (hk.le.trans hbj)⟩

/-- The weighted bounds when each audience fits in a prefix just
one larger than itself. Here d i is the size of a smallest audience
reaching i (or a lower bound on it) and the indices start at zero. -/
theorem skip_bounds {V : Fin n → Set C} {w d : Fin n → ℕ}
    (skip : ∀ c, ∀ i ∈ audience V c, i.val ≤ (audience V c).card)
    (hd : ∀ i, i.val ≤ d i ∧ 0 < d i ∧ d i < n)
    (small : ∀ i c, c ∈ V i → d i ≤ (audience V c).card)
    {B : Type} [Finite B] (g : B → C) {H : Input w → Set (B → Bool)}
    (h : Exact (pull V g) w H) :
    (∑ i, d i * w i) ≤ Nat.card B ∧
    ∀ x, 2 ^ ∑ i, (d i - 1) * w i ≤ Nat.card (H x) := by
  let s (i : Fin n) := (Iic (⟨d i,(hd i).2.2⟩ : Fin n)).erase i
  have size (i : Fin n) : (s i).card = d i := by
    have hi : i ≤ (⟨d i,(hd i).2.2⟩ : Fin n) := (hd i).1
    unfold s
    rw [card_erase_of_mem (mem_Iic.mpr hi), Fin.card_Iic]
    rfl
  have ord : Ordered V s := by
    intro i j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hj' : j ≤ (⟨d i,(hd i).2.2⟩ : Fin n) := mem_Iic.mp hj
    have le : j.val ≤ d i := hj'
    refine ⟨hne,fun k hk c hc ↦ or_iff_not_imp_left.mpr fun hm ↦ ?_⟩
    exact mem_audience.mp (all_earlier _ (skip c) (mt mem_audience.mp hm)
      (le.trans (small i c hc)) hk)
  have pos : ∀ i, (s i).Nonempty := fun i ↦ card_pos.mp ((size i).symm ▸ (hd i).2.1)
  simpa only [size] using ordered_bounds h (ord.pull g) pos

section Construction

variable {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]

private abbrev Slot (w : I → ℕ) (K : I → Type) := Σ i : I, K i × Fin (w i)

private def location (w : I → ℕ) (a : (i : I) → K i → C) (b : Slot w K) : C :=
  a b.1 b.2.1

private noncomputable def bit : Bool ≃ ZMod 2 :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_bool])

private def sums (x : Input w) (y : Slot w K → Bool) : Prop :=
  ∀ i b, ∑ r : K i, bit (y ⟨i,r,b⟩) = bit (x i b)

omit [LinearOrder I] [Fintype I] [∀ i, Nonempty (K i)] in
private theorem complete_shares (a : (i : I) → K i → C) (x : Input w)
    (y : Slot w K → Bool) (S : Set C)
    (fixed : ∀ i, (∀ r, a i r ∈ S) → ∀ b, ∑ r, bit (y ⟨i,r,b⟩) = bit (x i b)) :
    ∃ z, sums x z ∧ Agree (location w a ⁻¹' S) y z := by
  classical
  have ex (i : I) (b : Fin (w i)) : ∃ f : K i → ZMod 2,
      (∑ r, f r) = bit (x i b) ∧ ∀ r, a i r ∈ S → bit (y ⟨i,r,b⟩) = f r := by
    by_cases all : ∀ r, a i r ∈ S
    · exact ⟨_,fixed i all b,fun _ _ ↦ rfl⟩
    obtain ⟨r,hr⟩ := not_forall.mp all
    let d := bit (x i b) - ∑ k, bit (y ⟨i,k,b⟩)
    refine ⟨fun k ↦ bit (y ⟨i,k,b⟩) + if k = r then d else 0,?_,?_⟩
    · simp [sum_add_distrib,d]
    · intro k hk
      have ne : k ≠ r := fun e ↦ hr (e ▸ hk)
      simp [ne]
  choose f hf keep using ex
  refine ⟨fun p ↦ bit.symm (f p.1 p.2.2 p.2.1),?_,?_⟩
  · intro i b
    simpa using hf i b
  · rintro ⟨i,r,b⟩ hr
    exact (Equiv.eq_symm_apply bit).mpr (keep i b r hr)

omit [LinearOrder I] [Fintype I] in
private theorem shares_exact (w : I → ℕ) (a : (i : I) → K i → C)
    (heard : ∀ i r, a i r ∈ V i) (missed : ∀ i j, i ≠ j → ∃ r, a i r ∉ V j) :
    Exact (pull V (location w a)) w (fun x ↦ {y | sums x y}) := by
  constructor
  · intro x
    obtain ⟨z,hz,_⟩ := complete_shares a x (fun _ ↦ false) ∅ fun i h ↦
      (h (Classical.arbitrary _)).elim
    exact ⟨z,hz⟩
  intro j x y hy x'
  change sums x y at hy
  constructor
  · intro hj
    apply complete_shares a x' y (V j)
    intro i hall b
    have eq : i = j := by
      by_contra ne
      obtain ⟨r,hr⟩ := missed i j ne
      exact hr (hall r)
    subst i
    rw [← hj]
    exact hy j b
  · rintro ⟨z,hz,eq⟩
    change sums x' z at hz
    funext b
    apply bit.injective
    rw [← hy j b, ← hz j b]
    exact sum_congr rfl fun r _ ↦ congrArg bit (eq ⟨j,r,b⟩ (heard j r))

omit [LinearOrder I] in
/-- For every reader, choose a nonempty family of sites all heard by
that reader and missed at least once by each outsider. Use one share
per chosen site for each requested bit. -/
theorem share_code (w : I → ℕ) (a : (i : I) → K i → C)
    (heard : ∀ i r, a i r ∈ V i) (missed : ∀ i j, i ≠ j → ∃ r, a i r ∉ V j) :
    ∃ (B : Type) (_ : Finite B) (g : B → C) (H : Input w → Set (B → Bool)),
      Exact (pull V g) w H ∧ Nat.card B = ∑ i, Nat.card (K i) * w i := by
  refine ⟨Slot w K, inferInstance, location w a, _, shares_exact w a heard missed,?_⟩
  unfold Slot
  rw [Nat.card_sigma]
  exact sum_congr rfl fun _ _ ↦ by rw [Nat.card_prod, Nat.card_fin]

end Construction

omit [LinearOrder I] in
/-- Start with an audience of size d i for each i. Add a site missing
each fellow member in turn. -/
theorem menu_code (w : I → ℕ) (d : I → ℕ)
    (each : ∀ i, ∃ c ∈ V i, (audience V c).card = d i)
    (sep : ∀ i j, i ≠ j → ∃ c ∈ V i, c ∉ V j) :
    ∃ (B : Type) (_ : Finite B) (g : B → C) (H : Input w → Set (B → Bool)),
      Exact (pull V g) w H ∧ Nat.card B = ∑ i, d i * w i := by
  classical
  choose a ha size using each
  let K (i : I) := ↥(audience V (a i))
  have mem (i) : i ∈ audience V (a i) := mem_audience.mpr (ha i)
  let self (i) : K i := ⟨i,mem i⟩
  let _ : ∀ i, Fintype (K i) := fun i ↦ (audience V (a i)).fintypeCoeSort
  let _ : ∀ i, Nonempty (K i) := fun i ↦ ⟨self i⟩
  have ex (i) (r : K i) : ∃ c ∈ V i, (i = r.val → c = a i) ∧ (i ≠ r.val → c ∉ V r.val) := by
    by_cases e : i = r.val
    · exact ⟨a i,ha i,fun _ ↦ rfl,fun h ↦ (h e).elim⟩
    obtain ⟨c,hc,hm⟩ := sep i r.val e
    exact ⟨c,hc,fun h ↦ (e h).elim,fun _ ↦ hm⟩
  choose f hf hf' using ex
  have miss (i j) (hne : i ≠ j) : ∃ r, f i r ∉ V j := by
    by_cases e : j ∈ audience V (a i)
    · exact ⟨⟨j,e⟩,(hf' i ⟨j,e⟩).2 hne⟩
    refine ⟨self i,?_⟩
    rw [(hf' i (self i)).1 rfl]
    exact mt mem_audience.mpr e
  have sz (i) : Nat.card (K i) = d i := by
    unfold K
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, size]
  simpa only [sz] using share_code w f hf miss

/-- Both prices are exact, with one code attaining all equalities. -/
def Prices (V : I → Set C) (w : I → ℕ) (D R : ℕ) : Prop :=
  (∀ (B : Type) [Finite B] (g : B → C) (H : Input w → Set (B → Bool)),
    Exact (pull V g) w H → D ≤ Nat.card B ∧ ∀ x, 2 ^ R ≤ Nat.card (H x)) ∧
  ∃ (B : Type) (_ : Finite B) (g : B → C) (H : Input w → Set (B → Bool)),
    Exact (pull V g) w H ∧ Nat.card B = D ∧ ∀ x, Nat.card (H x) = 2 ^ R

/-- Exact bit and history costs for arbitrary feasible menus skipping
at most one reader. No finiteness assumption on the menu of sites. -/
theorem skip_prices {V : Fin n → Set C} (w d : Fin n → ℕ) (hn : 2 ≤ n)
    (skip : ∀ c, ∀ i ∈ audience V c, i.val ≤ (audience V c).card)
    (sep : ∀ i j, i ≠ j → ∃ c ∈ V i, c ∉ V j)
    (each : ∀ i, ∃ c ∈ V i, (audience V c).card = d i)
    (small : ∀ i c, c ∈ V i → d i ≤ (audience V c).card) :
    Prices V w (∑ i, d i * w i) (∑ i, (d i - 1) * w i) := by
  have hd (i : Fin n) : i.val ≤ d i ∧ 0 < d i ∧ d i < n := by
    obtain ⟨c,hc,he⟩ := each i
    have hi : i ∈ audience V c := mem_audience.mpr hc
    refine ⟨(skip c i hi).trans_eq he,(card_pos.mpr ⟨i,hi⟩).trans_eq he,?_⟩
    have ex : ∃ j : Fin n, i ≠ j := by
      by_cases h : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun e ↦ by have := congrArg Fin.val e; simp [h] at this⟩
      · exact ⟨⟨0,by omega⟩,fun e ↦ h (congrArg Fin.val e)⟩
    obtain ⟨j,ne⟩ := ex
    obtain ⟨a,ha,hm⟩ := sep i j ne
    have sub : audience V a ⊂ univ :=
      ⟨subset_univ _,fun h ↦ hm (mem_audience.mp (h (mem_univ j)))⟩
    exact (small i a ha).trans_lt (by simpa using card_lt_card sub)
  refine ⟨fun _ _ g _ h ↦ skip_bounds skip hd small g h,?_⟩
  obtain ⟨B,hB,g,H,h,eq⟩ := menu_code w d each sep
  refine ⟨B,hB,g,H,h,eq,?_⟩
  apply (saturated h (skip_bounds skip hd small g h).2 ?_).1
  rw [eq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← one_add_mul]
  have := (hd i).2.1
  congr 1
  omega

end PhysicalMemory.Knowledge.Delivery
