module

public import PhysicalMemory.Knowledge
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

/-!
# Several senders in one round

Every vertex outputs one word. Coins live on pairs of vertices and are
visible only at the two ends of an allowed edge. Loops give private coins.
A reader sees a fixed subset of the words and its prior information.
See `notes/SENDERS.md`. Claims here concern possibilities, not probabilities.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge.Network

open Relation

variable {C H I R W : Type} (G : C → C → Prop) (A : C → Setoid H)
  (V : I → Set C) (B E : I → Setoid H)

def Adj (x y : C) : Prop := x = y ∨ G x y ∨ G y x

def SameCoins (c : C) (r s : C → C → R) : Prop :=
  ∀ u v, Adj G u v → c = u ∨ c = v → r u v = s u v

/-- One finite independent coin at each ordered pair. An unused or absent
edge has no effect. Different pairs can be set independently. -/
def Local (send : H → (C → C → R) → C → W) : Prop :=
  ∀ c h k r s, (A c).r h k → SameCoins G c r s → send h r c = send k s c

/-- Readers see only the designated words and their own prior data. -/
def Realizes : Prop :=
  ∃ (R W : Type), Finite R ∧ Nonempty R ∧ Finite W ∧
    ∃ send : H → (C → C → R) → C → W, Local G A send ∧
      ∀ i h k r, (E i).r h k ↔ (B i).r h k ∧ ∃ s, Agree (V i) (send h r) (send k s)

def Linked (U : Set C) : C → C → Prop :=
  EqvGen fun x y => x ∈ U ∧ y ∈ U ∧ Adj G x y

/-- Used at a vertex of U. All paths must stay inside U. -/
def Block (U : Set C) (c : C) : Set C := {d | Linked G U c d}

/-- A component can transmit only a function of its joint inputs that
all observers of the whole component are allowed to know. -/
def Joint (D : Set C) : H → H → Prop :=
  EqvGen fun h k => (∀ c ∈ D, (A c).r h k) ∨ ∃ i, D ⊆ V i ∧ (E i).r h k

/-- The intersection test, using one component per visible vertex.
A repetition in the intersection is harmless. -/
def Criterion : Prop :=
  ∀ i h k, (E i).r h k ↔ (B i).r h k ∧
    ∀ c ∈ V i, Joint A V E (Block G (V i) c) h k

variable {G A V B E}

private theorem linked_mem {U : Set C} {x y : C} (p : Linked G U x y) :
    x ∈ U ↔ y ∈ U := by
  induction p with
  | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ig => exact ih.trans ig

private theorem block_sub {U : Set C} {c : C} (hc : c ∈ U) :
    Block G U c ⊆ U :=
  fun _ hd => (linked_mem hd).mp hc

private theorem same_block {U : Set C} {x y : C} (p : Linked G U x y) :
    Block G U x = Block G U y := by
  ext z
  exact ⟨fun h => EqvGen.trans _ _ _ (EqvGen.symm _ _ p) h, fun h => EqvGen.trans _ _ _ p h⟩

/-- To copy a record on U one may choose coins separately on every component.
An edge with both ends in U gets the same choice at both ends. -/
private theorem glue {send : H → (C → C → R) → C → W} (hs : Local G A send)
    (U : Set C) (h k : H) (r : C → C → R)
    (hp : ∀ c ∈ U, ∃ s, Agree (Block G U c) (send h r) (send k s)) :
    ∃ s, Agree U (send h r) (send k s) := by
  classical
  have ex (D : Set C) : ∃ s, (∃ c ∈ U, D = Block G U c) → Agree D (send h r) (send k s) := by
    by_cases hD : ∃ c ∈ U, D = Block G U c
    · obtain ⟨c, hc, rfl⟩ := hD
      obtain ⟨s, hs'⟩ := hp c hc
      exact ⟨s, fun _ => hs'⟩
    · exact ⟨r, fun he => (hD he).elim⟩
  choose f hf using ex
  refine ⟨fun u v => f (Block G U (if u ∈ U then u else v)) u v, fun c hc => ?_⟩
  refine (hf _ ⟨c, hc, rfl⟩ c (EqvGen.refl _)).trans
    (hs c k k _ _ ((A c).iseqv.refl _) ?_)
  intro u v huv he
  rcases he with rfl | rfl
  · simp [hc]
  · by_cases hu : u ∈ U
    · have e : Block G U u = Block G U c := same_block (.rel _ _ ⟨hu, hc, huv⟩)
      simp [hu, e]
    · simp [hu]

theorem necessary (hr : Realizes G A V B E) : Criterion G A V B E := by
  obtain ⟨R, W, _, ⟨r₀⟩, _, send, hs, he⟩ := hr
  let r : C → C → R := fun _ _ => r₀
  have transfer (D : Set C) (h k : H) (p : Joint A V E D h k) :
      ∀ w : C → W, (∃ s, Agree D w (send h s)) ↔ (∃ s, Agree D w (send k s)) := by
    induction p with
    | rel h k p =>
      have copy (a b : H) (hab : (∀ c ∈ D, (A c).r a b) ∨ ∃ i, D ⊆ V i ∧ (E i).r a b)
          (w : C → W) (hw : ∃ s, Agree D w (send a s)) : ∃ s, Agree D w (send b s) := by
        obtain ⟨s, hs'⟩ := hw
        rcases hab with ha | ⟨i, hsub, hi⟩
        · exact ⟨s, fun c hc => (hs' c hc).trans
            (hs c a b s s (ha c hc) (fun _ _ _ _ => rfl))⟩
        · obtain ⟨t, ht⟩ := ((he i a b s).mp hi).2
          exact ⟨t, fun c hc => (hs' c hc).trans (ht c (hsub hc))⟩
      intro w
      refine ⟨copy _ _ p w, copy _ _ ?_ w⟩
      rcases p with ha | ⟨i, hsub, hi⟩
      · exact .inl fun c hc => (A c).iseqv.symm (ha c hc)
      · exact .inr ⟨i, hsub, (E i).iseqv.symm hi⟩
    | refl => exact fun _ => Iff.rfl
    | symm _ _ _ ih => exact fun w => (ih w).symm
    | trans _ _ _ _ _ ih ig => exact fun w => (ih w).trans (ig w)
  intro i h k
  constructor
  · intro hik
    exact ⟨((he i h k r).mp hik).1,
      fun _ hc => .rel _ _ (.inr ⟨i, block_sub hc, hik⟩)⟩
  · rintro ⟨hb, hp⟩
    refine (he i h k r).mpr ⟨hb, glue hs _ _ _ _ ?_⟩
    intro c hc
    exact (transfer _ h k (hp c hc) (send h r)).mp ⟨r, fun _ _ => rfl⟩

/-! ## Connecting two products

A segment of the product has two extra local inputs, its boundary
permutations. To concatenate segments, replace the two adjoining inputs
by one fresh pad shared by their owners.
-/

private abbrev K := Equiv.Perm (Fin 5)

private def Encodes (G : C → C → Prop) (A : C → Setoid H) (a b : C) (D : Set C)
    (f : H → K) : Prop :=
  ∃ (R W : Type), Finite R ∧ Nonempty R ∧ Finite W ∧
    ∃ send : H → (C → C → R) → K → K → C → W,
      (∀ c h k r s u u' v v', (A c).r h k → SameCoins G c r s →
        (c = a → u = u') → (c = b → v = v') →
        send h r u v c = send k s u' v' c) ∧
      ∀ S h k r u u' v v',
        (∃ s, Agree S (send h r u v) (send k s u' v')) ↔
          (D ⊆ S → u⁻¹ * f h * v = u'⁻¹ * f k * v')

private theorem one_factor (a : C) (f : H → K)
    (hf : ∀ h k, (A a).r h k → f h = f k) :
    Encodes G A a a {a} f := by
  classical
  refine ⟨Unit, K, inferInstance, inferInstance, inferInstance,
    fun h _ u v c => if c = a then u⁻¹ * f h * v else 1, ?_, ?_⟩
  · intro c h k r s u u' v v' ha _ hu hv
    by_cases hc : c = a
    · subst c
      simp [hu rfl, hv rfl, hf h k ha]
    · simp [hc]
  · intro S h k r u u' v v'
    constructor
    · rintro ⟨s, hs⟩ hS
      simpa using hs a (hS rfl)
    · intro hS
      refine ⟨r, fun c hc => ?_⟩
      by_cases e : c = a
      · subst c
        simp [hS (Set.singleton_subset_iff.mpr hc)]
      · simp [e]

private theorem pad (P Q : Prop) (x y x' y' m : K) :
    (∃ n, (P → x*m = x'*n) ∧ (Q → m⁻¹*y = n⁻¹*y')) ↔
      (P → Q → x*y = x'*y') := by
  constructor
  · rintro ⟨n, h, k⟩ hp hq
    simpa [mul_assoc] using congrArg₂ (· * ·) (h hp) (k hq)
  · intro h
    by_cases hp : P
    · refine ⟨x'⁻¹ * (x*m), fun _ => by simp, fun hq => ?_⟩
      apply mul_left_cancel (a := x*m)
      calc
        x*m * (m⁻¹*y) = x'*y' := by simpa [mul_assoc] using h hp hq
        _ = x*m * ((x'⁻¹ * (x*m))⁻¹ * y') := by
          rw [← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_inv]
    · exact ⟨y' * (m⁻¹*y)⁻¹, fun hp' => (hp hp').elim, fun _ => by simp [mul_assoc]⟩

private theorem Encodes.append {a b c d : C} {D F : Set C} {f g : H → K}
    (p : Encodes G A a b D f) (q : Encodes G A c d F g) (e : Adj G b c) :
    Encodes G A a d (D ∪ F) (fun h => f h * g h) := by
  obtain ⟨R, W, _, _, _, s, ls, ps⟩ := p
  obtain ⟨R', W', _, _, _, t, lt, pt⟩ := q
  let pair (h : H) (r : C → C → R × R' × K) (u v : K) (i : C) :=
    (s h (fun x y => (r x y).1) u (r b c).2.2 i,
     t h (fun x y => (r x y).2.1) (r b c).2.2 v i)
  refine ⟨R × R' × K, W × W', inferInstance, inferInstance, inferInstance, pair, ?_, ?_⟩
  · intro i h k r r' u u' v v' ha hr hu hv
    apply Prod.ext
    · exact ls i h k _ _ _ _ _ _ ha
        (fun x y hx hy => congrArg Prod.fst (hr x y hx hy)) hu
        (fun he => congrArg (fun z => z.2.2) (hr b c e (.inl he)))
    · exact lt i h k _ _ _ _ _ _ ha
        (fun x y hx hy => congrArg (fun z => z.2.1) (hr x y hx hy))
        (fun he => congrArg (fun z => z.2.2) (hr b c e (.inr he))) hv
  · intro S h k r u u' v v'
    let m := (r b c).2.2
    let x := u⁻¹ * f h
    let x' := u'⁻¹ * f k
    let y := g h * v
    let y' := g k * v'
    have pp := pad (D ⊆ S) (F ⊆ S) x y x' y' m
    rw [Set.union_subset_iff, and_imp]
    have eq : u⁻¹ * (f h * g h) * v = u'⁻¹ * (f k * g k) * v' ↔ x*y = x'*y' := by
      simp [x, y, x', y', mul_assoc]
    rw [eq, ← pp]
    constructor
    · rintro ⟨r', hr⟩
      refine ⟨(r' b c).2.2, ?_, ?_⟩
      · exact (ps S h k (fun x y => (r x y).1) u u' m _).mp
          ⟨fun x y => (r' x y).1, fun i hi => congrArg Prod.fst (hr i hi)⟩
      · have ht := (pt S h k (fun x y => (r x y).2.1) m (r' b c).2.2 v v').mp
          ⟨fun x y => (r' x y).2.1, fun i hi => congrArg Prod.snd (hr i hi)⟩
        simpa only [y, y', mul_assoc] using ht
    · rintro ⟨n, hs, ht⟩
      obtain ⟨r₁, hr₁⟩ := (ps S h k (fun x y => (r x y).1) u u' m n).mpr hs
      obtain ⟨r₂, hr₂⟩ := (pt S h k (fun x y => (r x y).2.1) m n v v').mpr
        (by simpa only [y, y', mul_assoc] using ht)
      exact ⟨fun x y => (r₁ x y, r₂ x y, n), fun i hi => Prod.ext (hr₁ i hi) (hr₂ i hi)⟩

/-! ## Walking through one induced component -/

private theorem Encodes.join {a b c : C} {D F : Set C}
    (p : Encodes G A a b D (fun _ => 1)) (q : Encodes G A b c F (fun _ => 1)) :
    Encodes G A a c (D ∪ F) (fun _ => 1) := by
  simpa only [one_mul] using p.append q (.inl rfl)

private theorem path (A : C → Setoid H) {U : Set C} {x y a : C} (p : Linked G U x y)
    (hx : x ∈ Block G U a) :
    ∃ S ⊆ Block G U a, x ∈ S ∧ y ∈ S ∧
      Encodes G A x y S (fun _ => 1) ∧ Encodes G A y x S (fun _ => 1) := by
  have single (b : C) : Encodes G A b b {b} (fun _ => 1) :=
    one_factor _ _ fun _ _ _ => rfl
  induction p with
  | rel x y e =>
    have hy : y ∈ Block G U a := EqvGen.trans _ _ _ hx (.rel _ _ e)
    have he : Adj G y x := by
      rcases e.2.2 with he | he | he
      · exact .inl he.symm
      · exact .inr (.inr he)
      · exact .inr (.inl he)
    refine ⟨{x} ∪ {y}, Set.union_subset (Set.singleton_subset_iff.mpr hx)
      (Set.singleton_subset_iff.mpr hy), .inl rfl, .inr rfl, ?_, ?_⟩
    · simpa only [one_mul] using (single x).append (single y) e.2.2
    · rw [Set.union_comm]
      simpa only [one_mul] using (single y).append (single x) he
  | refl x => exact ⟨{x}, Set.singleton_subset_iff.mpr hx, rfl, rfl, single x, single x⟩
  | symm x y h ih =>
    obtain ⟨S, hs, hx', hy, p, q⟩ := ih (EqvGen.trans _ _ _ hx (EqvGen.symm _ _ h))
    exact ⟨S, hs, hy, hx', q, p⟩
  | trans x y z h _ ih ig =>
    obtain ⟨S, hs, hx', _, p, p'⟩ := ih hx
    obtain ⟨T, ht, _, hz, q, q'⟩ := ig (EqvGen.trans _ _ _ hx h)
    refine ⟨S ∪ T, Set.union_subset hs ht, .inl hx', .inr hz, p.join q, ?_⟩
    rw [Set.union_comm]
    exact q'.join p'

private theorem visit [Finite C] (G : C → C → Prop) (A : C → Setoid H) (U : Set C) (a : C) :
    Encodes G A a a (Block G U a) (fun _ => 1) := by
  classical
  have go (T : Finset C) (h : (T : Set C) ⊆ Block G U a) :
      ∃ S ⊆ Block G U a, (T : Set C) ⊆ S ∧ Encodes G A a a S (fun _ => 1) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨{a}, Set.singleton_subset_iff.mpr (EqvGen.refl _),
        by simp, one_factor _ _ fun _ _ _ => rfl⟩
    | @insert c T _ ih =>
      rw [Finset.coe_insert] at h ⊢
      obtain ⟨hc, ht⟩ := Set.insert_subset_iff.mp h
      obtain ⟨S, hs, ht', p⟩ := ih ht
      obtain ⟨D, hd, _, hc', q, q'⟩ := path A hc (a := a) (EqvGen.refl _)
      have v := q.join q'
      rw [Set.union_self] at v
      exact ⟨S ∪ D, Set.union_subset hs hd, Set.insert_subset_iff.mpr
        ⟨.inr hc', fun _ hx => .inl (ht' hx)⟩, p.join v⟩
  obtain ⟨S, hs, ht, p⟩ := go (Set.toFinite (Block G U a)).toFinset (by simp)
  rw [Set.Finite.coe_toFinset] at ht
  rwa [Set.Subset.antisymm hs ht] at p

private theorem local_factor [Finite C] {U : Set C} {a c : C} (hc : c ∈ Block G U a)
    (f : H → K) (hf : ∀ h k, (A c).r h k → f h = f k) :
    Encodes G A a a (Block G U a) f := by
  obtain ⟨D, hd, _, hc', p, q⟩ := path A hc (a := a) (EqvGen.refl _)
  have h := (((visit G A U a).join p).append (one_factor c f hf) (.inl rfl)).append q (.inl rfl)
  simpa only [Set.union_eq_self_of_subset_right hd,
    Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hc), one_mul, mul_one] using h

/-! ## Boolean functions of the joint inputs

Conjugate the output three-cycle to two other three-cycles. Their
commutator is the original three-cycle. This implements conjunction.
-/

private def mark : K := Equiv.swap 0 3 * Equiv.swap 0 1
private def left : K := Equiv.swap 2 3
private def right : K := Equiv.swap 1 4 * Equiv.swap 1 3

private theorem mark_ne : mark ≠ 1 := by
  intro h
  have e := Equiv.congr_fun h 0
  exact (by decide : mark 0 ≠ (1 : K) 0) e

private theorem marked :
    let u := left * mark * left⁻¹
    let v := right * mark * right⁻¹
    u * v * u⁻¹ * v⁻¹ = mark := by
  apply Equiv.ext
  decide

private noncomputable def bit (p : Prop) : K := by
  classical
  exact if p then mark else 1

private theorem bit_eq (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq, mark_ne, Ne.symm mark_ne]

variable {U : Set C} {a : C} {p q : H → Prop}

private theorem Encodes.mul {D : Set C} {f g : H → K} (hf : Encodes G A a a D f)
    (hg : Encodes G A a a D g) : Encodes G A a a D (fun h => f h * g h) := by
  simpa only [Set.union_self] using hf.append hg (.inl rfl)

private theorem Encodes.inv {D : Set C} {f : H → K} (hf : Encodes G A a a D f) :
    Encodes G A a a D (fun h => (f h)⁻¹) := by
  obtain ⟨R, W, hr, hn, hw, s, hl, he⟩ := hf
  refine ⟨R, W, hr, hn, hw, fun h r u v => s h r v u,
    fun c h k r t u u' v v' ha hcoin hu hv => hl c h k r t v v' u u' ha hcoin hv hu, ?_⟩
  intro S h k r u u' v v'
  rw [he, ← inv_inj (a := u⁻¹ * (f h)⁻¹ * v) (b := u'⁻¹ * (f k)⁻¹ * v')]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

variable [Finite C]

private theorem constant (u : K) :
    Encodes G A a a (Block G U a) (fun _ => u) :=
  local_factor (c := a) (EqvGen.refl _) _ fun _ _ _ => rfl

private def Reports (G : C → C → Prop) (A : C → Setoid H) (U : Set C) (a : C)
    (p : H → Prop) : Prop :=
  Encodes G A a a (Block G U a) (fun h => bit (p h))

private theorem Reports.neg (hp : Reports G A U a p) : Reports G A U a (fun h => ¬ p h) := by
  unfold Reports at *
  convert (constant mark).mul hp.inv using 1
  funext h
  by_cases hh : p h <;> simp [bit, hh]

private theorem Reports.and (hp : Reports G A U a p) (hq : Reports G A U a q) :
    Reports G A U a (fun h => p h ∧ q h) := by
  unfold Reports at *
  have u := ((constant left).mul hp).mul (constant left⁻¹)
  have v := ((constant right).mul hq).mul (constant right⁻¹)
  convert ((u.mul v).mul u.inv).mul v.inv using 1
  funext h
  by_cases hh : p h <;> by_cases hk : q h
  · simpa only [bit, ite_eq_left hh, ite_eq_left hk, ite_eq_left (And.intro hh hk)] using marked.symm
  all_goals simp [bit, hh, hk]

private theorem reports_all {J : Type} (S : Finset J) (P : J → H → Prop)
    (hs : ∀ j ∈ S, Reports G A U a (P j)) :
    Reports G A U a (fun h => ∀ j ∈ S, P j h) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Reports, bit, ite_true]
    exact constant _
  | @insert j T _ ih =>
    simp only [Finset.forall_mem_insert] at hs ⊢
    exact hs.1.and (ih hs.2)

private theorem arbitrary_bit [Finite H]
    (hp : ∀ h k, (∀ c ∈ Block G U a, (A c).r h k) → p h → p k) :
    Reports G A U a p := by
  classical
  let D := Block G U a
  have test (k : H) : Reports G A U a (fun h => ∀ c ∈ D, (A c).r h k) := by
    have ex := reports_all (G := G) (A := A) (U := U) (a := a)
      (Set.toFinite D).toFinset (fun c h => (A c).r h k)
    simp only [Set.Finite.mem_toFinset] at ex
    apply ex
    intro c hc
    apply local_factor hc
    intro h l he
    exact (bit_eq _ _).mpr ⟨(A c).iseqv.trans ((A c).iseqv.symm he), (A c).iseqv.trans he⟩
  let T := {k | ¬ p k}
  have f := reports_all (Set.toFinite T).toFinset _ (fun k _ => (test k).neg)
  simp only [Set.Finite.mem_toFinset, T, Set.mem_ofPred_eq] at f
  convert f using 1
  funext h
  apply propext
  constructor
  · intro hh k hk he
    exact hk (hp h k he hh)
  · intro hn
    by_contra he
    exact hn h he (fun c _ => (A c).iseqv.refl _)

/-! ## All requests at once -/

variable [Finite H]

private theorem field (G : C → C → Prop) (A : C → Setoid H) (V : I → Set C)
    (E : I → Setoid H) (U : Set C) (a : C) (z : H) :
    ∃ (R W : Type), Finite R ∧ Nonempty R ∧ Finite W ∧
      ∃ s : H → (C → C → R) → C → W, Local G A s ∧
        ∀ S h k r, (∃ t, Agree S (s h r) (s k t)) ↔
          (Block G U a ⊆ S → (Joint A V E (Block G U a) h z ↔ Joint A V E (Block G U a) k z)) := by
  have test : Reports G A U a (fun h => Joint A V E (Block G U a) h z) :=
    arbitrary_bit fun _ _ ha he => EqvGen.trans _ _ _ (EqvGen.symm _ _ (.rel _ _ (.inl ha))) he
  obtain ⟨R, W, hr, hn, hw, s, hs, he⟩ := test
  refine ⟨R, W, hr, hn, hw, fun h r => s h r 1 1,
    fun c h k r t ha ht => hs c h k r t 1 1 1 1 ha ht (fun _ => rfl) (fun _ => rfl), ?_⟩
  intro S h k r
  simpa only [inv_one, one_mul, mul_one, bit_eq] using he S h k r 1 1 1 1

theorem sufficient [Finite I] (hc : Criterion G A V B E) : Realizes G A V B E := by
  classical
  -- A separate field for each observer, vertex and possible input.
  -- Duplicates and vertices outside the designated view are harmless.
  let J := I × C × H
  let D (j : J) := Block G (V j.1) j.2.1
  choose R W hr hn hw s hs he using fun j : J => field G A V E (V j.1) j.2.1 j.2.2
  let := hr
  let := hn
  let := hw
  let send (h : H) (r : C → C → (∀ j, R j)) (c : C) (j : J) :=
    s j h (fun x y => r x y j) c
  refine ⟨∀ j, R j, ∀ j, W j, inferInstance, inferInstance, inferInstance, send, ?_, ?_⟩
  · intro c h k r t ha hrt
    exact funext fun j => hs j c h k _ _ ha (fun x y hx hy => congrFun (hrt x y hx hy) j)
  · intro i h k r
    constructor
    · intro hk
      refine ⟨((hc i h k).mp hk).1, ?_⟩
      have ex (j : J) : ∃ t, Agree (V i) (s j h (fun x y => r x y j)) (s j k t) := by
        apply (he j _ _ _ _).mpr
        intro hD
        have step : Joint A V E (D j) h k := .rel _ _ (.inr ⟨i, hD, hk⟩)
        exact ⟨fun hz => .trans _ _ _ (.symm _ _ step) hz, fun hz => .trans _ _ _ step hz⟩
      choose t ht using ex
      exact ⟨fun x y j => t j x y, fun c hv => funext fun j => ht j c hv⟩
    · rintro ⟨hb, t, ht⟩
      refine (hc i h k).mpr ⟨hb, fun c hv => ?_⟩
      let j : J := (i, c, k)
      have eq := (he j (V i) h k (fun x y => r x y j)).mp
        ⟨fun x y => t x y j, fun b hu => congrFun (ht b hu) j⟩ (block_sub hv)
      exact eq.mpr (.refl _)

/-- Arbitrary finite classical messages in one round with independent edge coins.
The test uses connected components after deleting the unobserved vertices. -/
theorem realizes_iff [Finite I] : Realizes G A V B E ↔ Criterion G A V B E :=
  ⟨necessary, sufficient⟩

end PhysicalMemory.Knowledge.Network
