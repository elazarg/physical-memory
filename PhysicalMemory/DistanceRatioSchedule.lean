module

public import PhysicalMemory.FourPoint

/-!
# Timing the rational comparison

Each slot of A starts with an incoming operation and ends with an outgoing
one. A message trip goes forward by q slots, and a link trip goes backward
by p slots. This works even when p and q have a common factor.
-/

@[expose] public section

namespace PhysicalMemory.DistanceRatio

/-- At each thread the incoming operation (false) precedes the outgoing
operation (true), and the slots run in increasing order. -/
def Ordered {n : ℕ} (a : Fin n → Bool → ℝ) : Prop :=
  ∀ i j k l, i < j ∨ (i = j ∧ k < l) → a i k < a j l

/-- Choose a slot length δ strictly between the two scaled round trips.
Leave room for three small local gaps ε. -/
private theorem spacing {R S : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 ≤ R) (h : (p : ℝ) * R < (q : ℝ) * S) :
    ∃ δ ε : ℝ, 0 < ε ∧ ε < δ ∧ R + 2*ε < q*δ ∧ p*δ + 3*ε < S := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have gap : R / q < S / p := (div_lt_div_iff₀ hq' hp').2 (by linarith)
  obtain ⟨δ, hR, hS⟩ := exists_between gap
  have hδ := (div_nonneg hr hq'.le).trans_lt hR
  rw [div_lt_iff₀ hq'] at hR
  rw [lt_div_iff₀ hp'] at hS
  have room : 0 < min δ (min ((q*δ-R)/2) ((S-p*δ)/3)) :=
    lt_min hδ (lt_min (by linarith) (by linarith))
  obtain ⟨ε, he, he'⟩ := exists_between room
  simp only [lt_min_iff] at he'
  exact ⟨δ, ε, he, he'.1, by linarith only [he'.2.1], by linarith only [he'.2.2]⟩

private noncomputable def slots (n : ℕ) (δ ε offset : ℝ) (i : Fin n) (k : Bool) : ℝ :=
  i.val * δ + offset + if k then ε else 0

private theorem slots_ordered (n : ℕ) {δ ε : ℝ} (he : 0 < ε) (hd : ε < δ) (offset : ℝ) :
    Ordered (slots n δ ε offset) := by
  rintro i j k l (h | ⟨rfl, h⟩)
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp h)
    have hi := mul_le_mul_of_nonneg_right h' (he.trans hd).le
    cases k <;> cases l <;> simp only [slots, Bool.false_eq_true, ↓reduceIte] <;>
      linarith only [hi, hd, he]
  · cases k <;> cases l <;> first | exact absurd h (by decide) | simp [slots, he]

/-- Both threads can perform their final reads on a common clock sequence
later than all their slots and the return of both signals. -/
private theorem late {n q : ℕ} (a : Fin n → Bool → ℝ) (c : Fin q → Bool → ℝ)
    (u v : Fin q → ℝ) :
    ∃ z : Fin q → ℝ, StrictMono z ∧ (∀ i j k, a i k < z j) ∧ (∀ i j k, c i k < z j) ∧
      (∀ j, u j ≤ z j) ∧ (∀ j, v j ≤ z j) := by
  obtain ⟨N, hN⟩ := (((Set.finite_range (Function.uncurry a)).union
    (Set.finite_range (Function.uncurry c))).union
    ((Set.finite_range u).union (Set.finite_range v))).bddAbove
  let z : Fin q → ℝ := fun j => N + 1 + j.val
  have hz (j : Fin q) : N < z j := by unfold z; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  refine ⟨z, fun i j h => add_lt_add_right (Nat.cast_lt.mpr (Fin.lt_def.mp h)) _,
    fun i j k => ?_, fun i j k => ?_, fun j => ?_, fun j => ?_⟩
  · exact lt_of_le_of_lt (hN (.inl (.inl ⟨(i,k), rfl⟩))) (hz j)
  · exact lt_of_le_of_lt (hN (.inl (.inr ⟨(i,k), rfl⟩))) (hz j)
  · exact le_trans (hN (.inr (.inl ⟨j, rfl⟩))) (hz j).le
  · exact le_trans (hN (.inr (.inr ⟨j, rfl⟩))) (hz j).le

/-- Times for A, B, C and the final reads. The first two comparisons give
message visibility. The next two give strict landing order at A and C. -/
theorem schedule {X : Type} (D : Delays X) (A B C : X) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A)) :
    ∃ (a : Fin (p+q) → Bool → ℝ) (b : Fin p → Bool → ℝ) (c : Fin q → Bool → ℝ) (z : Fin q → ℝ),
      Ordered a ∧ Ordered b ∧ Ordered c ∧ StrictMono z ∧
      (∀ i j k, a i k < z j) ∧ (∀ i j k, c i k < z j) ∧
      (∀ i : Fin p, a (Fin.castAdd q i) true + D A B ≤ b i false) ∧
      (∀ i : Fin p, b i true + D B A ≤ a (Fin.cast (Nat.add_comm q p) (Fin.natAdd q i)) false) ∧
      (∀ j : Fin q, a (Fin.natAdd p j) true < c j false + D C A) ∧
      (∀ j : Fin q, c j true < a (Fin.cast (Nat.add_comm q p) (Fin.castAdd p j)) false + D A C) ∧
      (∀ j, c j false + D C A ≤ z j) ∧
      (∀ j : Fin q, a (Fin.cast (Nat.add_comm q p) (Fin.castAdd p j)) false + D A C ≤ z j) := by
  obtain ⟨δ, ε, he, hd, hm, hl⟩ := spacing hp hq (D.round A B) h
  let a := slots (p+q) δ ε 0
  let b := slots p δ ε (ε + D A B)
  let c := slots q δ ε (p*δ + 2*ε - D C A)
  obtain ⟨z, hz, ha, hc, hu, hv⟩ := late a c (fun j => c j false + D C A)
    (fun j => a (Fin.cast (Nat.add_comm q p) (Fin.castAdd p j)) false + D A C)
  refine ⟨a, b, c, z, slots_ordered _ he hd _, slots_ordered _ he hd _, slots_ordered _ he hd _,
    hz, ha, hc, ?_, ?_, ?_, ?_, hu, hv⟩
  all_goals
    intro i
    simp only [a, b, c, slots, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add,
      Bool.false_eq_true, ↓reduceIte]
    linarith only [he, hm, hl]

end PhysicalMemory.DistanceRatio
