module

public import PhysicalMemory.DistanceRatioSchedule

/-!
# Timing comparisons with disjoint thread pairs

The message trips move forward along A and B. The link trips traverse C
and F in reverse slot order. A message from A fixes the final slot of C,
leaving just one strict inequality for the link back to A.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

open DistanceRatio

/-- Each message trip costs two local waits. Reserve four gaps per link
trip for the two waits and the two strict landing inequalities. -/
private theorem spacing {R S : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 ≤ R) (h : (p : ℝ)*R < (q : ℝ)*S) :
    ∃ ε : ℝ, 0 < ε ∧ ε < R+2*ε ∧ ε < S-4*ε ∧ p*(R+2*ε)+2*ε < q*(S-4*ε) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < S := pos_of_mul_pos_right ((mul_nonneg hp'.le hr).trans_lt h) hq'.le
  have den : (0 : ℝ) < 2*p+4*q+2 := by linarith only [hp', hq']
  have room : 0 < min (S/5) ((q*S-p*R)/(2*p+4*q+2)) :=
    lt_min (by linarith) (div_pos (sub_pos.mpr h) den)
  obtain ⟨ε, he, he'⟩ := exists_between room
  rw [lt_min_iff, lt_div_iff₀ den] at he'
  exact ⟨ε, he, by linarith only [he, hr], by linarith only [he'.1], by linarith only [he'.2]⟩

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

/-- The final reads of C and F can all wait until the earlier operations
have issued and both signals per trip and the bridge signal have arrived. -/
private theorem late {q : ℕ} (c : Fin (q+1) → Bool → ℝ) (f : Fin q → Bool → ℝ)
    (u v : Fin q → ℝ) (w : ℝ) :
    ∃ z : Fin (q+1) → ℝ, StrictMono z ∧ (∀ i j k, c i k < z j) ∧ (∀ i j k, f i k < z j) ∧
      (∀ j, u j ≤ z j.castSucc) ∧ (∀ j, v j ≤ z j.castSucc) ∧ w ≤ z (Fin.last q) := by
  obtain ⟨N, hN⟩ := (((Set.finite_range (Function.uncurry c)).union
    (Set.finite_range (Function.uncurry f))).union
    ((Set.finite_range u).union (Set.finite_range v))).bddAbove
  let z : Fin (q+1) → ℝ := fun j => max N w + 1 + j.val
  have hz (j : Fin (q+1)) : max N w < z j := by unfold z; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have h (j) := lt_of_le_of_lt (le_max_left N w) (hz j)
  refine ⟨z, fun i j h => add_lt_add_right (Nat.cast_lt.mpr (Fin.lt_def.mp h)) _,
    fun i j k => ?_, fun i j k => ?_, fun j => ?_, fun j => ?_, (le_max_right N w).trans (hz _).le⟩
  · exact lt_of_le_of_lt (hN (.inl (.inl ⟨(i,k), rfl⟩))) (h j)
  · exact lt_of_le_of_lt (hN (.inl (.inr ⟨(i,k), rfl⟩))) (h j)
  · exact le_trans (hN (.inr (.inl ⟨j, rfl⟩))) (h j.castSucc).le
  · exact le_trans (hN (.inr (.inr ⟨j, rfl⟩))) (h j.castSucc).le

/-- The two local visits on a trip are assigned separate slots. The sequence z is used
for the final reads that report the landing orders. -/
theorem schedule {X : Type} (D : Delays X) (A B C F : X) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D C F + D F C)) :
    ∃ (a : Fin (p+1) → Bool → ℝ) (b : Fin p → Bool → ℝ) (c : Fin (q+1) → Bool → ℝ)
      (f : Fin q → Bool → ℝ) (z : Fin (q+1) → ℝ),
      Ordered a ∧ Ordered b ∧ Ordered c ∧ Ordered f ∧ StrictMono z ∧
      (∀ i j k, c i k < z j) ∧ (∀ i j k, f i k < z j) ∧
      (∀ i : Fin p, a i.castSucc true + D A B ≤ b i false) ∧
      (∀ i : Fin p, b i true + D B A ≤ a i.succ false) ∧
      (∀ j : Fin q, c j.succ true < f j false + D F C) ∧
      (∀ j : Fin q, f j true < c j.castSucc false + D C F) ∧
      (∀ j, f j false + D F C ≤ z j.castSucc) ∧
      (∀ j : Fin q, c j.castSucc false + D C F ≤ z j.castSucc) ∧
      a (Fin.last p) true + D A C ≤ c (Fin.last q) false ∧
      c 0 true < a 0 false + D A C ∧ a 0 false + D A C ≤ z (Fin.last q) := by
  obtain ⟨ε, he, hm, hl, gap⟩ := spacing hp hq (D.round A B) h
  let m := D A B + D B A + 2*ε
  let l := D C F + D F C - 4*ε
  let start := p*m + ε + D A C - q*l
  let a := slots (p+1) m ε 0
  let b := slots p m ε (ε + D A B)
  let c := slots (q+1) l ε start
  let f := slots q l ε (start + l + 2*ε - D F C)
  obtain ⟨z, hz, hc, hf, hu, hv, hw⟩ := late c f (fun j => f j false + D F C)
    (fun j => c j.castSucc false + D C F) (a 0 false + D A C)
  refine ⟨a, b, c, f, z, slots_ordered _ he hm _, slots_ordered _ he hm _,
    slots_ordered _ he hl _, slots_ordered _ he hl _, hz, hc, hf,
    ?_, ?_, ?_, ?_, hu, hv, ?_, ?_, hw⟩
  all_goals
    try intro i
    simp only [a, b, c, f, slots, start, m, l, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
      Fin.val_zero, Nat.cast_zero, Nat.cast_succ, Bool.false_eq_true, ↓reduceIte]
    linarith only [he, gap]

end PhysicalMemory.DisjointRatio
