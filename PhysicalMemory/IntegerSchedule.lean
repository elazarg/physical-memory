module

public import PhysicalMemory.Delays

/-!
# Certificates for schedules with bounds on travel times

Check integer issue times against lower and upper bounds on each distance.
The two bounds must agree on every hit, miss and landing comparison.
The certificate uses the model's own read rule, including forwarding.
Any common positive unit of time and distance works.
-/

@[expose] public section

namespace PhysicalMemory

deriving instance DecidableEq for Action

instance Program.decIsWrite (P : Program) [DecidableEq P.Reg] (w : P.Op) (r : P.Reg) :
    Decidable (P.IsWrite w r) := by
  unfold Program.IsWrite
  cases P.act w with
  | read _ => exact isFalse (by rintro ⟨_,h⟩; cases h)
  | write q v =>
    by_cases h : q = r
    · exact isTrue ⟨v, by rw [h]⟩
    · exact isFalse (by rintro ⟨_,he⟩; exact h (Action.write.inj he).1)

namespace IntegerSchedule

variable (P : Program) (lo hi : P.Thread → P.Reg → ℕ) (t : P.Op → ℕ) (v : P.Op → ℕ)

def landing (d : P.Thread → P.Reg → ℕ) (t : P.Op → ℕ) (r : P.Reg) (i : P.Op) :=
  t i + d (P.thread i) r

def Valid : Prop :=
  (∀ i j, P.Before i j → t i < t j) ∧
  (∀ r i j, P.IsWrite i r → P.IsWrite j r → i ≠ j →
    landing P hi t r i < landing P lo t r j ∨ landing P hi t r j < landing P lo t r i) ∧
  (∀ i r, P.act i = .read r →
    (∀ w, P.IsWrite w r → landing P lo t r w + lo (P.thread i) r ≤ t i →
      landing P hi t r w + hi (P.thread i) r ≤ t i) ∧
    ReadsValue P i r (v i) (fun w => landing P lo t r w + lo (P.thread i) r ≤ t i)
      (fun u w => landing P lo t r u ≤ landing P lo t r w))

theorem at_sites {X : Type} [MetricSpace X] [Nonempty X] {s : ℝ} (valid : Valid P lo hi t v)
    (a : P.Thread → X) (b : P.Reg → X) (hs : 0 < s)
    (hd : ∀ i r, (lo i r : ℝ) * s ≤ dist (a i) (b r) ∧ dist (a i) (b r) ≤ (hi i r : ℝ) * s) :
    ∃ E : Execution P (World.rest X), E.line = a ∧ E.regLine = b ∧ E.Produces v := by
  let l := fun r i => (t i : ℝ)*s + dist (a (P.thread i)) (b r)
  have bounds (r : P.Reg) (i : P.Op) :
      (landing P lo t r i : ℝ)*s ≤ l r i ∧ l r i ≤ (landing P hi t r i : ℝ)*s := by
    simp only [landing, Nat.cast_add, add_mul, l, add_le_add_iff_left]
    exact hd _ _
  have lt (r : P.Reg) (i j : P.Op) (h : landing P hi t r i < landing P lo t r j) :
      l r i < l r j :=
    (bounds r i).2.trans_lt ((mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hs).trans_le (bounds r j).1)
  let E := Execution.ofTimes (P := P) (Delays.metric X) a b (fun i => (t i : ℝ)*s)
    (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (valid.1 i j hij)) hs) (by
      intro r i j hi hj hne
      rcases valid.2.1 r i j hi hj hne with h | h
      exacts [(lt r i j h).ne, (lt r j i h).ne'])
  refine ⟨E, rfl, rfl, ?_⟩
  change E.Produces v
  intro i r hi'
  obtain ⟨robust, read⟩ := valid.2.2 i r hi'
  refine ReadsValue.congr ?_ ?_ read
  · intro w hw
    rw [E.known_iff]
    change _ ↔ l r w + dist (b r) (a (P.thread i)) ≤ (t i : ℝ)*s
    rw [dist_comm]
    constructor
    · intro h
      refine (add_le_add (bounds r w).2 (hd _ _).2).trans ?_
      rw [← add_mul, mul_le_mul_iff_left₀ hs, ← Nat.cast_add, Nat.cast_le]
      exact robust w hw h
    · intro h
      have h' := (add_le_add (bounds r w).1 (hd _ _).1).trans h
      rwa [← add_mul, mul_le_mul_iff_left₀ hs, ← Nat.cast_add, Nat.cast_le] at h'
  · intro u w hu hw _ _ h
    rw [E.land_le]
    by_cases he : u = w
    · rw [he]
    rcases valid.2.1 r u w hu hw he with h' | h'
    · exact (lt r u w h').le
    · have h'' := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h') hs
      have hn := ((bounds r w).1.trans (bounds r w).2).trans_lt h''
      exact False.elim (hn.not_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hs.le))

theorem possible {X : Type} [MetricSpace X] [Nonempty X] {s : ℝ} (valid : Valid P lo hi t v)
    (a : P.Thread → X) (b : P.Reg → X) (hs : 0 < s)
    (hd : ∀ i r, (lo i r : ℝ) * s ≤ dist (a i) (b r) ∧ dist (a i) (b r) ≤ (hi i r : ℝ) * s) :
    Possible (World.rest X) P v := by
  obtain ⟨E, _, _, hv⟩ := at_sites P lo hi t v valid a b hs hd
  exact ⟨E, hv⟩

end IntegerSchedule

end PhysicalMemory
