module

public import PhysicalMemory.Free

/-!
# One table of distances for every small order

The finite step of ONEPOINT. A copy of the scaled Hamming cube with small
additive error suffices for all strict orders of at most `n` events. A space
with shortest paths and such copies for all `n` admits every read outcome
possible in any world, with free motion and no fixed positions.
-/

@[expose] public section

namespace PhysicalMemory.Hamming

variable {n : ℕ} {X : Type} [MetricSpace X]

/-- Hamming distance times the number of coordinates. -/
def cost (A B : Finset (Fin n)) : ℝ :=
  n * ((A \ B).card + (B \ A).card : ℝ)

/-- Timestamp of a subset, shared by all orders using this table. -/
def stamp (A : Finset (Fin n)) : ℝ := (n + 1 : ℝ) * A.card

/-- All pairs of the same table, with one common scale and error less than half a unit. -/
def Copy (X : Type) [MetricSpace X] (n : ℕ) : Prop :=
  ∃ (s : ℝ) (x : Finset (Fin n) → X), 0 < s ∧
    ∀ A B, |dist (x A) (x B) - s * cost A B| < s / 2

private theorem balance (A B : Finset (Fin n)) :
    ((A \ B).card : ℝ) + B.card = (B \ A).card + (A.card : ℝ) := by
  exact_mod_cast (Finset.card_sdiff_add_card A B).trans
    ((congrArg Finset.card (Finset.union_comm A B)).trans (Finset.card_sdiff_add_card B A).symm)

theorem reaches {A B : Finset (Fin n)} (h : A ⊂ B) :
    cost A B + 1 ≤ stamp B - stamp A := by
  have hcard : (A.card : ℝ) + 1 ≤ B.card := by exact_mod_cast Finset.card_lt_card h
  have heq := balance A B
  unfold cost stamp
  rw [Finset.sdiff_eq_empty_iff_subset.mpr h.1, Finset.card_empty, Nat.cast_zero] at heq ⊢
  linarith [congrArg (fun z : ℝ => (n : ℝ) * z) heq]

theorem misses {A B : Finset (Fin n)} (h : ¬ A ⊆ B) :
    stamp B - stamp A + 1 ≤ cost A B := by
  have hp : 1 ≤ ((A \ B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp
      (mt Finset.sdiff_eq_empty_iff_subset.mp h))
  have ha : 1 ≤ (A.card : ℝ) := hp.trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
  have hb : (B.card : ℝ) ≤ n := by exact_mod_cast (B.card_le_univ.trans_eq (Fintype.card_fin n))
  unfold cost stamp
  linarith [congrArg (fun z : ℝ => (n : ℝ) * z) (balance A B),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n]

/-- Include the event itself so that inclusion of the labels reflects the order. -/
private theorem labels {E : Type} [Finite E] (hn : Nat.card E ≤ n) (r : E → E → Prop)
    [IsStrictOrder E r] :
    ∃ L : E → Finset (Fin n), ∀ e f, L e ⊆ L f ↔ e = f ∨ r e f := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨j⟩ : Nonempty (E ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  let L := fun e => (Finset.univ.filter fun a => a = e ∨ r a e).image j
  refine ⟨L, fun e f => ⟨fun h => ?_, ?_⟩⟩
  · have he : j e ∈ L e := Finset.mem_image.mpr ⟨e, by simp, rfl⟩
    obtain ⟨a, ha, hj⟩ := Finset.mem_image.mp (h he)
    obtain rfl := j.injective hj
    exact (Finset.mem_filter.mp ha).2
  · rintro (rfl | hef)
    · exact Finset.Subset.refl _
    apply Finset.image_subset_image
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
    rcases (Finset.mem_filter.mp ha).2 with rfl | h
    · exact hef
    · exact trans_of r h hef

theorem Copy.occursOver (hc : Copy X n) {E : Type} [Finite E] (hn : Nat.card E ≤ n)
    (r : E → E → Prop) [IsStrictOrder E r] : OccursOver X r := by
  obtain ⟨s, x, hs, hx⟩ := hc
  obtain ⟨L, hL⟩ := labels hn r
  have hmiss : ∀ e f, e ≠ f → ¬ r e f →
      s * stamp (L f) - s * stamp (L e) < dist (x (L e)) (x (L f)) := by
    intro e f hne h
    have hm := misses (show ¬ L e ⊆ L f by rw [hL]; exact not_or.mpr ⟨hne, h⟩)
    linarith [(abs_lt.mp (hx (L e) (L f))).1, mul_le_mul_of_nonneg_left hm hs.le]
  refine ⟨fun e => s * stamp (L e), fun e => x (L e), fun e f h => ?_, fun e f hne h h' => ?_⟩
  · have hsub : L e ⊂ L f := ⟨(hL e f).mpr (.inr h), fun h' => by
      rcases (hL f e).mp h' with rfl | hfe
      · exact irrefl_of r _ h
      · exact irrefl_of r _ (trans_of r h hfe)⟩
    linarith [(abs_lt.mp (hx (L e) (L f))).2, mul_le_mul_of_nonneg_left (reaches hsub) hs.le]
  · have hm := hmiss f e hne.symm h'
    rw [dist_comm] at hm
    exact abs_lt.mpr ⟨by linarith, hmiss e f hne h⟩

/-- The actual strict arrivals of a witnessing schedule complete its pattern to an order. -/
theorem Copy.occurs [Nonempty X] (hc : Copy X n) (hX : ShortestPaths X)
    {Q : Pattern} (hn : Nat.card Q.Event ≤ n) {M : World} (ho : Occurs Q M) :
    Occurs Q (World.moving X) := by
  obtain ⟨O⟩ := ho
  let r := fun e f => M.arr _ (O.line (Q.chain f)) (O.time e) < O.time f
  have : IsStrictOrder Q.Event r :=
    { irrefl := fun e => by simp [r, M.arr_self]
      trans := fun _ _ _ h h' => (M.arr_le_of_arr_le (le_of_lt h) _).trans_lt h' }
  exact (occurs_moving_iff hX Q).mpr ⟨r, inferInstance, hc.occursOver hn r,
    fun e f h h' => (M.arr_lt_iff (congrArg O.line h)).mpr (O.time_lt e f h h'),
    O.reaches, fun e f h => (O.misses e f h).not_gt⟩

theorem possible [Nonempty X] (hX : ShortestPaths X) (hc : ∀ n, Copy X n)
    {M : World} {P : Program} {v : P.Op → ℕ} (h : Possible M P v) :
    Possible (World.moving X) P v :=
  possible_imp_iff_occurs_imp.mpr (fun _ ho => (hc _).occurs hX le_rfl ho) P v h

end PhysicalMemory.Hamming
