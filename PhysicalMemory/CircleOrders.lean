module

public import PhysicalMemory.Free
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Finite event orders over a spatial circle

Cut the null coordinate `u = t + x` modulo one, and sort by `v = 2t - u`.
A linear extension can be used for this sorting precisely when a rule on
four entries holds. See CIRCLE-ORDERS for the construction.
-/

@[expose] public section

namespace PhysicalMemory.CircleOrders

variable {E : Type} {r : E → E → Prop} {l : E → ℝ}

/-- In this linear extension, four entries with incomparable cyclic neighbours
also have incomparable diagonals. The entries need not be consecutive. -/
structure Admissible (r : E → E → Prop) (l : E → ℝ) : Prop where
  inj : Function.Injective l
  mono : ∀ {a b}, r a b → l a < l b
  four : ∀ {a b c d}, l a < l b → l b < l c → l c < l d →
    ¬ r a b → ¬ r b c → ¬ r c d → ¬ r a d → ¬ r a c ∧ ¬ r b d

/-! ## Cutting one null coordinate -/

private def pos (t u : ℝ) : AddCircle (1 : ℝ) := ↑(u - t)

private theorem length (ti tj ui uj : ℝ) :
    dist (pos ti ui) (pos tj uj) =
      |((uj - tj) - (ui - ti)) - ↑(round ((uj - tj) - (ui - ti)))| := by
  unfold pos
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]

private theorem reach_aux {a b : ℝ} (hlo : -1 < a + b) (hhi : a + b < 1) :
    |b - ↑(round b)| < a ↔ 0 < a - b ∧ (0 < a + b ∨ 1 < a - b) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := abs_lt.mp h
    have hn : (round b : ℝ) < 1 := by linarith
    have hn' : round b < 1 := by exact_mod_cast hn
    rcases lt_or_eq_of_le (show round b ≤ 0 by omega) with hneg | heq
    · have : (round b : ℝ) ≤ -1 := by exact_mod_cast (show round b ≤ -1 by omega)
      exact ⟨by linarith, Or.inr (by linarith)⟩
    · rw [heq, Int.cast_zero] at h₁ h₂
      exact ⟨by linarith, Or.inl (by linarith)⟩
  · rintro ⟨h, h' | h'⟩
    · refine lt_of_le_of_lt (round_le b 0) ?_
      rw [Int.cast_zero, sub_zero, abs_lt]
      constructor <;> linarith
    · refine lt_of_le_of_lt (round_le b (-1)) ?_
      rw [Int.cast_neg, Int.cast_one, abs_lt]
      constructor <;> linarith

private theorem reach {ti tj ui uj : ℝ}
    (hi : ui ∈ Set.Ico (0 : ℝ) 1) (hj : uj ∈ Set.Ico (0 : ℝ) 1) :
    dist (pos ti ui) (pos tj uj) < tj - ti ↔
      2*ti - ui < 2*tj - uj ∧ (ui < uj ∨ 2*ti - ui + 1 < 2*tj - uj) := by
  obtain ⟨hi₀, hi₁⟩ := hi
  obtain ⟨hj₀, hj₁⟩ := hj
  rw [length, reach_aux (by linarith) (by linarith)]
  constructor <;> rintro ⟨h, h' | h'⟩
  all_goals first | exact ⟨by linarith, Or.inl (by linarith)⟩
                  | exact ⟨by linarith, Or.inr (by linarith)⟩

private theorem apart_aux {a b : ℝ} (hlo : -1 < a + b) (hv : 0 ≤ a - b) :
    |a| < |b - ↑(round b)| ↔ 0 < a - b ∧ a - b < 1 ∧ a + b < 0 := by
  constructor
  · intro h
    have h₀ := lt_of_lt_of_le h (round_le b 0)
    have h₁ := lt_of_lt_of_le h (round_le b (-1))
    rw [Int.cast_zero, sub_zero] at h₀
    rw [Int.cast_neg, Int.cast_one] at h₁
    have hb : b < 0 := by
      by_contra! h'
      rw [abs_of_nonneg h'] at h₀
      linarith [le_abs_self a]
    rw [abs_of_neg hb, abs_lt] at h₀
    have hb' : 0 ≤ b - -1 := by
      by_contra! h'
      rw [abs_of_neg h'] at h₁
      linarith [le_abs_self a]
    rw [abs_of_nonneg hb', abs_lt] at h₁
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    rcases le_or_gt 0 (round b) with hn | hn
    · have : (0 : ℝ) ≤ ↑(round b) := by exact_mod_cast hn
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      rw [abs_lt]
      constructor <;> linarith
    · have : (round b : ℝ) ≤ -1 := by exact_mod_cast (show round b ≤ -1 by omega)
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      rw [abs_lt]
      constructor <;> linarith

private theorem apart {ti tj ui uj : ℝ}
    (hi : ui ∈ Set.Ico (0 : ℝ) 1) (hj : uj ∈ Set.Ico (0 : ℝ) 1)
    (hv : 2*ti - ui ≤ 2*tj - uj) :
    |tj - ti| < dist (pos ti ui) (pos tj uj) ↔
      2*ti - ui < 2*tj - uj ∧ 2*tj - uj < 2*ti - ui + 1 ∧ uj < ui := by
  rw [length, apart_aux (by linarith [hi.2, hj.1]) (by linarith)]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem cut (t : E → ℝ) (x : E → AddCircle (1 : ℝ)) :
    ∃ u : E → ℝ, (∀ i, u i ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ i, x i = pos (t i) (u i) := by
  let y := fun i => AddCircle.equivIco (1 : ℝ) 0 (x i + ↑(t i))
  refine ⟨fun i => (y i : ℝ), ?_, ?_⟩
  · intro i
    simpa using (y i).property
  · intro i
    unfold pos y
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, add_sub_cancel_right]

theorem necessary (h : OccursOver (AddCircle (1 : ℝ)) r) : ∃ l, Admissible r l := by
  obtain ⟨t, x, hreach, hapart⟩ := h
  obtain ⟨u, hu, hx⟩ := cut t x
  let v := fun i => 2*t i - u i
  have hr : ∀ {i j}, r i j → v i < v j ∧ (u i < u j ∨ v i + 1 < v j) := by
    intro i j hij
    have h := hreach i j hij
    rw [hx, hx] at h
    exact (reach (hu i) (hu j)).mp h
  have ha : ∀ {i j}, i ≠ j → v i ≤ v j → ¬ r i j →
      v i < v j ∧ v j < v i + 1 ∧ u j < u i := by
    intro i j hne hle hnr
    have h := hapart i j hne hnr (fun h => hle.not_gt (hr h).1)
    rw [hx, hx] at h
    exact (apart (hu i) (hu j) hle).mp h
  have hinj : Function.Injective v := by
    intro i j he
    by_contra hne
    exact he.ge.not_gt (ha hne he.le (fun h => he.ge.not_gt (hr h).1)).1
  refine ⟨v, hinj, fun h => (hr h).1, ?_⟩
  intro a b c d hab hbc hcd nab nbc ncd nad
  have uba := (ha (ne_of_apply_ne v hab.ne) hab.le nab).2.2
  have ucb := (ha (ne_of_apply_ne v hbc.ne) hbc.le nbc).2.2
  have udc := (ha (ne_of_apply_ne v hcd.ne) hcd.le ncd).2.2
  have had := (hab.trans hbc).trans hcd
  have hspan := (ha (ne_of_apply_ne v had.ne) had.le nad).2.1
  constructor
  · intro h
    rcases (hr h).2 with h' | h' <;> linarith
  · intro h
    rcases (hr h).2 with h' | h' <;> linarith

/-! ## Pairs enclosed by an incomparable pair -/

/-- An interval inside which a full turn must be excluded. Only used for `l i < l j`. -/
private def Near (r : E → E → Prop) (l : E → ℝ) (i j : E) : Prop :=
  ∃ p q, l p ≤ l i ∧ l j ≤ l q ∧ ¬ r p q

private theorem Near.sub {a b c d : E} (h : Near r l a d)
    (hab : l a ≤ l b) (hcd : l c ≤ l d) : Near r l b c := by
  obtain ⟨p, q, hp, hq, hpq⟩ := h
  exact ⟨p, q, hp.trans hab, hcd.trans hq, hpq⟩

private theorem near_of_no {a b : E} (h : ¬ r a b) : Near r l a b :=
  ⟨a, b, le_rfl, le_rfl, h⟩

variable [IsStrictOrder E r]

/-- On any such interval the ordinary three-entry rule for a line holds. -/
private theorem Admissible.three (h : Admissible r l) {i j k : E}
    (hij : l i < l j) (hjk : l j < l k) (hne : Near r l i k)
    (nij : ¬ r i j) (njk : ¬ r j k) : ¬ r i k := by
  obtain ⟨p, q, hpi, hkq, npq⟩ := hne
  intro rik
  have rpk : r p k := by
    by_contra npk
    have hpi' : l p < l i := hpi.lt_of_ne fun e => npk (h.inj e ▸ rik)
    have npi : ¬ r p i := fun e => npk (_root_.trans e rik)
    exact (h.four hpi' hij hjk npi nij njk npk).2 rik
  have riq : r i q := by
    by_contra niq
    have hkq' : l k < l q := hkq.lt_of_ne fun e => niq (h.inj e ▸ rik)
    have nkq : ¬ r k q := fun e => niq (_root_.trans rik e)
    exact (h.four hij hjk hkq' nij njk nkq niq).1 rik
  have hpi' : l p < l i := hpi.lt_of_ne fun e => npq (h.inj e ▸ riq)
  have hkq' : l k < l q := hkq.lt_of_ne fun e => npq (h.inj e ▸ rpk)
  have npi : ¬ r p i := fun e => npq (_root_.trans e riq)
  have nkq : ¬ r k q := fun e => npq (_root_.trans rpk e)
  have rpj : r p j := by
    by_contra npj
    exact (h.four (hpi'.trans hij) hjk hkq' npj njk nkq npq).1 rpk
  have njq : ¬ r j q := fun e => npq (_root_.trans rpj e)
  exact (h.four hpi' hij (hjk.trans hkq') npi nij njq npq).2 riq

/-! ## Inserting the last event of a finite list -/

/-- Choose a strict cut, allowing either side to be empty. -/
theorem separate (s t : Finset ℝ) (h : ∀ a ∈ s, ∀ b ∈ t, a < b) :
    ∃ x, (∀ a ∈ s, a < x) ∧ ∀ b ∈ t, x < b := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, ha'⟩ := s.exists_max_image id hs
    by_cases ht : t.Nonempty
    · obtain ⟨b, hb, hb'⟩ := t.exists_min_image id ht
      obtain ⟨x, hax, hxb⟩ := exists_between (h a ha b hb)
      exact ⟨x, fun i hi => lt_of_le_of_lt (ha' i hi) hax,
        fun j hj => lt_of_lt_of_le hxb (hb' j hj)⟩
    · exact ⟨a + 1, fun i hi => lt_of_le_of_lt (ha' i hi) (lt_add_one a),
        fun j hj => (ht ⟨j, hj⟩).elim⟩
  · by_cases ht : t.Nonempty
    · obtain ⟨b, hb, hb'⟩ := t.exists_min_image id ht
      exact ⟨b - 1, fun i hi => (hs ⟨i, hi⟩).elim,
        fun j hj => lt_of_lt_of_le (sub_one_lt b) (hb' j hj)⟩
    · exact ⟨0, fun i hi => (hs ⟨i, hi⟩).elim, fun j hj => (ht ⟨j, hj⟩).elim⟩

private def Vertical (r : E → E → Prop) (l : E → ℝ) (i j : E) (vi vj : ℝ) : Prop :=
  vi < vj ∧ (Near r l i j → vj < vi + 1) ∧ (¬ Near r l i j → vi + 1 < vj)

private def Horizontal (r : E → E → Prop) (l : E → ℝ) (i j : E) (ui uj : ℝ) : Prop :=
  (Near r l i j → r i j → ui < uj) ∧ (¬ r i j → uj < ui)

variable {s : Finset E} {x : E} {u v : E → ℝ}

omit [IsStrictOrder E r] in
private theorem extend_v (hinj : Function.Injective l) (hmax : ∀ i ∈ s, l i < l x)
    (hv : ∀ i ∈ s, ∀ j ∈ s, l i < l j → Vertical r l i j (v i) (v j)) :
    ∃ w, ∀ i ∈ s, Vertical r l i x (v i) w := by
  classical
  let lo := fun i => if Near r l i x then v i else v i + 1
  let hi := fun i => v i + 1
  have hb : ∀ i ∈ s, ∀ j ∈ s, Near r l j x → lo i < hi j := by
    intro i hi' j hj hjx
    unfold lo hi
    split
    · rcases lt_trichotomy (l i) (l j) with hij | hij | hji
      · exact (hv i hi' j hj hij).1.trans (lt_add_one _)
      · rw [hinj hij]
        exact lt_add_one _
      · exact (hv j hj i hi' hji).2.1 (hjx.sub le_rfl (hmax i hi').le)
    · rename_i hix
      have hij : l i < l j := lt_of_not_ge fun hji => hix (hjx.sub hji le_rfl)
      exact add_lt_add_left (hv i hi' j hj hij).1 _
  obtain ⟨w, hl, hh⟩ := separate (s.image lo) ((s.filter (fun i => Near r l i x)).image hi)
    (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨i, hi', rfl⟩ _ ⟨j, ⟨hj, hjx⟩, rfl⟩
      exact hb i hi' j hj hjx)
  refine ⟨w, fun i hi' => ?_⟩
  have low := hl (lo i) (Finset.mem_image_of_mem _ hi')
  by_cases hix : Near r l i x
  · rw [show lo i = v i from ite_eq_left hix] at low
    exact ⟨low, fun _ => hh (hi i) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi', hix⟩)),
      fun h => (h hix).elim⟩
  · rw [show lo i = v i + 1 from ite_eq_right hix] at low
    exact ⟨(lt_add_one _).trans low, fun h => (hix h).elim, fun _ => low⟩

private theorem extend_u (h : Admissible r l) (hmax : ∀ i ∈ s, l i < l x)
    (hu : ∀ i ∈ s, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hh : ∀ i ∈ s, ∀ j ∈ s, l i < l j → Horizontal r l i j (u i) (u j)) :
    ∃ w ∈ Set.Ioo (0 : ℝ) 1, ∀ i ∈ s, Horizontal r l i x (u i) w := by
  classical
  let a := s.filter fun i => Near r l i x ∧ r i x
  let b := s.filter fun j => ¬ r j x
  have hb : ∀ i ∈ a, ∀ j ∈ b, u i < u j := by
    intro i hi j hj
    obtain ⟨hi, hix, rix⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, njx⟩ := Finset.mem_filter.mp hj
    rcases lt_trichotomy (l i) (l j) with hij | hij | hji
    · have rij : r i j := by
        by_contra nij
        exact h.three hij (hmax j hj) hix nij njx rix
      exact (hh i hi j hj hij).1 (hix.sub le_rfl (hmax j hj).le) rij
    · exact (njx (h.inj hij ▸ rix)).elim
    · exact (hh j hj i hi hji).2 fun rji => njx (_root_.trans rji rix)
  obtain ⟨w, hl, hr⟩ := separate (insert 0 (a.image u)) (insert 1 (b.image u)) (by
    simp only [Finset.mem_insert, Finset.mem_image]
    rintro _ (rfl | ⟨i, hi, rfl⟩) _ (rfl | ⟨j, hj, rfl⟩)
    · exact zero_lt_one
    · exact (hu j (Finset.mem_filter.mp hj).1).1
    · exact (hu i (Finset.mem_filter.mp hi).1).2
    · exact hb i hi j hj)
  refine ⟨w, ⟨hl 0 (Finset.mem_insert_self ..), hr 1 (Finset.mem_insert_self ..)⟩, ?_⟩
  intro i hi
  constructor
  · intro hix rix
    exact hl (u i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (show i ∈ a from Finset.mem_filter.mpr ⟨hi, hix, rix⟩)))
  · intro nix
    exact hr (u i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (show i ∈ b from Finset.mem_filter.mpr ⟨hi, nix⟩)))

private theorem build (h : Admissible r l) (s : Finset E) :
    ∃ u v : E → ℝ, (∀ i ∈ s, u i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, l i < l j →
        Horizontal r l i j (u i) (u j) ∧ Vertical r l i j (v i) (v j) := by
  classical
  induction s using Finset.induction_on_max_value l with
  | empty => exact ⟨0, 0, by simp⟩
  | insert x s hx hm ih =>
    obtain ⟨u, v, hu, huv⟩ := ih
    have hmax : ∀ i ∈ s, l i < l x := by
      intro i hi
      exact (hm i hi).lt_of_ne fun e => hx (h.inj e ▸ hi)
    obtain ⟨z, hz, hz'⟩ := extend_u h hmax hu (fun i hi j hj e => (huv i hi j hj e).1)
    obtain ⟨w, hw⟩ := extend_v h.inj hmax (v := v) (r := r)
      (fun i hi j hj e => (huv i hi j hj e).2)
    have ne : ∀ i ∈ s, i ≠ x := fun i hi e => hx (e ▸ hi)
    refine ⟨Function.update u x z, Function.update v x w, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using hz
      · rw [Function.update_of_ne (ne i hi)]
        exact hu i hi
    · intro i hi' j hj' hij
      rcases Finset.mem_insert.mp hi' with rfl | hi
      · rcases Finset.mem_insert.mp hj' with rfl | hj
        · exact (lt_irrefl _ hij).elim
        · exact (hm j hj).not_gt hij |>.elim
      · rw [Function.update_of_ne (ne i hi), Function.update_of_ne (ne i hi)]
        rcases Finset.mem_insert.mp hj' with rfl | hj
        · rw [Function.update_self, Function.update_self]
          exact ⟨hz' i hi, hw i hi⟩
        · rw [Function.update_of_ne (ne j hj), Function.update_of_ne (ne j hj)]
          exact huv i hi j hj hij

theorem sufficient [Finite E] (h : Admissible r l) : OccursOver (AddCircle (1 : ℝ)) r := by
  let := Fintype.ofFinite E
  obtain ⟨u, v, hu, huv⟩ := build h Finset.univ
  simp only [Finset.mem_univ, forall_const] at hu huv
  have hb : ∀ i, u i ∈ Set.Ico (0 : ℝ) 1 := fun i => ⟨(hu i).1.le, (hu i).2⟩
  let t := fun i => (u i + v i)/2
  have ht (i) : 2*t i - u i = v i := by unfold t; ring
  have ha : ∀ {i j}, l i < l j → ¬ r i j →
      |t j - t i| < dist (pos (t i) (u i)) (pos (t j) (u j)) := by
    intro i j hij nij
    obtain ⟨h₁, h₂⟩ := huv i j hij
    apply (apart (hb i) (hb j) (by rw [ht, ht]; exact h₂.1.le)).mpr
    rw [ht, ht]
    exact ⟨h₂.1, h₂.2.1 (near_of_no nij), h₁.2 nij⟩
  refine ⟨t, fun i => pos (t i) (u i), ?_, ?_⟩
  · intro i j rij
    obtain ⟨h₁, h₂⟩ := huv i j (h.mono rij)
    rw [reach (hb i) (hb j), ht, ht]
    refine ⟨h₂.1, ?_⟩
    by_cases hij : Near r l i j
    · exact Or.inl (h₁.1 hij rij)
    · exact Or.inr (h₂.2.2 hij)
  · intro i j hne nij nji
    rcases lt_or_gt_of_ne (h.inj.ne hne) with hij | hji
    · exact ha hij nij
    · rw [dist_comm, abs_sub_comm]
      exact ha hji nji

/-- The entire finite order profile of a spatial circle, in terms of an ordering
of the events and a rule on four entries. -/
theorem occurs_iff [Finite E] :
    OccursOver (AddCircle (1 : ℝ)) r ↔ ∃ l, Admissible r l :=
  ⟨necessary, fun ⟨_, h⟩ => sufficient h⟩

/-! ## A cyclic ordering with a rule on triples

This is the unlabelled form of Athanasiadis's three forbidden labelled
suborders for the Shi arrangement (1997, Theorem 2.1). The order on the
labels is allowed to disagree with the event order.
-/

section Ranks

variable [Finite E]

private theorem ranks (s : E → E → Prop)
    (hirr : ∀ i, ¬ s i i) (htrans : ∀ {i j k}, s i j → s j k → s i k)
    (htot : ∀ {i j}, i ≠ j → s i j ∨ s j i) :
    ∃ f : E ≃ Fin (Nat.card E), ∀ {i j}, s i j → f i < f j := by
  classical
  let := Fintype.ofFinite E
  let past := fun j => Finset.univ.filter fun i => s i j
  have mem (i j) : i ∈ past j ↔ s i j := by simp [past]
  have card (j) : (past j).card < Nat.card E := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ _, fun e =>
      hirr j ((mem j j).mp (e (Finset.mem_univ j)))⟩
  let f := fun j => (⟨(past j).card, card j⟩ : Fin (Nat.card E))
  have hf : ∀ {i j}, s i j → f i < f j := by
    intro i j hij
    exact Finset.card_lt_card (show past i ⊂ past j from
      ⟨fun k hk => (mem k j).mpr (htrans ((mem k i).mp hk) hij),
        fun e => hirr i ((mem i i).mp (e ((mem i j).mpr hij)))⟩)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne
    rcases htot hne with h | h
    · exact (hf h).ne he
    · exact (hf h).ne he.symm
  have hcard : Fintype.card E = Fintype.card (Fin (Nat.card E)) := by simp
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩), hf⟩

/-- Break ties and number from zero. -/
theorem number (y : E → ℝ) :
    ∃ f : E ≃ Fin (Nat.card E), ∀ {i j}, y i < y j → f i < f j := by
  let := Fintype.ofFinite E
  let g := Fintype.equivFin E
  let s := fun i j => y i < y j ∨ (y i = y j ∧ g i < g j)
  have htrans : ∀ {i j k}, s i j → s j k → s i k := by
    rintro i j k (h | ⟨e, h⟩) (h' | ⟨e', h'⟩)
    · exact Or.inl (h.trans h')
    · exact Or.inl (h.trans_eq e')
    · exact Or.inl (e.trans_lt h')
    · exact Or.inr ⟨e.trans e', h.trans h'⟩
  have htot : ∀ {i j}, i ≠ j → s i j ∨ s j i := by
    intro i j hne
    rcases lt_trichotomy (y i) (y j) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne (g.injective.ne hne) with hg | hg
      · exact Or.inl (Or.inr ⟨h, hg⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hg⟩)
    · exact Or.inr (Or.inl h)
  obtain ⟨f, hf⟩ := ranks s (by simp [s]) htrans htot
  exact ⟨f, fun h => hf (Or.inl h)⟩

end Ranks

/-- Whenever `a` is before `b` and `z` is unrelated to both, read `a,b,z` in
this order around the circle. -/
def Sweep (r : E → E → Prop) (f : E ≃ Fin (Nat.card E)) : Prop :=
  ∀ a b z, r a b → ¬r a z → ¬r z a → ¬r b z → ¬r z b →
    (f a < f b ∧ f b < f z) ∨ (f b < f z ∧ f z < f a) ∨ (f z < f a ∧ f a < f b)

variable [Finite E] {f : E ≃ Fin (Nat.card E)}

private theorem Admissible.sweep (h : Admissible r l) : ∃ f, Sweep r f := by
  let := Fintype.ofFinite E
  obtain ⟨u, _, _, huv⟩ := build h Finset.univ
  simp only [Finset.mem_univ, forall_const] at huv
  obtain ⟨g, hg⟩ := number u
  refine ⟨g, ?_⟩
  intro a b z rab naz nza nbz nzb
  have hab := h.mono rab
  have hza : z ≠ a := fun e => nzb (e ▸ rab)
  have hzb : z ≠ b := fun e => naz (e ▸ rab)
  rcases lt_or_gt_of_ne (h.inj.ne hza) with za | az
  · have hne : Near r l z b := near_of_no nzb
    exact Or.inl ⟨hg ((huv a b hab).1.1 (hne.sub za.le le_rfl) rab),
      hg ((huv z b (za.trans hab)).1.2 nzb)⟩
  rcases lt_or_gt_of_ne (h.inj.ne hzb) with zb | bz
  · exact Or.inr (Or.inl ⟨hg ((huv z b zb).1.2 nzb), hg ((huv a z az).1.2 naz)⟩)
  · have hne : Near r l a z := near_of_no naz
    exact Or.inr (Or.inr ⟨hg ((huv a z az).1.2 naz),
      hg ((huv a b hab).1.1 (hne.sub le_rfl bz.le) rab)⟩)

/-- Sort comparable pairs by time and unrelated pairs backwards by label. -/
private def Before (r : E → E → Prop) (f : E ≃ Fin (Nat.card E)) (a b : E) : Prop :=
  r a b ∨ (¬ r b a ∧ f b < f a)

omit [Finite E] in
private theorem no_triangle (h : Sweep r f) {a b z : E} (hab : r a b)
    (hbz : Before r f b z) (hza : Before r f z a) : False := by
  have nbz : ¬ r b z := by
    intro e
    have haz := _root_.trans hab e
    exact hza.elim (asymm haz) fun h' => h'.1 haz
  have nza : ¬ r z a := by
    intro e
    have hzb := _root_.trans e hab
    exact hbz.elim (asymm hzb) fun h' => h'.1 hzb
  obtain ⟨nzb, hzb⟩ := Or.resolve_left hbz nbz
  obtain ⟨naz, haz⟩ := Or.resolve_left hza nza
  rcases h a b z hab naz nza nbz nzb with h' | h' | h'
  · exact hzb.not_ge h'.2.le
  · exact hzb.not_ge h'.1.le
  · exact haz.not_ge h'.1.le

private theorem Sweep.admissible (h : Sweep r f) : ∃ l, Admissible r l := by
  have hirr : ∀ i, ¬ Before r f i i := by
    intro i e
    exact e.elim (irrefl i) fun h' => (lt_irrefl _ h'.2)
  have htot : ∀ {i j}, i ≠ j → Before r f i j ∨ Before r f j i := by
    intro i j hne
    rcases lt_or_gt_of_ne (f.injective.ne hne) with hij | hji
    · by_cases hij' : r i j
      · exact Or.inl (Or.inl hij')
      · exact Or.inr (Or.inr ⟨hij', hij⟩)
    · by_cases hji' : r j i
      · exact Or.inr (Or.inl hji')
      · exact Or.inl (Or.inr ⟨hji', hji⟩)
  have htrans : ∀ {i j k}, Before r f i j → Before r f j k → Before r f i k := by
    intro i j k hij hjk
    have hne : i ≠ k := by
      rintro rfl
      rcases hij with rij | ⟨nji, hji⟩ <;> rcases hjk with rji | ⟨nij, hij⟩
      · exact asymm rij rji
      · exact nij rij
      · exact nji rji
      · exact hij.not_ge hji.le
    apply Or.resolve_right (htot hne)
    intro hki
    have nij : ¬r i j := fun e => no_triangle h e hjk hki
    have njk : ¬r j k := fun e => no_triangle h e hki hij
    have nki : ¬r k i := fun e => no_triangle h e hij hjk
    exact (Or.resolve_left hki nki).2.not_ge
      ((Or.resolve_left hjk njk).2.trans (Or.resolve_left hij nij).2).le
  obtain ⟨g, hg⟩ := ranks (Before r f) hirr htrans htot
  let v := fun i => ((g i).val : ℝ)
  have hinj : Function.Injective v := by
    intro i j he
    exact g.injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  have mono : ∀ {i j}, Before r f i j → v i < v j := fun e => Nat.cast_lt.mpr (hg e)
  have rev : ∀ {i j}, v i < v j → ¬ r i j → f j < f i := by
    intro i j hij nij
    have h' := Or.resolve_right (htot (ne_of_apply_ne v hij.ne)) fun e => hij.not_ge (mono e).le
    exact (Or.resolve_left h' nij).2
  refine ⟨v, hinj, fun e => mono (Or.inl e), ?_⟩
  intro a b c d ab bc cd nab nbc ncd nad
  have ba := rev ab nab
  have cb := rev bc nbc
  have dc := rev cd ncd
  have back : ∀ {i j}, v i < v j → ¬ r j i := fun e rji => e.not_ge (mono (Or.inl rji)).le
  have ad := (ab.trans bc).trans cd
  constructor
  · intro rac
    rcases h a c d rac nad (back ad) ncd (back cd) with h' | h' | h'
    · exact (cb.trans ba).not_ge h'.1.le
    · exact dc.not_ge h'.1.le
    · exact (cb.trans ba).not_ge h'.2.le
  · intro rbd
    rcases h b d a rbd (back ab) nab (back ad) nad with h' | h' | h'
    · exact (dc.trans cb).not_ge h'.1.le
    · exact ba.not_ge h'.2.le
    · exact ba.not_ge h'.1.le

/-- Equivalent test with a cyclic order and a single rule on three entries. -/
theorem sweep_iff :
    OccursOver (AddCircle (1 : ℝ)) r ↔ ∃ f, Sweep r f := by
  rw [occurs_iff]
  exact ⟨fun ⟨_, h⟩ => h.sweep, fun ⟨_, h⟩ => h.admissible⟩

/-! ## Affine permutations

An extended affine permutation on `n` letters is specified by `n` integers
with different residues modulo `n`. We allow an arbitrary numbering `f` of
the events. The convention for the Shi poset is that of Chmutov, Pylyavskyy
and Yudovina, Definition 2.2 (2016), with indices starting at zero.
-/

/-- The strict comparisons of the Shi poset of an affine permutation. -/
structure Shi (r : E → E → Prop) (f : E ≃ Fin (Nat.card E)) (w : E → ℤ) : Prop where
  residues : Function.Injective fun i => w i % (Nat.card E : ℤ)
  cmp : ∀ i j, r i j ↔ (f j < f i ∧ w i < w j) ∨ w i + (Nat.card E : ℤ) < w j

/-- Rank fractional parts, keeping every strict comparison with an integral translate. -/
private theorem discretize (v : E → ℝ) :
    ∃ w : E → ℤ, (Function.Injective fun i => w i % (Nat.card E : ℤ)) ∧
    ∀ (i j : E) (k : ℤ), v i < v j + k → w i < w j + (Nat.card E : ℤ)*k := by
  obtain ⟨g, hg⟩ := number (fun i => Int.fract (v i))
  let n : ℤ := Nat.card E
  let w := fun i => n * ⌊v i⌋ + (g i).val
  have hi (i) : ((g i).val : ℤ) < n := by unfold n; exact_mod_cast (g i).isLt
  have hm (i) : w i % n = (g i).val := by
    rw [show w i = n * ⌊v i⌋ + (g i).val from rfl, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (by omega) (hi i)]
  refine ⟨w, ?_, ?_⟩
  · intro i j h
    change w i % n = w j % n at h
    rw [hm, hm] at h
    exact g.injective (Fin.ext (Int.ofNat_injective h))
  intro i j k h
  have he : w j + n*k = n * ⌊v j + (k : ℝ)⌋ + (g j).val := by
    rw [Int.floor_add_intCast]
    unfold w
    ring
  change w i < w j + n*k
  rw [he]
  unfold w
  rcases (Int.floor_mono h.le).lt_or_eq with hlt | heq
  · have h' := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) (show 0 ≤ n by omega)
    rw [mul_add, mul_one] at h'
    linarith [hi i, Int.natCast_nonneg (g j).val]
  · have hfrac : Int.fract (v i) < Int.fract (v j + (k : ℝ)) := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, heq]
      exact sub_lt_sub_right h _
    rw [Int.fract_add_intCast] at hfrac
    rw [heq]
    have hgj : (g i).val < (g j).val := hg hfrac
    exact add_lt_add_right (by exact_mod_cast hgj) _

private theorem Admissible.shi (h : Admissible r l) : ∃ f w, Shi r f w := by
  let := Fintype.ofFinite E
  obtain ⟨u, v, _, huv⟩ := build h Finset.univ
  simp only [Finset.mem_univ, forall_const] at huv
  obtain ⟨g, hg⟩ := number u
  obtain ⟨w, hw, hk⟩ := discretize v
  let f := g.trans Fin.revPerm
  have hf : ∀ {a b}, u a < u b → f b < f a := fun e => Fin.rev_lt_rev.mpr (hg e)
  have vert : ∀ {i j}, l i < l j → w i < w j := by
    intro i j hij
    simpa using hk i j 0 (by simpa using (huv i j hij).2.1)
  refine ⟨f, w, hw, fun i j => ?_⟩
  constructor
  · intro rij
    have hij := h.mono rij
    by_cases hn : Near r l i j
    · exact Or.inl ⟨hf ((huv i j hij).1.1 hn rij), vert hij⟩
    · have hw' := hk i j (-1) (by push_cast; linarith [(huv i j hij).2.2.2 hn])
      right
      linarith
  · intro e
    have hw' : w i < w j := e.elim And.right fun e' => by omega
    have hij : l i < l j := by
      rcases lt_trichotomy (l i) (l j) with h' | h' | h'
      · exact h'
      · exact (hw'.ne (congrArg w (h.inj h'))).elim
      · exact (hw'.not_ge (vert h').le).elim
    by_contra nij
    rcases e with ⟨e, _⟩ | e
    · exact e.not_ge (hf ((huv i j hij).1.2 nij)).le
    · have e' := hk j i 1 (by simpa using (huv i j hij).2.2.1 (near_of_no nij))
      exact e.not_ge (by simpa using e'.le)

/-! ## The uniform margin on a grid -/

private theorem margin_reach {a b n : ℝ} (hn : 0 < n) (k : ℤ)
    (hu : 1 ≤ n*a + n*b - n*k) (hv : 1 ≤ n*a - n*b + n*k) :
    |b - ↑(round b)| + 1/n ≤ a := by
  rw [← mul_le_mul_iff_right₀ hn, mul_add, mul_div_cancel₀ _ hn.ne']
  have hle := mul_le_mul_of_nonneg_left (round_le b k) hn.le
  refine le_trans (add_le_add_left hle _) ?_
  rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, ← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

private theorem margin_apart {a b n : ℝ} (hn : 0 < n)
    (hu : 1-n ≤ n*a + n*b) (hu' : n*a + n*b ≤ -1)
    (hv : 1 ≤ n*a - n*b) (hv' : n*a - n*b ≤ n-1) :
    |a| + 1/n ≤ |b - ↑(round b)| := by
  rw [← mul_le_mul_iff_right₀ hn, mul_add, mul_div_cancel₀ _ hn.ne']
  have ab (x : ℝ) : n*|x| = |n*x| := by rw [abs_mul, abs_of_pos hn]
  rw [ab, ab, ← le_sub_iff_add_le, abs_le]
  rcases le_or_gt 0 (round b) with hz | hz
  · have h : (0 : ℝ) ≤ ↑(round b) := by exact_mod_cast hz
    have h' := mul_nonneg hn.le h
    have h'' := neg_le_abs (n * (b - ↑(round b)))
    constructor <;> linarith
  · have h : (round b : ℝ) ≤ -1 := by exact_mod_cast (show round b ≤ -1 by omega)
    have h' := mul_le_mul_of_nonneg_left h hn.le
    have h'' := le_abs_self (n * (b - ↑(round b)))
    constructor <;> linarith

/-- A circle of circumference one. Both clocks and positions are in ticks of
`1/(2n)` and every required strict comparison has slack at least `1/n`. -/
def Grid (r : E → E → Prop) : Prop :=
  ∃ T X : E → ℤ, let n : ℝ := Nat.card E
    let t := fun i => (T i : ℝ) / (2*n)
    let x := fun i => ((X i : ℝ) / (2*n) : ℝ)
    let d := fun i j => dist (↑(x i) : AddCircle (1 : ℝ)) (↑(x j))
    (∀ i j, r i j → d i j + 1/n ≤ t j - t i) ∧
    ∀ i j, i ≠ j → ¬ r i j → ¬ r j i → |t j - t i| + 1/n ≤ d i j

omit [Finite E] [IsStrictOrder E r] in
private theorem Shi.grid {w : E → ℤ} (h : Shi r f w) : Grid r := by
  let N : ℤ := Nat.card E
  let n : ℝ := Nat.card E
  let u := fun i => ((f i).rev.val : ℤ)
  have small (i) : 0 ≤ u i ∧ u i < N := by
    unfold u N
    exact ⟨by omega, by exact_mod_cast (f i).rev.isLt⟩
  have less (i j) : u i < u j ↔ f j < f i := by
    unfold u
    exact (Int.ofNat_lt).trans Fin.rev_lt_rev
  have posn (i : E) : 0 < n := by
    unfold n
    have := (f i).isLt
    exact_mod_cast (show 0 < Nat.card E by omega)
  let T := fun i => u i + w i
  let X := fun i => u i - w i
  let t := fun i => (T i : ℝ) / (2*n)
  let x := fun i => (X i : ℝ) / (2*n)
  let d := fun i j => dist (↑(x i) : AddCircle (1 : ℝ)) (↑(x j))
  have hd (i j) : d i j = |(x j - x i) - ↑(round (x j - x i))| := by
    unfold d
    rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hu (i j) : n*(t j - t i) + n*(x j - x i) = (u j : ℝ) - u i := by
    have hn := (posn i).ne'
    unfold t x T X
    push_cast
    field_simp
    ring
  have hw (i j) : n*(t j - t i) - n*(x j - x i) = (w j : ℝ) - w i := by
    have hn := (posn i).ne'
    unfold t x T X
    push_cast
    field_simp
    ring
  have hn' : (N : ℝ) = n := by simp [N, n]
  have inc : ∀ i j, i ≠ j → ¬r i j → w i < w j → |t j - t i| + 1/n ≤ d i j := by
    intro i j hne nij hij
    have hne' : w i + N ≠ w j := by
      intro e
      apply hne
      apply h.residues
      change w i % N = w j % N
      rw [← e, Int.add_emod_right]
    have h₁ : u j < u i := by
      rcases lt_or_gt_of_ne (f.injective.ne hne) with e | e
      · exact (less j i).mpr e
      · exact (nij ((h.cmp _ _).mpr (Or.inl ⟨e, hij⟩))).elim
    have h₂ : w j < w i + N :=
      (le_of_not_gt (fun e => nij ((h.cmp _ _).mpr (Or.inr e)))).lt_of_ne hne'.symm
    rw [hd]
    apply margin_apart (posn i)
    · rw [hu, ← hn']
      exact_mod_cast (show 1 - N ≤ u j - u i by have := small i; have := small j; omega)
    · rw [hu]
      exact_mod_cast (show u j - u i ≤ -1 by omega)
    · rw [hw]
      exact_mod_cast (show 1 ≤ w j - w i by omega)
    · rw [hw, ← hn']
      exact_mod_cast (show w j - w i ≤ N - 1 by omega)
  refine ⟨T, X, ?_, ?_⟩
  · intro i j rij
    change d i j + 1/n ≤ t j - t i
    rw [hd]
    rcases (h.cmp i j).mp rij with ⟨h'₁, h'₂⟩ | h'
    · have h₁ := (less i j).mpr h'₁
      apply margin_reach (posn i) 0
      · rw [hu, Int.cast_zero, mul_zero, sub_zero]
        exact_mod_cast (show 1 ≤ u j - u i by omega)
      · rw [hw, Int.cast_zero, mul_zero, add_zero]
        exact_mod_cast (show 1 ≤ w j - w i by omega)
    · change w i + N < w j at h'
      apply margin_reach (posn i) (-1)
      · rw [hu, ← hn']
        exact_mod_cast (show 1 ≤ u j - u i - N*(-1) by have := small i; have := small j; omega)
      · rw [hw, ← hn']
        exact_mod_cast (show 1 ≤ w j - w i + N*(-1) by omega)
  · intro i j hne nij nji
    change |t j - t i| + 1/n ≤ d i j
    have : w i ≠ w j := fun e => hne (h.residues (congrArg (fun a => a % N) e))
    rcases lt_or_gt_of_ne this with hij | hji
    · exact inc i j hne nij hij
    · unfold d
      rw [abs_sub_comm, dist_comm]
      exact inc j i hne.symm nji hji

omit [IsStrictOrder E r] in
theorem Grid.occurs (h : Grid r) : OccursOver (AddCircle (1 : ℝ)) r := by
  obtain ⟨T, X, h₁, h₂⟩ := h
  let n : ℝ := Nat.card E
  have hpos (i : E) : 0 < 1/n := by
    have : Nonempty E := ⟨i⟩
    have : 0 < Nat.card E := Nat.card_pos
    unfold n
    positivity
  exact ⟨fun i => (T i : ℝ) / (2*n), fun i => ↑((X i : ℝ) / (2*n)),
    fun i j e => lt_of_lt_of_le (lt_add_of_pos_right _ (hpos i)) (h₁ i j e),
    fun i j ne e e' => lt_of_lt_of_le (lt_add_of_pos_right _ (hpos i)) (h₂ i j ne e e')⟩

theorem shi_iff : OccursOver (AddCircle (1 : ℝ)) r ↔ ∃ f w, Shi r f w :=
  ⟨fun e => let ⟨_, h⟩ := necessary e; h.shi, fun ⟨_, _, h⟩ => h.grid.occurs⟩

theorem grid_iff : OccursOver (AddCircle (1 : ℝ)) r ↔ Grid r :=
  ⟨fun e => let ⟨_, _, h⟩ := shi_iff.mp e; h.grid, Grid.occurs⟩

end PhysicalMemory.CircleOrders
