module

public import PhysicalMemory.Greatest
public import PhysicalMemory.AtWriter
public import PhysicalMemory.Moving

/-!
# Orders over a space

Section 7 of the memory paper up to Corollary 7.3. The patterns of `W(X)` are determined by the finite partial
orders of events over `X`, for every metric space `X` in which any two points are joined by a shortest path.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- Any two points are joined by a path whose length is their distance. -/
def ShortestPaths (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |t - s|

/-- The strict order `r` occurs over `X`: its elements can be placed at events `(t e, x e)` such that a signal can
arrive early from one to another exactly if they are in this order, and never exactly in time. -/
def OccursOver (X : Type) [MetricSpace X] {E : Type} (r : E → E → Prop) : Prop :=
  ∃ (t : E → ℝ) (x : E → X), (∀ e f, r e f → dist (x e) (x f) < t f - t e) ∧
    ∀ e f, e ≠ f → ¬ r e f → ¬ r f e → |t f - t e| < dist (x e) (x f)

variable {X : Type} [MetricSpace X]

/-- A body that follows `c` until `a` and then `p`. -/
noncomputable def Body.glue (c : Body X) (a : ℝ) (p : ℝ → X) (hp : p a = c.pos a)
    (slow : ∀ s t, a ≤ s → s < t → dist (p s) (p t) < t - s) (rest : ∃ b, ∀ t ≥ b, p t = p b) : Body X where
  pos t := if t ≤ a then c.pos t else p t
  slow := by
    have key : ∀ s t, s < t → dist (if s ≤ a then c.pos s else p s) (if t ≤ a then c.pos t else p t) < t - s := by
      intro s t h
      by_cases ht : t ≤ a
      · rw [ite_eq_left (h.le.trans ht), ite_eq_left ht]
        exact (c.slow s t h.ne).trans_eq (abs_of_pos (sub_pos.2 h))
      · have ht' := not_le.1 ht
        rw [ite_eq_right ht]
        by_cases hs : s ≤ a
        · rw [ite_eq_left hs]
          have h1 := c.dist_le s a
          rw [abs_of_nonneg (sub_nonneg.2 hs), ← hp] at h1
          have h2 := slow a t le_rfl ht'
          have h3 := dist_triangle (c.pos s) (p a) (p t)
          linarith
        · rw [ite_eq_right hs]; exact slow s t (not_le.1 hs).le h
    intro s t h
    rcases h.lt_or_gt with h | h
    · rw [abs_of_pos (sub_pos.2 h)]; exact key s t h
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h), dist_comm]; exact key t s h
  rest_before := by
    obtain ⟨b, hb⟩ := c.rest_before
    refine ⟨min a b, fun t ht => ?_⟩
    rw [ite_eq_left (ht.trans (min_le_left _ _)), ite_eq_left (min_le_left _ _), hb t (ht.trans (min_le_right _ _)),
      hb _ (min_le_right _ _)]
  rest_after := by
    obtain ⟨b, hb⟩ := rest
    refine ⟨max (a + 1) b, fun t ht => ?_⟩
    have h1 : a < max (a + 1) b := (lt_add_one a).trans_le (le_max_left _ _)
    rw [ite_eq_right (h1.trans_le ht).not_ge, ite_eq_right h1.not_ge, hb t ((le_max_right _ _).trans ht),
      hb _ (le_max_right _ _)]

/-- A body can go through finitely many events, if a signal arrives early from each to the later ones. -/
theorem exists_body_through (hX : ShortestPaths X) [Nonempty X] {ι : Type*} [Finite ι] (t : ι → ℝ) (x : ι → X)
    (h : ∀ i j, t i < t j → dist (x i) (x j) < t j - t i) (h' : ∀ i j, t i = t j → x i = x j) :
    ∃ c : Body X, ∀ i, c.pos (t i) = x i := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ c : Body X, (∀ i ∈ s, c.pos (t i) = x i) ∧
      ∀ a, (∀ i ∈ s, t i ≤ a) → ∀ u ≥ a, c.pos u = c.pos a by
    obtain ⟨c, hc, -⟩ := H Finset.univ
    exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on_max_value t with
  | empty => exact ⟨.atRest (Classical.arbitrary X), by simp, fun _ _ _ _ => rfl⟩
  | insert j s _ hj ih =>
    obtain ⟨c, hc, hrest⟩ := ih
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨.atRest (x j), by simp [Body.atRest], fun _ _ _ _ => rfl⟩
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image t hs
    rcases (hj m hm).lt_or_eq with hlt | heq
    · obtain ⟨γ, h0, h1, hγ⟩ := hX (x m) (x j)
      set d := dist (x m) (x j) with hd
      have hd0 : 0 ≤ d := dist_nonneg
      have hT : 0 < t j - t m := sub_pos.2 hlt
      have hv : d / (t j - t m) < 1 := (div_lt_one hT).2 (h m j hlt)
      have hv0 : 0 ≤ d / (t j - t m) := by positivity
      set w := d / (t j - t m) with hw
      have hwT : w * (t j - t m) = d := div_mul_cancel₀ _ hT.ne'
      let q : ℝ → ℝ := fun u => min d (w * (u - t m))
      have hq : ∀ u, t m ≤ u → q u ∈ Icc 0 d := fun u hu =>
        ⟨le_min hd0 (mul_nonneg hv0 (sub_nonneg.2 hu)), min_le_left _ _⟩
      have hqm : q (t m) = 0 := by simp only [q]; rw [sub_self, mul_zero]; exact min_eq_right hd0
      have hqj : ∀ u, t j ≤ u → q u = d := fun u hu => min_eq_left (by nlinarith)
      let c' := c.glue (t m) (fun u => γ (q u)) (by simp only [hqm]; rw [h0, hc m hm])
        (fun u u' hu huu' => by
          rw [hγ _ (hq u hu) _ (hq u' (hu.trans huu'.le))]
          have h2 : |q u' - q u| ≤ |w * (u' - t m) - w * (u - t m)| := by
            refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
            simp
          refine h2.trans_lt ?_
          rw [← mul_sub, abs_of_nonneg (mul_nonneg hv0 (by linarith))]
          nlinarith)
        ⟨t j, fun u hu => by simp only [hqj u hu, hqj _ le_rfl]⟩
      have hc' : ∀ u, t j ≤ u → c'.pos u = x j := fun u hu => by
        change (if u ≤ t m then c.pos u else γ (q u)) = x j
        rw [ite_eq_right (hlt.trans_le hu).not_ge, hqj u hu, h1]
      refine ⟨c', fun i hi => ?_, fun a ha u hu => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hc' _ le_rfl
        · change (if t i ≤ t m then c.pos (t i) else γ (q (t i))) = x i
          rw [ite_eq_left (hmax i hi)]; exact hc i hi
      · have h2 := ha j (Finset.mem_insert_self _ _)
        rw [hc' a h2, hc' u (h2.trans hu)]
    · refine ⟨c, fun i hi => ?_, fun a ha => hrest a fun i hi => ha i (Finset.mem_insert_of_mem hi)⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← heq, hc m hm, h' m _ heq]
      · exact hc i hi

/-- Proposition 7.1. The order `r` of the events extends that of every chain. -/
theorem occurs_moving_iff (hX : ShortestPaths X) [Nonempty X] (Q : Pattern) :
    Occurs Q (World.moving X) ↔ ∃ r : Q.Event → Q.Event → Prop, IsStrictOrder Q.Event r ∧ OccursOver X r ∧
      (∀ e f, Q.chain e = Q.chain f → e < f → r e f) ∧ (∀ e f, Q.Reaches e f → r e f) ∧
        ∀ e f, Q.Misses e f → ¬ r e f := by
  classical
  have hle : ∀ {s t : (univ : Set ℝ)}, (s : WithTop (univ : Set ℝ)) < t ↔ (s : ℝ) < t := WithTop.coe_lt_coe
  constructor
  · intro h
    obtain ⟨O, hgen⟩ := h.exists_generic
    let c : Q.Chain → Body X := O.line
    let t : Q.Event → ℝ := fun e => (O.time e : (univ : Set ℝ))
    let x : Q.Event → X := fun e => (c (Q.chain e)).pos (t e)
    have hlt : ∀ e f, (World.moving X).arr _ (O.line (Q.chain f)) (O.time e) < O.time f ↔
        dist (x e) (x f) < t f - t e := by
      intro e f
      refine Iff.trans (hle (s := ⟨(c (Q.chain e)).arrive (c (Q.chain f)) (t e), trivial⟩) (t := O.time f)) ?_
      exact (c (Q.chain e)).arrive_lt_iff (c (Q.chain f))
    have hgen' : ∀ e f, e ≠ f → dist (x e) (x f) ≠ t f - t e := fun e f hef h =>
      hgen e f hef (congrArg (fun s : (univ : Set ℝ) => (s : WithTop (univ : Set ℝ)))
        (Subtype.ext (((c (Q.chain e)).arrive_eq_iff (c (Q.chain f))).2 h.symm)))
    refine ⟨fun e f => dist (x e) (x f) < t f - t e, ?_, ⟨t, x, fun _ _ => id, fun e f hef h1 h2 => ?_⟩,
      fun e f hc h => ?_, fun e f h => (hlt e f).1 (O.reaches e f h),
      fun e f h h' => (O.misses e f h).not_gt ((hlt e f).2 h')⟩
    · exact { irrefl := fun e h => by simp at h
              trans := fun e f g h h' => by have := dist_triangle (x e) (x f) (x g); linarith }
    · have h3 := lt_of_le_of_ne (not_lt.1 h1) (hgen' e f hef).symm
      have h4 := lt_of_le_of_ne (not_lt.1 h2) (hgen' f e hef.symm).symm
      rw [dist_comm] at h4
      exact abs_lt.2 ⟨by linarith, h3⟩
    · exact (hlt e f).1 (((World.moving X).arr_lt_iff (congrArg O.line hc)).2 (O.time_lt e f hc h))
  · rintro ⟨r, hr, ⟨t, x, h1, h2⟩, h3, h4, h5⟩
    have h6 : ∀ e f, Q.chain e = Q.chain f → t e < t f → r e f := by
      intro e f hc h
      rcases lt_trichotomy e f with h' | rfl | h'
      · exact h3 e f hc h'
      · exact absurd h (lt_irrefl _)
      · have := h1 f e (h3 f e hc.symm h')
        have := dist_nonneg (x := x f) (y := x e)
        linarith
    have hbody : ∀ k, ∃ c : Body X, ∀ e : {e // Q.chain e = k}, c.pos (t e.1) = x e.1 := fun k =>
      exists_body_through hX (fun e : {e // Q.chain e = k} => t e.1) (fun e => x e.1)
        (fun e f h => h1 _ _ (h6 _ _ (e.2.trans f.2.symm) h)) fun e f h => by
          rcases lt_trichotomy e.1 f.1 with h' | h' | h'
          · have := h1 _ _ (h3 _ _ (e.2.trans f.2.symm) h')
            have := dist_nonneg (x := x e.1) (y := x f.1)
            linarith
          · rw [h']
          · have := h1 _ _ (h3 _ _ (f.2.trans e.2.symm) h')
            have := dist_nonneg (x := x f.1) (y := x e.1)
            linarith
    choose c hc using hbody
    have hc : ∀ e, (c (Q.chain e)).pos (t e) = x e := fun e => hc _ ⟨e, rfl⟩
    refine ⟨⟨fun k => c k, fun e => ⟨t e, trivial⟩, fun e f hq h => ?_, fun e f h => ?_, fun e f h => ?_⟩⟩
    · have := h1 e f (h3 e f hq h)
      have := dist_nonneg (x := x e) (y := x f)
      change t e < t f; linarith
    · refine (hle (s := ⟨(c (Q.chain e)).arrive (c (Q.chain f)) (t e), trivial⟩) (t := ⟨t f, trivial⟩)).2 ?_
      refine ((c (Q.chain e)).arrive_lt_iff _).2 ?_
      rw [hc, hc]; exact h1 e f (h4 e f h)
    · refine (hle (t := ⟨(c (Q.chain e)).arrive (c (Q.chain f)) (t e), trivial⟩) (s := ⟨t f, trivial⟩)).2 ?_
      refine ((c (Q.chain e)).lt_arrive_iff _).2 ?_
      rw [hc, hc]
      have hne : e ≠ f := by rintro rfl; exact Q.misses_ne _ _ h rfl
      by_cases h' : r f e
      · have := h1 f e h'
        have := dist_nonneg (x := x f) (y := x e)
        have := dist_nonneg (x := x e) (y := x f)
        linarith
      · exact (abs_lt.1 (h2 e f hne (h5 e f h) h')).2

/-- Every finite partial order that occurs over `X` occurs over `Y`. -/
def OrdersSubset (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r

variable {Y : Type} [MetricSpace Y] [Nonempty X] [Nonempty Y]

theorem occurs_imp_iff_ordersSubset (hX : ShortestPaths X) (hY : ShortestPaths Y) :
    (∀ Q : Pattern, Occurs Q (World.moving X) → Occurs Q (World.moving Y)) ↔ OrdersSubset X Y := by
  classical
  constructor
  · intro h E _ r hr hE
    let Q : Pattern :=
      { Chain := E
        Event := E
        finite_chain := inferInstance
        finite := inferInstance
        order := linearOrderOfSTO WellOrderingRel
        chain := id
        Reaches := r
        Misses := fun e f => e ≠ f ∧ ¬ r e f
        reaches_ne := by rintro e _ h rfl; exact irrefl_of r e h
        misses_ne := fun _ _ h => h.1 }
    obtain ⟨r', hr', hE', -, h1, h2⟩ := (occurs_moving_iff hY Q).1 (h Q ((occurs_moving_iff hX Q).2
      ⟨r, hr, hE, fun e f hc h => absurd h (by
        cases (show e = f from hc)
        exact (letI : LinearOrder E := Q.order; lt_irrefl e)), fun _ _ => id, fun _ _ h => h.2⟩))
    have : r' = r := by
      funext e f
      refine propext ⟨fun h => ?_, h1 e f⟩
      by_contra hn
      exact h2 e f ⟨by rintro rfl; exact irrefl_of r' e h, hn⟩ h
    exact this ▸ hE'
  · intro h Q hQ
    obtain ⟨r, hr, hE, h'⟩ := (occurs_moving_iff hX Q).1 hQ
    exact (occurs_moving_iff hY Q).2 ⟨r, hr, h _ r hE, h'⟩

/-- Corollary 7.2. -/
theorem possible_imp_iff_ordersSubset (hX : ShortestPaths X) (hY : ShortestPaths Y) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving X) P v → Possible (World.moving Y) P v) ↔
      OrdersSubset X Y :=
  possible_imp_iff_occurs_imp.trans (occurs_imp_iff_ordersSubset hX hY)

/-- `X` and `Y` are isometric up to a constant factor. -/
def Similar (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y

omit [Nonempty X] [Nonempty Y] in
theorem Similar.symm (h : Similar X Y) : Similar Y X := by
  obtain ⟨c, hc, f, hf⟩ := h
  refine ⟨c⁻¹, inv_pos.2 hc, f.symm, fun x y => ?_⟩
  have := hf (f.symm x) (f.symm y)
  rw [f.apply_symm_apply, f.apply_symm_apply] at this
  rw [this, inv_mul_cancel_left₀ hc.ne']

omit [Nonempty X] [Nonempty Y] in
theorem Similar.ordersSubset (h : Similar X Y) : OrdersSubset X Y := by
  obtain ⟨c, hc, f, hf⟩ := h
  rintro E _ r _ ⟨t, x, h1, h2⟩
  refine ⟨fun e => c * t e, fun e => f (x e), fun e g h => ?_, fun e g h h' h'' => ?_⟩
  · rw [hf, ← mul_sub]; exact mul_lt_mul_of_pos_left (h1 e g h) hc
  · rw [hf, ← mul_sub, abs_mul, abs_of_pos hc]; exact mul_lt_mul_of_pos_left (h2 e g h h' h'') hc

/-- Spaces of the same shape have the same outcomes. The converse holds if the orders determine the shape. -/
theorem possible_iff_iff_similar (hX : ShortestPaths X) (hY : ShortestPaths Y)
    (h : OrdersSubset X Y → OrdersSubset Y X → Similar X Y) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible (World.moving X) P v ↔ Possible (World.moving Y) P v) ↔
      Similar X Y := by
  simp only [iff_iff_implies_and_implies (a := Possible _ _ _), forall_and, possible_imp_iff_ordersSubset hX hY,
    possible_imp_iff_ordersSubset hY hX]
  exact ⟨fun ⟨h1, h2⟩ => h h1 h2, fun h => ⟨h.ordersSubset, h.symm.ordersSubset⟩⟩

/-- Corollary 7.3. If the orders determine the shape, then spaces of different shapes are distinguished by a
program with registers at their writers. -/
theorem exists_atWriter_of_not_similar (hX : ShortestPaths X) (hY : ShortestPaths Y)
    (h : OrdersSubset X Y → OrdersSubset Y X → Similar X Y) (hn : ¬ Similar X Y) :
    ∃ (P : Program) (v : P.Op → ℕ), P.SingleWriter ∧ (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧ (∀ r, ∃! i, P.act i = .read r) ∧
      ¬ (PossibleAtWriter (World.moving X) P v ↔ PossibleAtWriter (World.moving Y) P v) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, ¬ (Occurs Q (World.moving X) ↔ Occurs Q (World.moving Y)) := by
    by_contra hQ
    push Not at hQ
    exact hn (h ((occurs_imp_iff_ordersSubset hX hY).1 fun Q => (hQ Q).1)
      ((occurs_imp_iff_ordersSubset hY hX).1 fun Q => (hQ Q).2))
  refine ⟨Q.programAtWriter, Q.intendedAtWriter, Pattern.singleWriter, fun _ _ _ => Pattern.value_eq_one_atWriter,
    Pattern.written_once_atWriter, Pattern.read_once_atWriter, ?_⟩
  rwa [Pattern.possibleAtWriter_iff_occurs, Pattern.possibleAtWriter_iff_occurs]

/-- Corollary 7.3, the last sentence: a program for one direction. -/
theorem exists_atWriter_of_not_ordersSubset (hX : ShortestPaths X) (hY : ShortestPaths Y)
    (h : ¬ OrdersSubset X Y) :
    ∃ (P : Program) (v : P.Op → ℕ), P.SingleWriter ∧ (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ r, ∃! w, P.IsWrite w r) ∧ (∀ r, ∃! i, P.act i = .read r) ∧
      PossibleAtWriter (World.moving X) P v ∧ ¬ PossibleAtWriter (World.moving Y) P v := by
  rw [← occurs_imp_iff_ordersSubset hX hY] at h
  push Not at h
  obtain ⟨Q, h1, h2⟩ := h
  exact ⟨Q.programAtWriter, Q.intendedAtWriter, Pattern.singleWriter, fun _ _ _ => Pattern.value_eq_one_atWriter,
    Pattern.written_once_atWriter, Pattern.read_once_atWriter, Pattern.possibleAtWriter_iff_occurs.2 h1,
    fun h' => h2 (Pattern.possibleAtWriter_iff_occurs.1 h')⟩

end PhysicalMemory
