module

public import PhysicalMemory.Moving
public import PhysicalMemory.Pattern
public import PhysicalMemory.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bodies that never rest

The world of all curves in a metric space that are slower than signals, without the condition that a body rests before
some time and after some time. Some signals may not arrive. The same patterns occur as in `W(X)`, so the same outcomes
are possible. In a bounded space all signals arrive. An example of a signal that does not arrive is one sent to a body
with uniform acceleration.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Classical

/-- A curve slower than signals. -/
structure Curve (X : Type) [MetricSpace X] where
  pos : ℝ → X
  slow : ∀ s t, s ≠ t → dist (pos s) (pos t) < |t - s|

variable {X : Type} [MetricSpace X]

namespace Curve

variable (c c' c'' : Curve X)

theorem slow' {s t : ℝ} (h : s < t) : dist (c.pos s) (c.pos t) < t - s :=
  (c.slow s t h.ne).trans_eq (abs_of_pos (sub_pos.2 h))

theorem continuous : Continuous c.pos := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
  by_cases h : s = t
  · subst h; simp
  · exact (c.slow s t h).le

/-- The signal that `c` sends at the time `s` is at `c'` at the time `t`. -/
def Arrives (s t : ℝ) : Prop := t - s = dist (c.pos s) (c'.pos t)

variable {c c' c''}

/-- A signal arrives by `t` if it does not have to be faster than signals to do so. -/
theorem exists_arrives_le {s t : ℝ} (h : dist (c.pos s) (c'.pos t) ≤ t - s) : ∃ u ≤ t, c.Arrives c' s u := by
  have hc : Continuous fun u => u - dist (c.pos s) (c'.pos u) := continuous_id.sub (continuous_const.dist c'.continuous)
  have h0 : s ≤ t := by linarith [dist_nonneg (x := c.pos s) (y := c'.pos t)]
  obtain ⟨u, hu, h1⟩ := intermediate_value_Icc h0 hc.continuousOn
    (show s ∈ Icc _ _ from ⟨by linarith [dist_nonneg (x := c.pos s) (y := c'.pos s)], by linarith⟩)
  have h1 : u - dist (c.pos s) (c'.pos u) = s := h1
  exact ⟨u, hu.2, by unfold Arrives; linarith⟩

/-- In the other direction of time: when a signal that is at `c'` at the time `t` was sent. -/
theorem exists_ge_arrives {s t : ℝ} (h : dist (c.pos s) (c'.pos t) ≤ t - s) : ∃ u ≥ s, c.Arrives c' u t := by
  have hc : Continuous fun u => u + dist (c.pos u) (c'.pos t) := continuous_id.add (c.continuous.dist continuous_const)
  have h0 : s ≤ t := by linarith [dist_nonneg (x := c.pos s) (y := c'.pos t)]
  obtain ⟨u, hu, h1⟩ := intermediate_value_Icc h0 hc.continuousOn
    (show t ∈ Icc _ _ from ⟨by linarith, by linarith [dist_nonneg (x := c.pos t) (y := c'.pos t)]⟩)
  have h1 : u + dist (c.pos u) (c'.pos t) = t := h1
  exact ⟨u, hu.1, by unfold Arrives; linarith⟩

/-- A signal sent earlier, or awaited later, needs less than the speed of signals. -/
theorem Arrives.lt_of_lt {s t s' t' : ℝ} (h : c.Arrives c' s t) (hs : s' ≤ s) (ht : t ≤ t') (hne : s' < s ∨ t < t') :
    dist (c.pos s') (c'.pos t') < t' - s' := by
  have h1 := dist_triangle4 (c.pos s') (c.pos s) (c'.pos t) (c'.pos t')
  have h : t - s = dist (c.pos s) (c'.pos t) := h
  have h2 : dist (c.pos s') (c.pos s) ≤ s - s' := by
    rcases hs.eq_or_lt with rfl | hs
    · simp
    · exact (c.slow' hs).le
  have h3 : dist (c'.pos t) (c'.pos t') ≤ t' - t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · exact (c'.slow' ht).le
  rcases hne with hne | hne
  · linarith [c.slow' hne]
  · linarith [c'.slow' hne]

theorem Arrives.unique {s t t' : ℝ} (h : c.Arrives c' s t) (h' : c.Arrives c' s t') : t = t' := by
  rcases lt_trichotomy t t' with hlt | h1 | hlt
  · exact absurd (h.lt_of_lt le_rfl hlt.le (.inr hlt)) (show t' - s = _ from h').not_gt.elim
  · exact h1
  · exact absurd (h'.lt_of_lt le_rfl hlt.le (.inr hlt)) (show t - s = _ from h).not_gt.elim

variable (c c')

/-- The time of arrival, or `⊤` if the signal does not arrive. -/
noncomputable def arrive (s : (univ : Set ℝ)) : WithTop (univ : Set ℝ) :=
  if h : ∃ t, c.Arrives c' s t then ((⟨h.choose, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) else ⊤

variable {c c'}

theorem arrive_eq_iff {s t : (univ : Set ℝ)} : c.arrive c' s = t ↔ c.Arrives c' s t := by
  unfold arrive
  split_ifs with h
  · rw [WithTop.coe_inj]
    exact ⟨fun h' => h' ▸ h.choose_spec, fun h' => Subtype.ext (h.choose_spec.unique h')⟩
  · exact ⟨fun h' => absurd h' WithTop.top_ne_coe, fun h' => absurd ⟨_, h'⟩ h⟩

theorem Arrives.arrive_eq {s : (univ : Set ℝ)} {t : ℝ} (h : c.Arrives c' s t) :
    c.arrive c' s = ((⟨t, trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ)) :=
  arrive_eq_iff.2 h

theorem arrive_ne_top_iff {s : (univ : Set ℝ)} : c.arrive c' s ≠ ⊤ ↔ ∃ t, c.Arrives c' s t := by
  rw [WithTop.ne_top_iff_exists]
  exact ⟨fun ⟨t, h⟩ => ⟨t, arrive_eq_iff.1 h.symm⟩, fun ⟨t, h⟩ => ⟨⟨t, trivial⟩, (arrive_eq_iff.2 h).symm⟩⟩

theorem arrive_lt_iff {s t : (univ : Set ℝ)} : c.arrive c' s < t ↔ dist (c.pos s) (c'.pos t) < t - s := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 h.ne_top
    rw [← hu] at h
    have h1 : u < t := WithTop.coe_lt_coe.1 h
    have h1 : (u : ℝ) < t := h1
    exact (arrive_eq_iff.1 hu.symm).lt_of_lt le_rfl h1.le (.inr h1)
  · intro h
    obtain ⟨u, hu, h1⟩ := exists_arrives_le h.le
    rw [h1.arrive_eq]
    refine WithTop.coe_lt_coe.2 (lt_of_le_of_ne hu fun h2 => ?_)
    have h1 : u - s = dist (c.pos s) (c'.pos u) := h1
    have h2 : u = t := congrArg Subtype.val h2
    rw [h2] at h1; linarith

theorem lt_arrive_iff {s t : (univ : Set ℝ)} : t < c.arrive c' s ↔ (t : ℝ) - s < dist (c.pos s) (c'.pos t) := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨u, hu, h1⟩ := exists_arrives_le h'
    rw [h1.arrive_eq] at h
    exact (WithTop.coe_lt_coe.1 h).not_ge hu
  · intro h
    refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun h' => ?_
    · linarith [arrive_lt_iff.1 h']
    · have h' : (t : ℝ) - s = _ := arrive_eq_iff.1 h'.symm
      linarith

theorem isArrival : IsArrival (c.arrive c') where
  isLowerSet_dom s s' hs h := by
    obtain ⟨t, h⟩ := arrive_ne_top_iff.1 h
    rcases (show (s' : ℝ) ≤ s from hs).eq_or_lt with h1 | h1
    · exact arrive_ne_top_iff.2 ⟨t, h1 ▸ h⟩
    · obtain ⟨u, -, h2⟩ := exists_arrives_le (h.lt_of_lt h1.le le_rfl (.inl h1)).le
      exact arrive_ne_top_iff.2 ⟨u, h2⟩
  isOpen_dom := by
    refine isOpen_iff_mem_nhds.2 fun s h => ?_
    obtain ⟨t, h⟩ := arrive_ne_top_iff.1 h
    have h1 := h.lt_of_lt le_rfl (le_add_of_nonneg_right zero_le_one) (.inr (lt_add_one t))
    have h2 : Continuous fun u : (univ : Set ℝ) => dist (c.pos u) (c'.pos (t + 1)) :=
      (c.continuous.comp continuous_subtypeVal).dist continuous_const
    filter_upwards [h2.continuousAt.eventually_lt
      (continuous_const.sub continuous_subtypeVal).continuousAt h1] with u hu
    obtain ⟨w, -, hw⟩ := exists_arrives_le hu.le
    exact arrive_ne_top_iff.2 ⟨w, hw⟩
  strictMonoOn s _ t ht h := by
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 ht
    rw [← hu]
    exact arrive_lt_iff.2 ((arrive_eq_iff.1 hu.symm).lt_of_lt (le_of_lt h) le_rfl (.inl h))
  isUpperSet_ran t t' ht := by
    rintro ⟨s, h⟩
    have h := arrive_eq_iff.1 h
    rcases (show (t : ℝ) ≤ t' from ht).eq_or_lt with h1 | h1
    · exact ⟨s, arrive_eq_iff.2 (h1 ▸ h)⟩
    · obtain ⟨u, -, h2⟩ := exists_ge_arrives (h.lt_of_lt le_rfl h1.le (.inr h1)).le
      exact ⟨⟨u, trivial⟩, arrive_eq_iff.2 h2⟩
  isOpen_ran := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro t ⟨s, h⟩
    have h1 := (arrive_eq_iff.1 h).lt_of_lt (s' := s - 1) (by linarith) le_rfl (.inl (by linarith))
    have h2 : Continuous fun u : (univ : Set ℝ) => dist (c.pos (s - 1)) (c'.pos u) :=
      continuous_const.dist (c'.continuous.comp continuous_subtypeVal)
    filter_upwards [h2.continuousAt.eventually_lt
      (continuous_subtypeVal.sub continuous_const).continuousAt h1] with u hu
    obtain ⟨w, -, hw⟩ := exists_ge_arrives hu.le
    exact ⟨⟨w, trivial⟩, arrive_eq_iff.2 hw⟩

end Curve

/-- The world of all curves in `X` slower than signals. -/
noncomputable def World.curves (X : Type) [MetricSpace X] [h : Nonempty X] : World where
  Line := Curve X
  nonempty := h.map fun x => ⟨fun _ => x, fun s t h => by rw [dist_self]; exact abs_pos.2 (sub_ne_zero.2 h.symm)⟩
  clock _ := univ
  clock_isOpen _ := isOpen_univ
  clock_ordConnected _ := ordConnected_univ
  clock_nonempty _ := univ_nonempty
  arr c c' := c.arrive c'
  arr_self c s := Curve.arrive_eq_iff.2 (show (s : ℝ) - s = _ by simp)
  arr_isArrival _ _ := Curve.isArrival
  relay c c' c'' s t h := by
    have h := Curve.arrive_eq_iff.1 h
    refine le_of_forall_gt fun u hu => ?_
    by_cases hu' : u = ⊤
    · by_cases h1 : c'.arrive c'' t = ⊤
      · rw [h1, hu'] at hu; exact absurd hu (lt_irrefl _)
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 h1
      have h2 : (w : ℝ) - t = _ := Curve.arrive_eq_iff.1 hw.symm
      have h3 := dist_triangle (c.pos s) (c'.pos t) (c''.pos w)
      have h : (t : ℝ) - s = _ := h
      obtain ⟨v, -, hv⟩ := Curve.exists_arrives_le (c := c) (c' := c'') (s := s) (t := w) (by linarith)
      rw [hu', hv.arrive_eq]
      exact WithTop.coe_lt_top _
    · obtain ⟨w, rfl⟩ := WithTop.ne_top_iff_exists.1 hu'
      have h2 := Curve.arrive_lt_iff.1 hu
      have h3 := dist_triangle (c.pos s) (c'.pos t) (c''.pos w)
      have h : (t : ℝ) - s = _ := h
      exact Curve.arrive_lt_iff.2 (by linarith)

/-- A body follows a curve between two times, and rests before and after. -/
noncomputable def Curve.clip (c : Curve X) (a b : ℝ) : Body X where
  pos t := c.pos (max a (min b t))
  slow s t h := by
    have h0 : |max a (min b t) - max a (min b s)| ≤ |t - s| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    by_cases h1 : max a (min b s) = max a (min b t)
    · rw [h1, dist_self]; exact abs_pos.2 (sub_ne_zero.2 h.symm)
    · exact (c.slow _ _ h1).trans_le h0
  rest_before := ⟨a, fun t ht => by
    rw [max_eq_left ((min_le_right _ _).trans ht), max_eq_left (min_le_right _ _)]⟩
  rest_after := ⟨b, fun t ht => by rw [min_eq_left ht, min_self]⟩

theorem Curve.clip_pos (c : Curve X) {a b t : ℝ} (h : a ≤ t) (h' : t ≤ b) : (c.clip a b).pos t = c.pos t := by
  change c.pos (max a (min b t)) = _
  rw [min_eq_right h', max_eq_right h]

/-- Only finitely many times matter for a pattern, so bodies can rest before and after them. -/
theorem occurs_curves_iff [Nonempty X] (Q : Pattern) : Occurs Q (World.curves X) ↔ Occurs Q (World.moving X) := by
  have hle : ∀ {s t : (univ : Set ℝ)}, (s : WithTop (univ : Set ℝ)) < t ↔ (s : ℝ) < t := WithTop.coe_lt_coe
  constructor
  · rintro ⟨O⟩
    let c : Q.Chain → Curve X := O.line
    let t : Q.Event → ℝ := fun e => (O.time e : (univ : Set ℝ))
    obtain ⟨b, hb⟩ := (finite_range t).bddAbove
    obtain ⟨a, ha⟩ := (finite_range t).bddBelow
    have hp : ∀ k e, ((c k).clip a b).pos (t e) = (c k).pos (t e) := fun k e =>
      (c k).clip_pos (ha ⟨e, rfl⟩) (hb ⟨e, rfl⟩)
    refine ⟨⟨fun k => (c k).clip a b, fun e => ⟨t e, trivial⟩, O.time_lt, fun e f h => ?_, fun e f h => ?_⟩⟩
    · refine (hle (s := ⟨_, trivial⟩) (t := ⟨t f, trivial⟩)).2 ((Body.arrive_lt_iff _ _).2 ?_)
      rw [hp, hp]
      exact Curve.arrive_lt_iff.1 (O.reaches e f h)
    · refine (hle (s := ⟨t f, trivial⟩) (t := ⟨_, trivial⟩)).2 ((Body.lt_arrive_iff _ _).2 ?_)
      rw [hp, hp]
      exact Curve.lt_arrive_iff.1 (O.misses e f h)
  · rintro ⟨O⟩
    let c : Q.Chain → Body X := O.line
    let c' : Q.Chain → Curve X := fun k => ⟨(c k).pos, (c k).slow⟩
    let t : Q.Event → (univ : Set ℝ) := O.time
    refine ⟨⟨c', t, O.time_lt, fun e f h => ?_, fun e f h => ?_⟩⟩
    · refine (Curve.arrive_lt_iff (c := c' (Q.chain e)) (c' := c' (Q.chain f)) (s := t e) (t := t f)).2 ?_
      exact (Body.arrive_lt_iff _ _).1 (hle.1 (O.reaches e f h))
    · refine (Curve.lt_arrive_iff (c := c' (Q.chain e)) (c' := c' (Q.chain f)) (s := t e) (t := t f)).2 ?_
      exact (Body.lt_arrive_iff _ _).1 (hle.1 (O.misses e f h))

theorem possible_curves_iff [Nonempty X] (P : Program) (v : P.Op → ℕ) :
    Possible (World.curves X) P v ↔ Possible (World.moving X) P v :=
  ⟨possible_imp_iff_occurs_imp.2 (fun Q => (occurs_curves_iff Q).1) P v,
    possible_imp_iff_occurs_imp.2 (fun Q => (occurs_curves_iff Q).2) P v⟩

/-- In a compact space all signals arrive. -/
theorem Curve.arrive_ne_top [CompactSpace X] (c c' : Curve X) (s : (univ : Set ℝ)) : c.arrive c' s ≠ ⊤ := by
  have h : dist (c.pos s) (c'.pos (s + Metric.diam (univ : Set X))) ≤ s + Metric.diam (univ : Set X) - s := by
    rw [add_sub_cancel_left]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial
  obtain ⟨u, -, h⟩ := exists_arrives_le h
  exact arrive_ne_top_iff.2 ⟨u, h⟩

/-- The body on a line with the place `√(1 + t²)` at the time `t` has uniform acceleration. -/
noncomputable def accelerated : Curve ℝ where
  pos t := √(1 + t ^ 2)
  slow s t h := by
    have hs : |s| < √(1 + s ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    have ht : |t| < √(1 + t ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    have hs' := Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity)
    have ht' := Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)
    have h0 : 0 < √(1 + s ^ 2) + √(1 + t ^ 2) := by linarith [abs_nonneg s, abs_nonneg t]
    have h1 : (√(1 + s ^ 2) - √(1 + t ^ 2)) * (√(1 + s ^ 2) + √(1 + t ^ 2)) = (s - t) * (s + t) := by nlinarith
    have h2 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 h)
    have h3 : |s + t| < √(1 + s ^ 2) + √(1 + t ^ 2) := (abs_add_le s t).trans_lt (add_lt_add hs ht)
    rw [Real.dist_eq, abs_sub_comm t s]
    refine lt_of_mul_lt_mul_right ?_ h0.le
    calc |√(1 + s ^ 2) - √(1 + t ^ 2)| * (√(1 + s ^ 2) + √(1 + t ^ 2)) = |s - t| * |s + t| := by
          rw [← abs_mul, ← h1, abs_mul, abs_of_pos h0]
      _ < _ := mul_lt_mul_of_pos_left h3 h2

/-- The signals that a body at rest sends from the time `0` on never arrive at the accelerated one, and the earlier
ones do. -/
theorem arrive_accelerated (c : Curve ℝ) (hc : ∀ t, c.pos t = 0) (s : (univ : Set ℝ)) :
    c.arrive accelerated s = ⊤ ↔ 0 ≤ (s : ℝ) := by
  have key : ∀ t : ℝ, c.Arrives accelerated s t ↔ t - s = √(1 + t ^ 2) := fun t => by
    unfold Curve.Arrives
    rw [hc, Real.dist_eq, zero_sub, abs_neg]
    change _ = |√(1 + t ^ 2)| ↔ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← not_iff_not, ← ne_eq, Curve.arrive_ne_top_iff, not_le]
  simp only [key]
  constructor
  · rintro ⟨t, h⟩
    have : |t| < √(1 + t ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    linarith [le_abs_self t]
  · intro hs
    refine ⟨((s : ℝ) - 1 / s) / 2, ?_⟩
    have h1 : (s : ℝ) / s = 1 := div_self hs.ne
    have h2 : 1 + (((s : ℝ) - 1 / s) / 2) ^ 2 = (-((s : ℝ) + 1 / s) / 2) ^ 2 := by
      have h4 : (s : ℝ) * (1 / s) = 1 := by rw [mul_one_div]; exact h1
      linear_combination -h4
    have h3 : 1 / (s : ℝ) < 0 := one_div_neg.2 hs
    rw [h2, Real.sqrt_sq (by linarith)]; ring

end PhysicalMemory
