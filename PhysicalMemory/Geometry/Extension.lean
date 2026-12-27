module

public import PhysicalMemory.Geometry.Events
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Real.Cardinality

/-!
# Extension of a map from a dense set of events

Proposition 6.3 of the geometry paper. A map `f` from a dense set `D` of events of an open set `O` to a space `M` with
two causal relations extends to a continuous injective map of `O`, if it respects the order. The values of the
extension at `p` are the limits of values of `f`. That they are unique is shown with a condition on `X` that says that
it is not one-dimensional at any point.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

/-- The properties (M1)–(M4) of the causal relations of the target, with less than the paper asks in two places. The
space `M` need not be a manifold. In place of (M3) there is `time`: a function that increases strictly on one set
`{C | A ≤ C ≤ B}`, and not on every compact set. It need not be continuous. -/
structure CausalOrder (M : Type*) [TopologicalSpace M] where
  before : M → M → Prop
  le : M → M → Prop
  isOpen_before : IsOpen {x : M × M | before x.1 x.2}
  isClosed_le : IsClosed {x : M × M | le x.1 x.2}
  refl : ∀ A, le A A
  trans : ∀ A B C, le A B → le B C → le A C
  antisymm : ∀ A B, le A B → le B A → A = B
  irrefl : ∀ A, ¬ before A A
  le_of_before : ∀ A B, before A B → le A B
  before_of_le_of_before : ∀ A B C, le A B → before B C → before A C
  before_of_before_of_le : ∀ A B C, before A B → le B C → before A C
  /-- The events after `B` that are not strictly after `A` are on one light ray. -/
  corner : ∀ A B C C', le A B → A ≠ B → le B C → ¬ before A C → le B C' → ¬ before A C' → le C C' ∨ le C' C
  time : ∀ A B, ∃ θ : M → ℝ, ∀ C C', le A C → le C' B → le C C' → C ≠ C' → θ C < θ C'
  isCompact_diamond : ∀ A B, IsCompact {C | le A C ∧ le C B}

/-- Close to every point `x` there are a shortest path through `x` and two points `z` and `z'`, such that neither point
is in line with two points of the path, and the two points are not in line with a point of the path. -/
def Wide (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∀ ρ > 0, ∃ ε > 0, ε < ρ ∧ ∃ (σ : ℝ → X) (z z' : X), σ 0 = x ∧ dist x z < ρ ∧ dist x z' < ρ ∧
    (∀ r ∈ Icc (-ε) ε, ∀ s ∈ Icc (-ε) ε, dist (σ r) (σ s) = |r - s|) ∧
    (∀ r ∈ Icc (-ε) ε, |dist (σ r) z - dist (σ r) z'| < dist z z') ∧
    ∀ r ∈ Icc (-ε) ε, ∀ s ∈ Icc (-ε) ε, r ≠ s → |dist (σ r) z - dist (σ s) z| < |r - s| ∧
      |dist (σ r) z' - dist (σ s) z'| < |r - s|

/-- Two shortest paths from `x` that agree up to `y` lie on one line beyond it. -/
def NonBranching (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ x y z z' : Y, x ≠ y → dist x z = dist x y + dist y z → dist x z' = dist x y + dist y z' →
    |dist y z - dist y z'| = dist z z'

namespace Extension

variable {X : Type*} [MetricSpace X] {M : Type*} [TopologicalSpace M] {f : ℝ × X → M} {D O : Set (ℝ × X)}
  {p q : ℝ × X} {A B P Q : M}

/-- `A` is a limit of values of `f` at events of `D` that tend to `p` and have the property `S`. -/
def Value (f : ℝ × X → M) (D : Set (ℝ × X)) (S : ℝ × X → Prop) (p : ℝ × X) (A : M) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 A, ∃ e ∈ D, e ∈ U ∧ S e ∧ f e ∈ V

/-- The assumptions of the proposition. -/
structure Data (𝒞 : CausalOrder M) (f : ℝ × X → M) (D O : Set (ℝ × X)) : Prop where
  isOpen : IsOpen O
  subset : D ⊆ O
  dense : O ⊆ closure D
  before : ∀ p ∈ D, ∀ q ∈ D, Before p q → 𝒞.before (f p) (f q)
  spacelike : ∀ p ∈ D, ∀ q ∈ D, Spacelike p q → ¬ 𝒞.before (f p) (f q)

/-- The limits from the past and from the future agree. -/
def Regular (f : ℝ × X → M) (D : Set (ℝ × X)) (p : ℝ × X) : Prop :=
  ∃ A, Value f D (Before · p) p A ∧ Value f D (Before p) p A

theorem Value.weaken {S : ℝ × X → Prop} (h : Value f D S p A) : Value f D (fun _ => True) p A := fun U hU V hV =>
  let ⟨e, h1, h2, _, h4⟩ := h U hU V hV; ⟨e, h1, h2, trivial, h4⟩

variable {𝒞 : CausalOrder M}

theorem mem_nhds_before_right (h : 𝒞.before A B) : {C | 𝒞.before A C} ∈ 𝓝 B :=
  (𝒞.isOpen_before.preimage (by fun_prop : Continuous fun x => (A, x))).mem_nhds h

theorem mem_nhds_not_le_right (h : ¬ 𝒞.le A B) : {C | ¬ 𝒞.le A C} ∈ 𝓝 B :=
  (𝒞.isClosed_le.isOpen_compl.preimage (by fun_prop : Continuous fun x => (A, x))).mem_nhds h

theorem mem_nhds_not_le_left (h : ¬ 𝒞.le A B) : {C | ¬ 𝒞.le C B} ∈ 𝓝 A :=
  (𝒞.isClosed_le.isOpen_compl.preimage (by fun_prop : Continuous fun x => (x, B))).mem_nhds h

namespace Data

variable (H : Data 𝒞 f D O)
include H

theorem exists_past (hp : p ∈ O) {U : Set (ℝ × X)} (hU : U ∈ 𝓝 p) : ∃ e ∈ D, e ∈ U ∧ Before e p := by
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 (inter_mem hU (H.isOpen.mem_nhds hp))
  obtain ⟨x, hx, hxp⟩ := exists_before (hVo.mem_nhds hpV)
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := mem_closure_iff_nhds.1 (H.dense (hV hx).2) _
    (inter_mem (hVo.mem_nhds hx) hxp.eventually_left)
  exact ⟨e, h3, (hV h1).1, h2⟩

theorem exists_future (hp : p ∈ O) {U : Set (ℝ × X)} (hU : U ∈ 𝓝 p) : ∃ e ∈ D, e ∈ U ∧ Before p e := by
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 (inter_mem hU (H.isOpen.mem_nhds hp))
  obtain ⟨x, hx, hxp⟩ := exists_after (hVo.mem_nhds hpV)
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := mem_closure_iff_nhds.1 (H.dense (hV hx).2) _
    (inter_mem (hVo.mem_nhds hx) hxp.eventually_right)
  exact ⟨e, h3, (hV h1).1, h2⟩

theorem le_value {S : ℝ × X → Prop} {e : ℝ × X} (he : e ∈ D) (h : Before e p) (hA : Value f D S p A) :
    𝒞.le (f e) A := by
  by_contra hn
  obtain ⟨x, h1, h2, -, h3⟩ := hA _ h.eventually_right _ (mem_nhds_not_le_right hn)
  exact h3 (𝒞.le_of_before _ _ (H.before e he x h1 h2))

theorem value_le {S : ℝ × X → Prop} {e : ℝ × X} (he : e ∈ D) (h : Before p e) (hA : Value f D S p A) :
    𝒞.le A (f e) := by
  by_contra hn
  obtain ⟨x, h1, h2, -, h3⟩ := hA _ h.eventually_left _ (mem_nhds_not_le_left hn)
  exact h3 (𝒞.le_of_before _ _ (H.before x h1 e he h2))

theorem exists_value (hp : p ∈ O) {S : ℝ × X → Prop} (hS : ∀ U ∈ 𝓝 p, ∃ e ∈ D, e ∈ U ∧ S e) :
    ∃ A, Value f D S p A := by
  obtain ⟨w, hw, -, hwp⟩ := H.exists_past hp univ_mem
  obtain ⟨v, hv, -, hpv⟩ := H.exists_future hp univ_mem
  let l : Filter (ℝ × X) := 𝓝 p ⊓ 𝓟 {e | e ∈ D ∧ S e}
  have hl : l.NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨e, h1, h2, h3⟩ := hS U hU
    exact ⟨e, h2, h1, h3⟩
  have h1 : ∀ᶠ e in l, f e ∈ {C | 𝒞.le (f w) C ∧ 𝒞.le C (f v)} := by
    filter_upwards [mem_inf_of_left hwp.eventually_right, mem_inf_of_left hpv.eventually_left,
      mem_inf_of_right (mem_principal_self _)] with e h1 h2 h3
    exact ⟨𝒞.le_of_before _ _ (H.before w hw e h3.1 h1), 𝒞.le_of_before _ _ (H.before e h3.1 v hv h2)⟩
  obtain ⟨A, -, hA⟩ := (𝒞.isCompact_diamond (f w) (f v)).exists_mapClusterPt (f := l) (u := f)
    (tendsto_principal.2 h1)
  refine ⟨A, fun U hU V hV => ?_⟩
  obtain ⟨e, h2, h3, h4⟩ := ((hA.frequently hV).and_eventually (Eventually.and (f := l) (p := (· ∈ U))
    (q := fun e => e ∈ D ∧ S e) (mem_inf_of_left hU) (mem_inf_of_right (mem_principal_self _)))).exists
  exact ⟨e, h4.1, h3, h4.2, h2⟩

theorem exists_value_past (hp : p ∈ O) : ∃ A, Value f D (Before · p) p A :=
  H.exists_value hp fun _ hU => H.exists_past hp hU

theorem exists_value_future (hp : p ∈ O) : ∃ A, Value f D (Before p) p A :=
  H.exists_value hp fun _ hU => H.exists_future hp hU

variable {S S' : ℝ × X → Prop}

theorem value_before (hp : p ∈ O) (hq : q ∈ O) (h : Before p q) (hP : Value f D S p P) (hQ : Value f D S' q Q) :
    𝒞.before P Q := by
  obtain ⟨e, he, h1, h2⟩ := H.exists_future hp h.eventually_left
  obtain ⟨e', he', h3, h4⟩ := H.exists_past hq (Before.eventually_right h1)
  exact 𝒞.before_of_le_of_before _ _ _ (H.value_le he h2 hP)
    (𝒞.before_of_before_of_le _ _ _ (H.before e he e' he' h3) (H.le_value he' h4 hQ))

theorem value_spacelike (hp : p ∈ O) (h : Spacelike p q) (hP : Value f D S p P)
    (hQ : Value f D S' q Q) : ¬ 𝒞.le P Q := by
  intro hle
  obtain ⟨e, he, h1, h2⟩ := H.exists_past hp h.eventually_left
  obtain ⟨e₁, he₁, ⟨h3, h4⟩, h5⟩ := H.exists_past (H.subset he)
    (inter_mem (Spacelike.eventually_left h1) h2.eventually_left)
  have h6 := 𝒞.before_of_before_of_le _ _ _ (H.before e₁ he₁ e he h5) (𝒞.trans _ _ _ (H.le_value he h2 hP) hle)
  obtain ⟨x, h7, h8, -, h9⟩ := hQ _ (Spacelike.eventually_right h3) _ (mem_nhds_before_right h6)
  exact H.spacelike e₁ he₁ x h7 h8 h9

theorem past_le (h : Causal p q) (hP : Value f D (Before · p) p P) (hQ : Value f D S q Q) : 𝒞.le P Q := by
  by_contra hn
  obtain ⟨e, h1, -, h2, h3⟩ := hP _ univ_mem _ (mem_nhds_not_le_left hn)
  exact h3 (H.le_value h1 (h2.trans_causal h) hQ)

theorem le_future (h : Causal p q) (hP : Value f D S p P) (hQ : Value f D (Before q) q Q) : 𝒞.le P Q := by
  by_contra hn
  obtain ⟨e, h1, -, h2, h3⟩ := hQ _ univ_mem _ (mem_nhds_not_le_right hn)
  exact h3 (H.value_le h1 (h.trans_before h2) hP)

/-- The limits from the past of lightlike related events are not strictly related. -/
theorem past_not_before (h : dist p.2 q.2 = q.1 - p.1) (h0 : p.1 < q.1) (hP : Value f D (Before · p) p P)
    (hQ : Value f D (Before · q) q Q) : ¬ 𝒞.before P Q := by
  intro hb
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 (𝒞.isOpen_before.mem_nhds hb)
  obtain ⟨e', h1, h2, h3, h4⟩ := hQ _ ((isOpen_lt continuous_const continuous_fst).mem_nhds h0) V' hV'
  have hs : Spacelike p e' := by
    have h2 : p.1 < e'.1 := h2
    unfold Before at h3; unfold Spacelike
    rw [abs_of_pos (sub_pos.2 h2)]
    linarith [dist_triangle p.2 e'.2 q.2]
  obtain ⟨e, h5, h6, -, h7⟩ := hP _ hs.eventually_left V hV
  exact H.spacelike e h5 e' h1 h6 (hVV (mk_mem_prod h7 h4))

theorem future_not_before (h : dist p.2 q.2 = q.1 - p.1) (h0 : p.1 < q.1) (hP : Value f D (Before p) p P)
    (hQ : Value f D (Before q) q Q) : ¬ 𝒞.before P Q := by
  intro hb
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 (𝒞.isOpen_before.mem_nhds hb)
  obtain ⟨e, h1, h2, h3, h4⟩ := hP _ ((isOpen_lt continuous_fst continuous_const).mem_nhds h0) V hV
  have hs : Spacelike e q := by
    have h2 : e.1 < q.1 := h2
    unfold Before at h3; unfold Spacelike
    rw [abs_of_pos (sub_pos.2 h2)]
    linarith [dist_triangle p.2 e.2 q.2]
  obtain ⟨e', h5, h6, -, h7⟩ := hQ _ hs.eventually_right V' hV'
  exact H.spacelike e h1 e' h5 h6 (hVV (mk_mem_prod h4 h7))

/-- Lemma 6.5, for distances. Regular events on the future light cone of a jump are in line. -/
theorem not_spacelike_of_regular (hp : p ∈ O) (hj : ¬ Regular f D p) (hq : q ∈ O) {q' : ℝ × X} (hq' : q' ∈ O)
    (h : dist p.2 q.2 = q.1 - p.1) (h0 : p.1 < q.1) (h' : dist p.2 q'.2 = q'.1 - p.1) (h0' : p.1 < q'.1)
    (hr : Regular f D q) (hr' : Regular f D q') : ¬ Spacelike q q' := by
  intro hs
  obtain ⟨a, ha⟩ := H.exists_value_past hp
  obtain ⟨b, hb⟩ := H.exists_value_future hp
  obtain ⟨c, hc, hc₁⟩ := hr
  obtain ⟨c', hc', hc₁'⟩ := hr'
  have hab : a ≠ b := fun h => hj ⟨a, ha, h ▸ hb⟩
  rcases 𝒞.corner a b c c' (H.past_le (.refl p) ha hb) hab (H.le_future h.le hb hc₁) (H.past_not_before h h0 ha hc)
    (H.le_future h'.le hb hc₁') (H.past_not_before h' h0' ha hc') with h1 | h1
  · exact H.value_spacelike hq hs hc hc' h1
  · exact H.value_spacelike hq' hs.symm hc' hc h1

/-- Over one place there are only countably many jumps in a small region. -/
theorem countable_jumps {U : Set (ℝ × X)} (hU : U ⊆ O) {w v : ℝ × X} (hw : w ∈ D) (hv : v ∈ D)
    (hwv : ∀ x ∈ U, Before w x ∧ Before x v) (z : X) : {τ : ℝ | (τ, z) ∈ U ∧ ¬ Regular f D (τ, z)}.Countable := by
  obtain ⟨θ, hθ⟩ := 𝒞.time (f w) (f v)
  have : Nonempty M := ⟨f w⟩
  choose! a ha using fun τ (h : (τ, z) ∈ U) => H.exists_value_past (hU h)
  choose! b hb using fun τ (h : (τ, z) ∈ U) => H.exists_value_future (hU h)
  have key : ∀ τ τ', (τ, z) ∈ U → (τ', z) ∈ U → τ < τ' → θ (b τ) < θ (a τ') := by
    intro τ τ' h h' hlt
    have h1 := H.value_before (hU h) (hU h') (by simpa [Before] using hlt) (hb τ h) (ha τ' h')
    exact hθ _ _ (H.le_value hw (hwv _ h).1 (hb τ h)) (H.value_le hv (hwv _ h').2 (ha τ' h'))
      (𝒞.le_of_before _ _ h1) fun h2 => 𝒞.irrefl _ (h2 ▸ h1)
  have hlt : ∀ τ, (τ, z) ∈ U ∧ ¬ Regular f D (τ, z) → ∃ c : ℚ, θ (a τ) < c ∧ (c : ℝ) < θ (b τ) := by
    rintro τ ⟨h, hj⟩
    exact exists_rat_btwn (hθ _ _ (H.le_value hw (hwv _ h).1 (ha τ h)) (H.value_le hv (hwv _ h).2 (hb τ h))
      (H.past_le (.refl _) (ha τ h) (hb τ h)) fun h1 => hj ⟨_, ha τ h, h1 ▸ hb τ h⟩)
  choose! c hc using hlt
  refine MapsTo.countable_of_injOn (f := c) (mapsTo_univ _ _) (fun τ h τ' h' he => ?_) countable_univ
  have h1 : (c τ : ℝ) = c τ' := by rw [he]
  rcases lt_trichotomy τ τ' with hlt | hlt | hlt
  · linarith [key τ τ' h.1 h'.1 hlt, (hc τ h).2, (hc τ' h').1]
  · exact hlt
  · linarith [key τ' τ h'.1 h.1 hlt, (hc τ' h').2, (hc τ h).1]

/-- Lemma 6.6. There are no jumps. One jump forces a jump at every point of a short path, and each of these a jump
over `z` or `z'`, at a time that increases along the path. -/
theorem regular (hX : Wide X) (hp : p ∈ O) : Regular f D p := by
  by_contra hj
  obtain ⟨w, hw, -, hwp⟩ := H.exists_past hp univ_mem
  obtain ⟨v, hv, -, hpv⟩ := H.exists_future hp univ_mem
  let U : Set (ℝ × X) := O ∩ {x | Before w x ∧ Before x v}
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (show U ∈ 𝓝 p from
    inter_mem (H.isOpen.mem_nhds hp) (hwp.eventually_right.and hpv.eventually_left))
  have hin : ∀ τ y, |τ - p.1| < δ → dist p.2 y < δ → (τ, y) ∈ U := fun τ y h h' => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_comm _ p.2]; exact max_lt h h')
  obtain ⟨ε, hε, hερ, σ, z, z', h0, hz, hz', hσ, hzz, hσz⟩ := hX p.2 (δ / 4) (by linarith)
  -- a side of the path on which all events of the light cone are jumps
  obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ r ∈ Ioo 0 ε, ¬ Regular f D (p.1 + r, σ (s * r)) := by
    by_contra hn
    push Not at hn
    obtain ⟨r, hr, h1⟩ := hn 1 (.inl rfl)
    obtain ⟨r', hr', h2⟩ := hn (-1) (.inr rfl)
    have m0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
    have m1 : 1 * r ∈ Icc (-ε) ε := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have m2 : -1 * r' ∈ Icc (-ε) ε := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    have d1 : dist p.2 (σ (1 * r)) = r := by
      rw [← h0, hσ _ m0 _ m1, zero_sub, abs_neg, one_mul, abs_of_pos hr.1]
    have d2 : dist p.2 (σ (-1 * r')) = r' := by
      rw [← h0, hσ _ m0 _ m2, zero_sub, abs_neg, neg_one_mul, abs_neg, abs_of_pos hr'.1]
    have hO1 := (hin (p.1 + r) (σ (1 * r)) (by rw [add_sub_cancel_left, abs_of_pos hr.1]; linarith [hr.2])
      (by rw [d1]; linarith [hr.2])).1
    have hO2 := (hin (p.1 + r') (σ (-1 * r')) (by rw [add_sub_cancel_left, abs_of_pos hr'.1]; linarith [hr'.2])
      (by rw [d2]; linarith [hr'.2])).1
    refine H.not_spacelike_of_regular hp hj hO1 hO2 (by simpa using d1) (by simpa using hr.1)
      (by simpa using d2) (by simpa using hr'.1) h1 h2 ?_
    change |p.1 + r' - (p.1 + r)| < dist (σ (1 * r)) (σ (-1 * r'))
    rw [hσ _ m1 _ m2, abs_lt, abs_of_pos (by linarith [hr.1, hr'.1])]
    constructor <;> linarith [hr.1, hr'.1]
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have m : ∀ r ∈ Ioo 0 ε, s * r ∈ Icc (-ε) ε := fun r hr => abs_le.1 (by
    rw [abs_mul, hs1, one_mul, abs_of_pos hr.1]; exact hr.2.le)
  have hd : ∀ r ∈ Ioo 0 ε, dist p.2 (σ (s * r)) = r := fun r hr => by
    rw [← h0, hσ 0 ⟨by linarith, hε.le⟩ _ (m r hr), zero_sub, abs_neg, abs_mul, hs1, one_mul, abs_of_pos hr.1]
  let g (y : X) (r : ℝ) : ℝ := p.1 + r + dist (σ (s * r)) y
  let J (y : X) : Set ℝ := {τ | (τ, y) ∈ U ∧ ¬ Regular f D (τ, y)}
  have hJ : ∀ y, (J y).Countable := fun y => H.countable_jumps inter_subset_left hw hv (fun _ h => h.2) y
  have hbound : ∀ y, dist p.2 y < δ / 4 → ∀ r ∈ Ioo 0 ε, (g y r, y) ∈ U := fun y hy r hr => by
    have h1 := dist_triangle_left (σ (s * r)) y p.2
    rw [hd r hr] at h1
    refine hin _ _ ?_ (by linarith)
    rw [abs_of_nonneg] <;> simp only [g] <;> linarith [hr.1, hr.2, dist_nonneg (x := σ (s * r)) (y := y)]
  have hinj : ∀ y, (∀ r ∈ Icc (-ε) ε, ∀ s ∈ Icc (-ε) ε, r ≠ s → |dist (σ r) y - dist (σ s) y| < |r - s|) →
      InjOn (g y) (Ioo 0 ε) := by
    intro y hy r hr r' hr' h
    by_contra hne
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
    have h1 := hy _ (m r hr) _ (m r' hr') fun h => hne (mul_left_cancel₀ hs0 h)
    have h2 : dist (σ (s * r)) y - dist (σ (s * r')) y = r' - r := by simp only [g] at h; linarith
    rw [h2, ← mul_sub, abs_mul, hs1, one_mul, abs_sub_comm] at h1
    exact h1.false
  have hcover : Ioo 0 ε ⊆ {r | r ∈ Ioo 0 ε ∧ g z r ∈ J z} ∪ {r | r ∈ Ioo 0 ε ∧ g z' r ∈ J z'} := by
    intro r hr
    have h1 := hzz _ (m r hr)
    have hU := hbound z hz r hr
    have hU' := hbound z' hz' r hr
    by_contra hn
    have hR : Regular f D (g z r, z) := by by_contra h; exact hn (.inl ⟨hr, hU, h⟩)
    have hR' : Regular f D (g z' r, z') := by by_contra h; exact hn (.inr ⟨hr, hU', h⟩)
    have hpos : 0 < dist (σ (s * r)) z := by
      refine dist_pos.2 fun h => ?_
      rw [h, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h1; exact h1.false
    have hpos' : 0 < dist (σ (s * r)) z' := by
      refine dist_pos.2 fun h => ?_
      rw [h, dist_self, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at h1; exact h1.false
    have hO := (hin (p.1 + r) (σ (s * r)) (by rw [add_sub_cancel_left, abs_of_pos hr.1]; linarith [hr.2])
      (by rw [hd r hr]; linarith [hr.2])).1
    refine H.not_spacelike_of_regular hO (hside r hr) hU.1 hU'.1 ?_ ?_ ?_ ?_ hR hR' ?_
    · simp [g]
    · simpa [g] using hpos
    · simp [g]
    · simpa [g] using hpos'
    · simp only [Spacelike, g]
      rw [show p.1 + r + dist (σ (s * r)) z' - (p.1 + r + dist (σ (s * r)) z) =
        dist (σ (s * r)) z' - dist (σ (s * r)) z by ring, abs_sub_comm]
      exact h1
  have hc : (Ioo (0 : ℝ) ε).Countable := Countable.mono hcover (Countable.union
    (MapsTo.countable_of_injOn (fun _ h => h.2) ((hinj z fun r hr s hs h => (hσz r hr s hs h).1).mono
      fun _ h => h.1) (hJ z))
    (MapsTo.countable_of_injOn (fun _ h => h.2) ((hinj z' fun r hr s hs h => (hσz r hr s hs h).2).mono
      fun _ h => h.1) (hJ z')))
  have h1 := Cardinal.le_aleph0_iff_set_countable.2 hc
  rw [Cardinal.mk_Ioo_real hε] at h1
  exact h1.not_gt Cardinal.aleph0_lt_continuum

theorem value_unique (hX : Wide X) (hp : p ∈ O) (hA : Value f D S p A) (hB : Value f D S' p B) : A = B := by
  obtain ⟨c, h1, h2⟩ := H.regular hX hp
  exact (𝒞.antisymm _ _ (H.le_future (.refl p) hA h2) (H.past_le (.refl p) h1 hA)).trans
    (𝒞.antisymm _ _ (H.past_le (.refl p) h1 hB) (H.le_future (.refl p) hB h2))

/-- Proposition 6.3. -/
theorem exists_extension (hX : Wide X) : ∃ F : ℝ × X → M, EqOn F f D ∧ ContinuousOn F O ∧ InjOn F O ∧
    (∀ p ∈ O, ∀ q ∈ O, Before p q ↔ 𝒞.before (F p) (F q)) ∧
    ∀ p ∈ O, ∀ q ∈ O, Spacelike p q → ¬ 𝒞.le (F p) (F q) := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · exact ⟨f, fun _ _ => rfl, by simp, by simp, by simp, by simp⟩
  have : Nonempty M := ⟨f x⟩
  choose! F hF hF' using fun p (hp : p ∈ O) => show ∃ A, Value f D (Before · p) p A ∧ Value f D (Before p) p A from
    H.regular hX hp
  have hlight : ∀ p ∈ O, ∀ q ∈ O, Causal p q → ¬ Before p q → ¬ 𝒞.before (F p) (F q) := by
    intro p hp q hq h h' hb
    by_cases h0 : p.2 = q.2
    · have h1 : p = q := Prod.ext (by unfold Before at h'; unfold Causal at h; rw [h0, dist_self] at h h'; linarith) h0
      exact 𝒞.irrefl _ (h1 ▸ hb)
    · have h1 : dist p.2 q.2 = q.1 - p.1 := le_antisymm h (not_lt.1 h')
      exact H.past_not_before h1 (sub_pos.1 (h1 ▸ dist_pos.2 h0)) (hF p hp) (hF q hq) hb
  have hspace : ∀ p ∈ O, ∀ q ∈ O, Spacelike p q → ¬ 𝒞.le (F p) (F q) := fun p hp q hq h =>
    H.value_spacelike hp h (hF p hp) (hF q hq)
  have hbefore : ∀ p ∈ O, ∀ q ∈ O, Before p q → 𝒞.before (F p) (F q) := fun p hp q hq h =>
    H.value_before hp hq h (hF p hp) (hF q hq)
  refine ⟨F, fun p hp => ?_, fun p hp => ?_, ?_, fun p hp q hq => ⟨hbefore p hp q hq, fun hb => ?_⟩, hspace⟩
  · exact H.value_unique hX (H.subset hp) (hF p (H.subset hp)) (S' := fun _ => True)
      fun U hU V hV => ⟨p, hp, mem_of_mem_nhds hU, trivial, mem_of_mem_nhds hV⟩
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨w, hw, -, hwp⟩ := H.exists_past hp univ_mem
    obtain ⟨v, hv, -, hpv⟩ := H.exists_future hp univ_mem
    refine (𝒞.isCompact_diamond (f w) (f v)).tendsto_nhds_of_unique_mapClusterPt ?_ fun B _ hB => ?_
    · filter_upwards [H.isOpen.mem_nhds hp, hwp.eventually_right, hpv.eventually_left] with x hx h1 h2
      exact ⟨H.le_value hw h1 (hF x hx), H.value_le hv h2 (hF x hx)⟩
    · refine (H.value_unique hX hp (S' := fun _ => True) (hF p hp) fun U hU V hV => ?_).symm
      obtain ⟨V', hV', hVo, hBV⟩ := mem_nhds_iff.1 hV
      obtain ⟨x, h1, h2, h3⟩ := ((hB.frequently (hVo.mem_nhds hBV)).and_eventually
        ((eventually_mem_nhds_iff.2 hU).and (H.isOpen.mem_nhds hp))).exists
      obtain ⟨e, h4, h5, -, h6⟩ := hF x h3 U h2 V' (hVo.mem_nhds h1)
      exact ⟨e, h4, h5, trivial, hV' h6⟩
  · have key : ∀ p ∈ O, ∀ q ∈ O, Causal p q → F p = F q → p = q := by
      intro p hp q hq h he
      by_contra hne
      have hb : ¬ Before p q := fun hb => 𝒞.irrefl _ (he ▸ hbefore p hp q hq hb)
      have h1 : dist p.2 q.2 = q.1 - p.1 := le_antisymm h (not_lt.1 hb)
      have h0 : 0 < q.1 - p.1 := by
        rw [← h1]; refine dist_pos.2 fun h2 => hne (Prod.ext ?_ h2)
        rw [h2, dist_self] at h1; linarith
      -- a little after `p`
      have h2 : Tendsto (fun t : ℝ => (t, p.2)) (𝓝[>] p.1) (𝓝 p) :=
        ((by fun_prop : Continuous fun t : ℝ => (t, p.2)).tendsto p.1).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨h3, h4⟩, h5⟩ := (((h2.eventually (H.isOpen.mem_nhds hp)).and (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (sub_pos.1 h0)))).and self_mem_nhdsWithin).exists
      have h4 : t < q.1 := h4
      have h5 : p.1 < t := h5
      refine hspace q hq (t, p.2) h3 ?_ (𝒞.le_of_before _ _ (he ▸ hbefore p hp _ h3 (by simpa [Before] using h5)))
      simp only [Spacelike]
      rw [dist_comm, h1, abs_sub_comm, abs_of_pos (sub_pos.2 h4)]
      linarith
    intro p hp q hq he
    by_cases h : Causal p q
    · exact key p hp q hq h he
    by_cases h' : Causal q p
    · exact (key q hq p hp h' he.symm).symm
    exact absurd (he ▸ 𝒞.refl _) (hspace p hp q hq (spacelike_iff.2 ⟨h, h'⟩))
  · by_contra hn
    by_cases h : Causal p q
    · exact hlight p hp q hq h hn hb
    by_cases h' : Causal q p
    · by_cases h1 : Before q p
      · exact 𝒞.irrefl _ (𝒞.before_of_before_of_le _ _ _ hb (𝒞.le_of_before _ _ (hbefore q hq p hp h1)))
      · exact 𝒞.irrefl _ (𝒞.before_of_before_of_le _ _ _ hb (H.past_le h' (hF q hq) (hF p hp)))
    exact hspace p hp q hq (spacelike_iff.2 ⟨h, h'⟩) (𝒞.le_of_before _ _ hb)

end Data

end Extension

end PhysicalMemory
