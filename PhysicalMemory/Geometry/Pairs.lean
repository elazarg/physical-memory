module

public import PhysicalMemory.Geometry.Generators

/-!
# The choice of the pairs of events

The choices at the beginning of the proof of Proposition 8.2 of the geometry paper that do not need coordinates: a pair
of samples whose images are close to each other, and a pair of events around finitely many events, whose Lorentzian
distance is minimal. The paper takes a pair whose distance is nearly minimal. A minimum exists because the pairs form a
compact set.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

/-- The square of the Lorentzian distance. -/
def lorentz {X : Type*} [MetricSpace X] (p q : ℝ × X) : ℝ := (q.1 - p.1) ^ 2 - dist p.2 q.2 ^ 2

/-- The difference of the time of `q` and the time at which a signal from `p` arrives at its place. -/
def margin {X : Type*} [MetricSpace X] (p q : ℝ × X) : ℝ := q.1 - p.1 - dist p.2 q.2

section Metric

variable {X W : Type} [MetricSpace X] [MetricSpace W]

theorem Extends.mono {r r' e : ℝ} (h : Extends X r e) (hr : r' ≤ r) : Extends X r' e :=
  fun x y k => h x y (k.trans_le hr)

/-- In a compact space there is one length by which all short paths can be extended. -/
theorem LocallyExtendable.exists_extends [CompactSpace X] [Nontrivial X] (hX : ShortestPaths X)
    (h : LocallyExtendable X) : ∃ r > 0, ∃ e > 0, Extends X r e := by
  choose r hr k using h
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun q : X => ball q (r q)) fun q _ => ball_mem_nhds _ (hr q)
  obtain ⟨δ, hδ, h1⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) (c := fun q : T => ball q.1 (r q.1))
    isCompact_univ (fun _ => isOpen_ball) fun x hx => by
      obtain ⟨q, h1, h2⟩ := mem_iUnion₂.1 (hT hx); exact mem_iUnion.2 ⟨⟨q, h1⟩, h2⟩
  have h2 : ∃ e > 0, ∀ q ∈ T, e ≤ r q := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, hq, h⟩ := T.exists_min_image r hne; exact ⟨r q, hr q, h⟩
  obtain ⟨e, he, h2⟩ := h2
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hD : 0 < dist a b := dist_pos.2 hab
  refine ⟨δ, hδ, min e (dist a b / 2), by positivity, fun x y hxy t ht ht' => ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · -- a point on a path to `a` or to `b`
    have key : ∀ c : X, t ≤ dist x c → ∃ z, dist x z = t ∧ dist x z = dist x x + t := fun c hc => by
      obtain ⟨γ, γ0, γ1, γd⟩ := hX x c
      have := γd 0 ⟨le_rfl, dist_nonneg⟩ t ⟨ht, hc⟩
      rw [γ0, sub_zero, abs_of_nonneg ht] at this
      exact ⟨γ t, this, by rw [dist_self, zero_add, this]⟩
    have k1 := dist_triangle_left a b x
    have k2 := ht'.trans_le (min_le_right _ _)
    rcases le_or_gt t (dist x a) with k | k
    · exact key a k
    · exact key b (by linarith)
  · obtain ⟨⟨q, hq⟩, h3⟩ := h1 x (mem_univ _)
    exact k q x (h3 (mem_ball_self hδ)) y (h3 (by rwa [mem_ball, dist_comm])) hne t ht
      (ht'.trans_le ((min_le_left _ _).trans (h2 q hq)))

/-- Among the pairs of events around the events in `T`, close to `p`, there is one with the least distance. -/
theorem exists_minimal_pair [CompactSpace X] {T : Set (ℝ × X)} {p a b : ℝ × X} {r : ℝ} (ha : dist a p ≤ r)
    (hb : dist b p ≤ r) (h : ∀ w ∈ T, Causal a w ∧ Causal w b) :
    ∃ a' b' : ℝ × X, dist a' p ≤ r ∧ dist b' p ≤ r ∧ (∀ w ∈ T, Causal a' w ∧ Causal w b') ∧
      ∀ a b : ℝ × X, dist a p ≤ r → dist b p ≤ r → (∀ w ∈ T, Causal a w ∧ Causal w b) →
        lorentz a' b' ≤ lorentz a b := by
  set K : Set ((ℝ × X) × (ℝ × X)) := (closedBall p r ×ˢ closedBall p r) ∩ {x | ∀ w ∈ T, Causal x.1 w ∧ Causal w x.2}
  have hK : IsCompact K := by
    refine ((isCompact_closedBall p r).prod (isCompact_closedBall p r)).inter_right ?_
    have e : {x : (ℝ × X) × (ℝ × X) | ∀ w ∈ T, Causal x.1 w ∧ Causal w x.2} =
      ⋂ w ∈ T, ({x | Causal x.1 w} ∩ {x | Causal w x.2}) := by ext x; simp
    rw [e]
    exact isClosed_biInter fun w _ => (isClosed_causal.preimage
      (by fun_prop : Continuous fun x : (ℝ × X) × (ℝ × X) => (x.1, w))).inter (isClosed_causal.preimage
      (by fun_prop : Continuous fun x : (ℝ × X) × (ℝ × X) => (w, x.2)))
  have hc : Continuous fun x : (ℝ × X) × (ℝ × X) => lorentz x.1 x.2 := by unfold lorentz; fun_prop
  obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hK.exists_isMinOn ⟨(a, b), ⟨ha, hb⟩, h⟩ hc.continuousOn
  exact ⟨x.1, x.2, h1, h2, h3, fun a b k1 k2 k3 => isMinOn_iff.1 h4 (a, b) ⟨⟨k1, k2⟩, k3⟩⟩

theorem lorentz_pos {p q : ℝ × X} (h : Before p q) : 0 < lorentz p q :=
  sub_pos.2 (pow_lt_pow_left₀ h dist_nonneg two_ne_zero)

/-- The translation of the time by `s`. -/
def delay {X : Type*} (s : ℝ) (p : ℝ × X) : ℝ × X := (s + p.1, p.2)

@[simp] theorem before_delay {s : ℝ} {p q : ℝ × X} : Before (delay s p) (delay s q) ↔ Before p q := by
  simp only [Before, delay, add_sub_add_left_eq_sub]

@[simp] theorem causal_delay {s : ℝ} {p q : ℝ × X} : Causal (delay s p) (delay s q) ↔ Causal p q := by
  simp only [Causal, delay, add_sub_add_left_eq_sub]

@[simp] theorem spacelike_delay {s : ℝ} {p q : ℝ × X} : Spacelike (delay s p) (delay s q) ↔ Spacelike p q := by
  simp only [Spacelike, delay, add_sub_add_left_eq_sub]

@[simp] theorem dist_delay {s : ℝ} {p q : ℝ × X} : dist (delay s p) (delay s q) = dist p q := by
  simp only [Prod.dist_eq, delay, dist_add_left]

@[simp] theorem lorentz_delay {s : ℝ} {p q : ℝ × X} : lorentz (delay s p) (delay s q) = lorentz p q := by
  simp only [lorentz, delay, add_sub_add_left_eq_sub]

omit [MetricSpace X] in
@[simp] theorem delay_neg_delay {s : ℝ} {p : ℝ × X} : delay (-s) (delay s p) = p := by simp [delay]

omit [MetricSpace X] in
@[simp] theorem delay_delay_neg {s : ℝ} {p : ℝ × X} : delay s (delay (-s) p) = p := by simp [delay]

/-- An event between two events that are close to each other is close to the first. -/
theorem dist_le_of_between {p y q : ℝ × X} (h : Causal p y) (h' : Causal y q) : dist y p ≤ q.1 - p.1 := by
  have k1 := dist_nonneg (x := p.2) (y := y.2)
  have k2 := dist_nonneg (x := y.2) (y := q.2)
  simp only [Causal] at h h'
  rw [Prod.dist_eq, Real.dist_eq, dist_comm y.2]
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)

/-- The maps preserve strict comparisons. Each comparison is preserved from some number on. -/
structure Preserves (S : Set (ℝ × W)) (φ : ℕ → ℝ × W → ℝ × X) : Prop where
  before : ∀ p ∈ S, ∀ q ∈ S, Before p q → ∀ᶠ n in atTop, Before (φ n p) (φ n q)
  spacelike : ∀ p ∈ S, ∀ q ∈ S, Spacelike p q → ∀ᶠ n in atTop, Spacelike (φ n p) (φ n q)

theorem Preserves.comp {S : Set (ℝ × W)} {φ : ℕ → ℝ × W → ℝ × X} (H : Preserves S φ) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : Preserves S fun n => φ (ψ n) where
  before p hp q hq h := hψ.tendsto_atTop.eventually (H.before p hp q hq h)
  spacelike p hp q hq h := hψ.tendsto_atTop.eventually (H.spacelike p hp q hq h)

/-- If the margin of the images of `p` and `q` tends to zero along a subsequence, there are two samples between `p` and
`q`, or equal to them, for which it also does, and whose images have a small difference of time. -/
theorem exists_short [CompactSpace X] {S : Set (ℝ × W)} (hS : Dense S) {φ : ℕ → ℝ × W → ℝ × X} (H : Preserves S φ)
    {p q : ℝ × W} (hp : p ∈ S) (hq : q ∈ S) (hpq : Before p q)
    (hm : ∀ ε > 0, ∃ᶠ n in atTop, margin (φ n p) (φ n q) < ε) {η : ℝ} (hη : 0 < η) :
    ∃ p' ∈ S, ∃ q' ∈ S, Causal p p' ∧ Before p' q' ∧ Causal q' q ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ n, Before (φ (ψ n) p') (φ (ψ n) q') ∧ (φ (ψ n) q').1 - (φ (ψ n) p').1 < η ∧
        margin (φ (ψ n) p') (φ (ψ n) q') < 1 / ((n : ℝ) + 1) := by
  -- a chain of samples
  have h1 : ∀ a : {a // a ∈ S ∧ Causal p a ∧ Before a q}, ∃ b : {a // a ∈ S ∧ Causal p a ∧ Before a q},
      Before a.1 b.1 := fun ⟨a, a1, a2, a3⟩ => by
    obtain ⟨x, x1, x2⟩ := exists_after (p := a) (a3.eventually_left)
    obtain ⟨b, ⟨b1, b2⟩, b3⟩ := hS.inter_open_nonempty _
      ((isOpen_before.preimage (by fun_prop : Continuous fun y : ℝ × W => (a, y))).inter
      (isOpen_before.preimage (by fun_prop : Continuous fun y : ℝ × W => (y, q)))) ⟨x, x2, x1⟩
    have b1 : Before a b := b1
    exact ⟨⟨b, b3, a2.trans b1.causal, b2⟩, b1⟩
  choose g hg using h1
  let c (i : ℕ) := g^[i] ⟨p, hp, .refl p, hpq⟩
  have hc : ∀ i, Before (c i).1 (c (i + 1)).1 := fun i => by
    simp only [c, Function.iterate_succ_apply']; exact hg _
  have hB : ∀ x y : X, dist x y ≤ diam (univ : Set X) := fun x y =>
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  set B := diam (univ : Set X)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) / η)
  rw [div_lt_iff₀ hη] at hN
  -- the comparisons in the chain
  have h2 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N + 1), Before (φ n (c i).1) (φ n (c (i + 1)).1) ∧
      Causal (φ n p) (φ n (c i).1) ∧ Before (φ n (c i).1) (φ n q) := by
    have k : ∀ i, ∀ᶠ n in atTop, Causal (φ n p) (φ n (c i).1) := fun i => by
      induction i with
      | zero => exact Eventually.of_forall fun n => .refl _
      | succ i ih =>
        filter_upwards [ih, H.before _ (c i).2.1 _ (c (i + 1)).2.1 (hc i)] with n k1 k2 using k1.trans k2.causal
    refine (Finset.eventually_all _).2 fun i _ => ?_
    filter_upwards [k i, H.before _ (c i).2.1 _ (c (i + 1)).2.1 (hc i), H.before _ (c i).2.1 q hq (c i).2.2.2]
      with n k1 k2 k3 using ⟨k2, k1, k3⟩
  obtain ⟨ψ, hψ, h3⟩ := extraction_forall_of_frequently (P := fun k n => margin (φ n p) (φ n q) < 1 / ((k : ℝ) + 1) ∧
    ∀ i ∈ Finset.range (N + 1), Before (φ n (c i).1) (φ n (c (i + 1)).1) ∧
      Causal (φ n p) (φ n (c i).1) ∧ Before (φ n (c i).1) (φ n q)) fun k => (hm _ (by positivity)).and_eventually h2
  -- one short step for each `n`
  have h4 : ∀ n, ∃ i ∈ Finset.range N, (φ (ψ n) (c (i + 1)).1).1 - (φ (ψ n) (c i).1).1 < η := fun n => by
    by_contra k
    push Not at k
    have k1 := Finset.card_nsmul_le_sum _ _ _ k
    rw [Finset.sum_range_sub (fun i => (φ (ψ n) (c i).1).1), Finset.card_range, nsmul_eq_mul] at k1
    obtain ⟨m1, m2⟩ := h3 n
    obtain ⟨-, -, m3⟩ := m2 N (Finset.self_mem_range_succ N)
    have m4 := m3.lt
    have m5 : (φ (ψ n) q).1 - (φ (ψ n) p).1 < 1 / ((n : ℝ) + 1) + B := by
      have := hB (φ (ψ n) p).2 (φ (ψ n) q).2
      simp only [margin] at m1; linarith
    have m6 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have m7 : (c 0).1 = p := rfl
    rw [m7] at k1
    linarith
  obtain ⟨i, hi, h5⟩ : ∃ i ∈ Finset.range N, ∃ᶠ n in atTop, (φ (ψ n) (c (i + 1)).1).1 - (φ (ψ n) (c i).1).1 < η := by
    by_contra k
    push Not at k
    obtain ⟨n, hn⟩ := ((Finset.eventually_all _).2 k).exists
    obtain ⟨i, k1, k2⟩ := h4 n
    exact absurd k2 (not_lt.2 (hn i k1))
  obtain ⟨χ, hχ, h6⟩ := extraction_of_frequently_atTop h5
  have hi1 : i ∈ Finset.range (N + 1) := Finset.mem_range.2 ((Finset.mem_range.1 hi).trans (Nat.lt_succ_self N))
  have hi2 : i + 1 ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.succ_lt_succ (Finset.mem_range.1 hi))
  refine ⟨_, (c i).2.1, _, (c (i + 1)).2.1, (c i).2.2.1, hc i, (c (i + 1)).2.2.2.causal, ψ ∘ χ, hψ.comp hχ, fun n => ?_⟩
  obtain ⟨m1, m2⟩ := h3 (χ n)
  obtain ⟨a1, a2, -⟩ := m2 i hi1
  obtain ⟨-, -, a3⟩ := m2 _ hi2
  refine ⟨a1, h6 n, lt_of_le_of_lt ?_ (m1.trans_le ?_)⟩
  · have k1 := dist_triangle4 (φ (ψ (χ n)) p).2 (φ (ψ (χ n)) (c i).1).2 (φ (ψ (χ n)) (c (i + 1)).1).2 (φ (ψ (χ n)) q).2
    have a3 := a3.causal
    simp only [margin, Causal, Function.comp_apply] at *
    linarith
  · have k : (n : ℝ) ≤ χ n := by exact_mod_cast hχ.id_le n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Metric

end PhysicalMemory
