module

public import PhysicalMemory.Geometry.Events
public import PhysicalMemory.Geometry.Paths

/-!
# Events that probes tell apart

This takes the place of Lemma 8.3 of the geometry paper, and of the finite set of samples in the proof of Lemma 8.7.
Two events `w` and `w'` are separated by a set of later events if one of these is strictly after `w` and spacelike
separated from `w'`, and another one is strictly after `w'` and spacelike separated from `w`. Let `K` be the product of
a short interval of time and a small ball, and take the events in a neighborhood of a point on the future light cone of
the center. Then every event of `K` is separated from another event of `K`.

The proof uses shortest paths and no derivatives. A signal from `w` arrives at the place `x` at the time `arrival w x`.
If `w` is not separated from any event of `K`, then `K` without `w` is the union of two closed sets, the events whose
signals arrive later than those from `w` at all places `x` in an open set, and those whose signals arrive earlier. As it
is connected, `w` is the first or the last event of `K` for all these places. So the places are on one line.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

/-! ### Finite sets that are connected in several graphs -/

/-- Every point of `K` is related to a point of `K`, and so are the points close to them. -/
def LocalIn {Z : Type*} [TopologicalSpace Z] (r : Z → Z → Prop) (K : Set Z) : Prop :=
  ∀ w ∈ K, ∃ w' ∈ K, ∀ᶠ z : Z × Z in 𝓝 (w, w'), r z.1 z.2

/-- A finite subset of a dense set that is connected in finitely many graphs. -/
theorem exists_finite_connected {Z ι : Type*} [TopologicalSpace Z] [Finite ι] {E V K : Set Z} (hE : Dense E)
    (hV : IsOpen V) (hK : IsCompact K) (hKc : IsPreconnected K) (hne : K.Nonempty) (hKV : K ⊆ V)
    {r : ι → Z → Z → Prop} (hr : ∀ i, LocalIn (r i) K) :
    ∃ S : Finset Z, (S : Set Z) ⊆ E ∩ V ∧ S.Nonempty ∧ ∀ i, (∀ a ∈ S, ∃ b ∈ S, r i a b) ∧
      ∀ a ∈ S, ∀ b ∈ S, Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ r i a b) a b := by
  classical
  cases nonempty_fintype ι
  choose! g hgK hg using hr
  -- the neighborhoods
  have h1 : ∀ w ∈ K, ∀ i, ∃ N, IsOpen N ∧ w ∈ N ∧ ∃ M, IsOpen M ∧ g i w ∈ M ∧ ∀ a ∈ N, ∀ b ∈ M, r i a b :=
    fun w hw i => by
      obtain ⟨N, M, hN, hM, hwN, hwM, h⟩ := isOpen_prod_iff.1 isOpen_interior w (g i w)
        (mem_interior_iff_mem_nhds.2 (hg i w hw))
      exact ⟨N, hN, hwN, M, hM, hwM, fun a ha b hb => interior_subset (h (mk_mem_prod ha hb))⟩
  choose! N hN hwN M hM hwM h using h1
  let O (w : Z) : Set Z := V ∩ ⋂ i, N w i
  have hO : ∀ w ∈ K, IsOpen (O w) := fun w hw => hV.inter (isOpen_iInter_of_finite fun i => hN w hw i)
  have hwO : ∀ w ∈ K, w ∈ O w := fun w hw => ⟨hKV hw, mem_iInter.2 fun i => hwN w hw i⟩
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover O fun w hw => (hO w hw).mem_nhds (hwO w hw)
  have hTo : IsOpen (⋃ w ∈ T, O w) := isOpen_biUnion fun w hw => hO w (hTK w hw)
  -- the points related to those in one neighborhood
  have h2 : ∀ w ∈ T, ∀ i, ∃ c ∈ E, c ∈ M w i ∧ c ∈ ⋃ w ∈ T, O w := fun w hw i => by
    obtain ⟨c, hc, hcE⟩ := hE.inter_open_nonempty _ ((hM w (hTK w hw) i).inter hTo)
      ⟨g i w, hwM w (hTK w hw) i, hT (hgK i w (hTK w hw))⟩
    exact ⟨c, hcE, hc.1, hc.2⟩
  choose! c hcE hcM hcO using h2
  -- the points in two neighborhoods
  have h3 : ∀ w ∈ T, ∀ w', (O w ∩ O w').Nonempty → w' ∈ T → ∃ e ∈ E, e ∈ O w ∧ e ∈ O w' := fun w hw w' h hw' => by
    obtain ⟨e, he, heE⟩ := hE.inter_open_nonempty _ ((hO w (hTK w hw)).inter (hO w' (hTK w' hw'))) h
    exact ⟨e, heE, he.1, he.2⟩
  choose! e heE he he' using h3
  let S : Finset Z := (T ×ˢ Finset.univ).image (fun x : Z × ι => c x.1 x.2) ∪
    ((T ×ˢ T).filter fun x : Z × Z => (O x.1 ∩ O x.2).Nonempty).image fun x => e x.1 x.2
  have hcS : ∀ w ∈ T, ∀ i, c w i ∈ S := fun w hw i => Finset.mem_union_left _
    (Finset.mem_image.2 ⟨(w, i), by simpa using hw, rfl⟩)
  have heS : ∀ w ∈ T, ∀ w' ∈ T, (O w ∩ O w').Nonempty → e w w' ∈ S := fun w hw w' hw' h =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(w, w'), by simp [hw, hw', h], rfl⟩)
  have hS : ∀ a ∈ S, a ∈ E ∧ ∃ w ∈ T, a ∈ O w := fun a ha => by
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      have hx : x.1 ∈ T := by simpa using hx
      exact ⟨hcE _ hx _, by simpa using hcO _ hx x.2⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨heE _ hx.1.1 _ hx.2 hx.1.2, x.1, hx.1.1, he _ hx.1.1 _ hx.2 hx.1.2⟩
  have hrel : ∀ w ∈ T, ∀ i, ∀ a ∈ O w, r i a (c w i) := fun w hw i a ha =>
    h w (hTK w hw) i a (mem_iInter.1 ha.2 i) _ (hcM w hw i)
  refine ⟨S, fun a ha => ⟨(hS a ha).1, ?_⟩, ?_, fun i => ⟨fun a ha => ?_, fun a ha b hb => ?_⟩⟩
  · obtain ⟨-, w, -, hw⟩ := hS a ha; exact hw.1
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hT hz)
    exact ⟨_, heS w hw w hw ⟨z, hzw, hzw⟩⟩
  · obtain ⟨-, w, hw, haw⟩ := hS a ha
    exact ⟨_, hcS w hw i, hrel w hw i a haw⟩
  · let R := Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ r i a b)
    -- points in one neighborhood
    have k1 : ∀ w ∈ T, ∀ a ∈ S, a ∈ O w → R a (c w i) := fun w hw a ha haw =>
      .rel _ _ ⟨ha, hcS w hw i, hrel w hw i a haw⟩
    have k2 : ∀ w ∈ T, ∀ w' ∈ T, (O w ∩ O w').Nonempty → R (c w i) (c w' i) := fun w hw w' hw' h =>
      .trans _ _ _ (.symm _ _ (k1 w hw _ (heS w hw w' hw' h) (he w hw w' h hw')))
        (k1 w' hw' _ (heS w hw w' hw' h) (he' w hw w' h hw'))
    obtain ⟨-, w, hw, haw⟩ := hS a ha
    obtain ⟨-, w', hw', hbw⟩ := hS b hb
    refine .trans _ _ _ (k1 w hw a ha haw) (.trans _ _ _ ?_ (.symm _ _ (k1 w' hw' b hb hbw)))
    -- the neighborhoods of the points connected to `c w i` cover `K`
    by_contra hn
    let A : Set Z := ⋃ v ∈ T.filter fun v => R (c w i) (c v i), O v
    let B : Set Z := ⋃ v ∈ T.filter fun v => ¬ R (c w i) (c v i), O v
    have hA : IsOpen A := isOpen_biUnion fun v hv => hO v (hTK v (Finset.mem_filter.1 hv).1)
    have hB : IsOpen B := isOpen_biUnion fun v hv => hO v (hTK v (Finset.mem_filter.1 hv).1)
    obtain ⟨z, -, hzA, hzB⟩ := hKc A B hA hB (fun z hz => by
        obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 (hT hz)
        by_cases k : R (c w i) (c v i)
        · exact .inl (mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨hv, k⟩, hzv⟩)
        · exact .inr (mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨hv, k⟩, hzv⟩))
      ⟨w, hTK w hw, mem_iUnion₂.2 ⟨w, Finset.mem_filter.2 ⟨hw, .refl _⟩, hwO w (hTK w hw)⟩⟩
      ⟨w', hTK w' hw', mem_iUnion₂.2 ⟨w', Finset.mem_filter.2 ⟨hw', hn⟩, hwO w' (hTK w' hw')⟩⟩
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hzA
    obtain ⟨v', hv', hzv'⟩ := mem_iUnion₂.1 hzB
    obtain ⟨hv, k⟩ := Finset.mem_filter.1 hv
    obtain ⟨hv', k'⟩ := Finset.mem_filter.1 hv'
    exact k' (.trans _ _ _ k (k2 v hv v' hv' ⟨z, hzv, hzv'⟩))

/-- A product of two connected sets stays connected if one point is removed. -/
theorem isPreconnected_prod_diff_singleton {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {s : Set α}
    {t : Set β} (hs : IsPreconnected s) (ht : IsPreconnected t) (hs' : s.Nontrivial) (ht' : t.Nontrivial) (w : α × β) :
    IsPreconnected ((s ×ˢ t) \ {w}) := by
  obtain ⟨a, ha, haw⟩ := hs'.exists_ne w.1
  obtain ⟨b, hb, hbw⟩ := ht'.exists_ne w.2
  -- the union of a row and a column
  have key : ∀ a' ∈ s, a' ≠ w.1 → ∀ b' ∈ t, b' ≠ w.2 → {a'} ×ˢ t ∪ s ×ˢ {b'} ⊆ (s ×ˢ t) \ {w} ∧
      IsPreconnected ({a'} ×ˢ t ∪ s ×ˢ {b'}) := fun a' h1 h2 b' h3 h4 => by
    refine ⟨?_, (isPreconnected_singleton.prod ht).union (a', b') ⟨rfl, h3⟩ ⟨h1, rfl⟩
      (hs.prod isPreconnected_singleton)⟩
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · obtain rfl : x = a' := hx
      exact ⟨⟨h1, hy⟩, fun k => h2 (congrArg Prod.fst k)⟩
    · obtain rfl : y = b' := hy
      exact ⟨⟨hx, h3⟩, fun k => h4 (congrArg Prod.snd k)⟩
  refine isPreconnected_of_forall (a, b) fun z hz => ?_
  by_cases h : z.1 = w.1
  · have h' : z.2 ≠ w.2 := fun k => hz.2 (Prod.ext h k)
    obtain ⟨k1, k2⟩ := key a ha haw z.2 hz.1.2 h'
    exact ⟨_, k1, .inl ⟨rfl, hb⟩, .inr ⟨hz.1.1, rfl⟩, k2⟩
  · obtain ⟨k1, k2⟩ := key z.1 hz.1.1 h b hb hbw
    exact ⟨_, k1, .inr ⟨ha, rfl⟩, .inl ⟨rfl, hz.1.2⟩, k2⟩

/-! ### Extreme events -/

/-- Shortest paths between points close to `q` can be extended. -/
def LocallyExtendable (X : Type*) [MetricSpace X] : Prop :=
  ∀ q : X, ∃ r > 0, ∀ x ∈ ball q r, ∀ y ∈ ball q r, x ≠ y → ∀ δ, 0 ≤ δ → δ < r →
    ∃ z, dist y z = δ ∧ dist x z = dist x y + δ

/-- The time at which a signal from `w` arrives at `x`. -/
def arrival {X : Type*} [MetricSpace X] (w : ℝ × X) (x : X) : ℝ := w.1 + dist w.2 x

variable {X : Type} [MetricSpace X]

/-- An open set is not contained in a line. -/
theorem ThreePoints.not_line (h3 : ThreePoints X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (f : X → ℝ) :
    ¬ ∀ x ∈ U, ∀ x' ∈ U, |f x - f x'| = dist x x' := by
  intro h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨ε, hε, hερ, a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h3 x ρ hρ
  have hm : ∀ {y}, dist x y = ε → y ∈ U := fun {y} hy => hball (by rw [mem_ball, dist_comm, hy]; exact hερ)
  have k : ∀ {y}, dist x y = ε → f x - f y = ε ∨ f x - f y = -ε := fun {y} hy =>
    (abs_eq hε.le).1 ((h x hx y (hm hy)).trans hy)
  have e : ∀ {y z}, dist x y = ε → dist x z = ε → y ≠ z → f y ≠ f z := fun {y z} hy hz hyz k => hyz (by
    have := h y (hm hy) z (hm hz)
    rw [k, sub_self, abs_zero] at this
    exact dist_eq_zero.1 this.symm)
  have e1 := e ha hb hab
  have e2 := e ha hc hac
  have e3 := e hb hc hbc
  rcases k ha with a1 | a1 <;> rcases k hb with b1 | b1 <;> rcases k hc with c1 | c1 <;>
    first
    | exact e1 (by linarith)
    | exact e2 (by linarith)
    | exact e3 (by linarith)

/-- Balls are connected. -/
theorem isPreconnected_closedBall' (hS : ShortestPaths X) (x₀ : X) (δ : ℝ) : IsPreconnected (closedBall x₀ δ) :=
  isPreconnected_of_forall x₀ fun y hy => by
    obtain ⟨γ, h0, h1, hγ⟩ := hS x₀ y
    rw [mem_closedBall, dist_comm] at hy
    refine ⟨γ '' Icc 0 (dist x₀ y), ?_, ⟨0, ⟨le_rfl, dist_nonneg⟩, h0⟩, ⟨_, ⟨dist_nonneg, le_rfl⟩, h1⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      have := hγ 0 ⟨le_rfl, dist_nonneg⟩ s hs
      rw [h0, sub_zero, abs_of_nonneg hs.1] at this
      rw [mem_closedBall, dist_comm, this]; exact hs.2.trans hy
    · refine isPreconnected_Icc.image _ (LipschitzOnWith.continuousOn (K := 1) (.of_dist_le_mul fun s hs t ht => ?_))
      rw [hγ s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]

variable (hS : ShortestPaths X) (hN : NonBranching X) (h3 : ThreePoints X) {U : Set X} (hU : IsOpen U)
  (hne : U.Nonempty)

include hS hN h3 hU hne

/-- Events whose signals arrive at the same times at all places of an open set are equal. -/
theorem eq_of_arrival {w w' : ℝ × X} (h : ∀ x ∈ U, arrival w x = arrival w' x) : w = w' := by
  wlog hle : w.1 ≤ w'.1 generalizing w w'
  · exact (this (fun x hx => (h x hx).symm) (le_of_not_ge hle)).symm
  by_contra hww
  have h' : ∀ x ∈ U, dist w.2 x = (w'.1 - w.1) + dist w'.2 x := fun x hx => by
    have := h x hx; simp only [arrival] at this; linarith
  have hp : w.2 ≠ w'.2 := fun k => by
    obtain ⟨x, hx⟩ := hne
    have := h' x hx
    rw [k] at this
    exact hww (Prod.ext (by linarith) k)
  -- a point of `U` that is not the place of `w'`
  obtain ⟨x, hx, hxw⟩ : ∃ x ∈ U, w'.2 ≠ x := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨ε, hε, hερ, a, -, -, -, -, -, ha, -, -⟩ := h3 x ρ hρ
    by_cases k : w'.2 = x
    · exact ⟨a, hball (by rw [mem_ball, dist_comm, ha]; exact hερ), fun k' => by
        rw [← k, ← k', dist_self] at ha; exact hε.ne ha⟩
    · exact ⟨x, hx, k⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨γ, h0, h1, hγ⟩ := hS w'.2 x
  set D := dist w'.2 x with hDdef
  have hD : 0 < D := dist_pos.2 hxw
  set η := min D (ρ / 2)
  have hη : 0 < η := lt_min hD (by linarith)
  have hηD : η ≤ D := min_le_left _ _
  have hηρ : η < ρ := (min_le_right _ _).trans_lt (by linarith)
  have m1 : D - η ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  have d1 : dist w'.2 (γ (D - η)) = D - η := by
    have := hγ 0 ⟨le_rfl, hD.le⟩ _ m1
    rwa [h0, sub_zero, abs_of_nonneg m1.1] at this
  have d2 : dist x (γ (D - η)) = η := by
    have := hγ D ⟨hD.le, le_rfl⟩ _ m1
    rwa [h1, sub_sub_cancel_left, abs_neg, abs_of_pos hη] at this
  have hyU : γ (D - η) ∈ U := hball (by rw [mem_ball, dist_comm, d2]; exact hηρ)
  have c1 := h' _ hyU
  have c2 := h' x hx
  -- both events are on the extension of the path from `x`
  have k1 := hN x (γ (D - η)) w.2 w'.2 (fun k => by rw [← k, dist_self] at d2; exact hη.ne d2)
    (by rw [d2, dist_comm x, c2, dist_comm _ w.2, c1, d1]; ring)
    (by rw [d2, dist_comm x, dist_comm _ w'.2, d1]; ring)
  rw [dist_comm _ w.2, dist_comm _ w'.2, c1, add_sub_cancel_right, abs_of_nonneg (by linarith)] at k1
  refine h3.not_line hU hne (fun x => dist w'.2 x) fun z hz z' hz' => ?_
  exact hN w.2 w'.2 z z' hp (by rw [h' z hz, k1]) (by rw [h' z' hz', k1])

/-- Every event of the product of an interval and a ball is separated from another one by signals to `U`. -/
theorem exists_separated_arrival {x₀ : X} {t₀ T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hfar : ∀ x ∈ U, δ < dist x₀ x)
    (hext : ∀ x ∈ U, ∃ z, dist x₀ z = δ ∧ dist x z = dist x x₀ + δ) {w : ℝ × X}
    (hw : w ∈ Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ δ) : ∃ w' ∈ Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ δ,
      (∃ x ∈ U, arrival w x < arrival w' x) ∧ ∃ x ∈ U, arrival w' x < arrival w x := by
  by_contra H
  have hcont : ∀ x : X, Continuous fun w : ℝ × X => arrival w x := fun x => by unfold arrival; fun_prop
  have hwδ : dist x₀ w.2 ≤ δ := by rw [dist_comm]; exact hw.2
  -- a point of the ball close to a point of `U`
  have hnear : ∀ x ∈ U, ∃ z, dist x₀ z = δ ∧ dist x₀ x = δ + dist z x := fun x hx => by
    obtain ⟨γ, h0, h1, hγ⟩ := hS x₀ x
    have hD := hfar x hx
    refine ⟨γ δ, ?_, ?_⟩
    · have := hγ 0 ⟨le_rfl, dist_nonneg⟩ δ ⟨hδ.le, hD.le⟩
      rwa [h0, sub_zero, abs_of_pos hδ] at this
    · have := hγ δ ⟨hδ.le, hD.le⟩ _ ⟨dist_nonneg, le_rfl⟩
      rw [h1, abs_of_pos (by linarith)] at this
      rw [this]; ring
  have hconn : IsPreconnected ((Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ δ) \ {w}) := by
    refine isPreconnected_prod_diff_singleton isPreconnected_Icc
      (isPreconnected_closedBall' hS x₀ δ) ⟨t₀ - T, ⟨le_rfl, by linarith⟩, t₀ + T, ⟨by linarith, le_rfl⟩,
      by intro k; linarith⟩ ?_ w
    obtain ⟨x, hx⟩ := hne
    obtain ⟨z, hz, -⟩ := hnear x hx
    exact ⟨x₀, mem_closedBall_self hδ.le, z, by rw [mem_closedBall, dist_comm, hz], fun k => by
      rw [k, dist_self] at hz; exact hδ.ne hz⟩
  have hA : IsClosed {w' : ℝ × X | ∀ x ∈ U, arrival w x ≤ arrival w' x} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (hcont x)
  have hB : IsClosed {w' : ℝ × X | ∀ x ∈ U, arrival w' x ≤ arrival w x} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun x _ => isClosed_le (hcont x) continuous_const
  have hAB : (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ δ) \ {w} ⊆ {w' : ℝ × X | ∀ x ∈ U, arrival w x ≤ arrival w' x} ∪
      {w' : ℝ × X | ∀ x ∈ U, arrival w' x ≤ arrival w x} := fun w' hw' => by
    by_contra k
    simp only [mem_union, mem_ofPred_eq, not_or, not_forall, not_le] at k
    obtain ⟨⟨x, hx, k1⟩, x', hx', k2⟩ := k
    exact H ⟨w', hw'.1, ⟨x', hx', k2⟩, x, hx, k1⟩
  have hdisj : (Icc (t₀ - T) (t₀ + T) ×ˢ closedBall x₀ δ) \ {w} ∩ ({w' : ℝ × X | ∀ x ∈ U, arrival w x ≤ arrival w' x} ∩
      {w' : ℝ × X | ∀ x ∈ U, arrival w' x ≤ arrival w x}) = ∅ := by
    refine eq_empty_of_forall_notMem fun w' ⟨h1, h2, h4⟩ => h1.2 ?_
    exact eq_of_arrival hS hN h3 hU hne fun x hx => le_antisymm (h4 x hx) (h2 x hx)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ hA hB hAB hdisj with h | h
  · -- `w` is the first event
    have key : ∀ x ∈ U, dist x₀ w.2 = δ ∧ dist x₀ x = dist x₀ w.2 + dist w.2 x := fun x hx => by
      obtain ⟨z, hz1, hz2⟩ := hnear x hx
      have k1 : arrival w x ≤ arrival (t₀ - T, z) x := by
        by_cases k : (t₀ - T, z) = w
        · rw [k]
        · exact h ⟨⟨⟨le_rfl, by simp only; linarith⟩, by rw [mem_closedBall, dist_comm]; exact hz1.le⟩, k⟩ x hx
      simp only [arrival] at k1
      have k2 := dist_triangle x₀ w.2 x
      have k3 := hw.1.1
      constructor <;> linarith
    refine h3.not_line hU hne (fun x => dist w.2 x) fun x hx x' hx' => ?_
    refine hN x₀ w.2 x x' (fun k => ?_) (key x hx).2 (key x' hx').2
    have := (key x hx).1
    rw [← k, dist_self] at this
    exact hδ.ne this
  · -- `w` is the last event
    have key : ∀ x ∈ U, dist w.2 x₀ = δ ∧ dist w.2 x = dist w.2 x₀ + dist x₀ x := fun x hx => by
      obtain ⟨z, hz1, hz2⟩ := hext x hx
      have k1 : arrival (t₀ + T, z) x ≤ arrival w x := by
        by_cases k : (t₀ + T, z) = w
        · rw [k]
        · exact h ⟨⟨⟨by simp only; linarith, le_rfl⟩, by rw [mem_closedBall, dist_comm]; exact hz1.le⟩, k⟩ x hx
      simp only [arrival] at k1
      rw [dist_comm z, hz2, dist_comm x] at k1
      have k2 := dist_triangle w.2 x₀ x
      have k3 := hw.1.2
      rw [dist_comm] at hwδ
      constructor <;> linarith
    refine h3.not_line hU hne (fun x => dist x₀ x) fun x hx x' hx' => ?_
    refine hN w.2 x₀ x x' (fun k => ?_) (key x hx).2 (key x' hx').2
    have := (key x hx).1
    rw [k, dist_self] at this
    exact hδ.ne this

omit hS hN h3 hU hne

/-! ### Separation -/

/-- One event of `𝒴` is strictly after `w` and spacelike separated from `w'`, and one is strictly after `w'` and
spacelike separated from `w`. -/
def Separates (𝒴 : Set (ℝ × X)) (w w' : ℝ × X) : Prop :=
  (∃ y ∈ 𝒴, Before w y ∧ Spacelike w' y) ∧ ∃ y ∈ 𝒴, Before w' y ∧ Spacelike w y

theorem Separates.symm {𝒴 : Set (ℝ × X)} {w w' : ℝ × X} (h : Separates 𝒴 w w') : Separates 𝒴 w' w := ⟨h.2, h.1⟩

theorem Separates.mono {𝒴 𝒴' : Set (ℝ × X)} {w w' : ℝ × X} (h : Separates 𝒴 w w') (h' : 𝒴 ⊆ 𝒴') :
    Separates 𝒴' w w' :=
  let ⟨⟨y, h1, h2⟩, z, h3, h4⟩ := h; ⟨⟨y, h' h1, h2⟩, z, h' h3, h4⟩

/-- The same for earlier events. -/
def SeparatesBefore (𝒴 : Set (ℝ × X)) (w w' : ℝ × X) : Prop :=
  (∃ y ∈ 𝒴, Before y w ∧ Spacelike y w') ∧ ∃ y ∈ 𝒴, Before y w' ∧ Spacelike y w

/-- The set `K`: a short interval of time and a small ball. -/
def box (z : ℝ × X) (δ : ℝ) : Set (ℝ × X) := Icc (z.1 - δ) (z.1 + δ) ×ˢ closedBall z.2 δ

theorem mem_box {z : ℝ × X} {δ : ℝ} (hδ : 0 ≤ δ) : z ∈ box z δ :=
  ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hδ⟩

theorem eventually_box_subset {z : ℝ × X} {V : Set (ℝ × X)} (hV : V ∈ 𝓝 z) : ∀ᶠ δ : ℝ in 𝓝[>] 0, box z δ ⊆ V := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hV
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ w hw
  refine h ?_
  rw [mem_ball, Prod.dist_eq, Real.dist_eq]
  exact max_lt ((abs_le.2 ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩).trans_lt hδ.2) (LE.le.trans_lt hw.2 hδ.2)

theorem isCompact_box [CompactSpace X] (z : ℝ × X) (δ : ℝ) : IsCompact (box z δ) :=
  isCompact_Icc.prod isClosed_closedBall.isCompact

theorem isPreconnected_box (hS : ShortestPaths X) (z : ℝ × X) (δ : ℝ) : IsPreconnected (box z δ) :=
  isPreconnected_Icc.prod (isPreconnected_closedBall' hS z.2 δ)

/-- Every event of the box is strictly related to another one. -/
theorem localIn_before {z : ℝ × X} {δ : ℝ} (hδ : 0 < δ) : LocalIn (fun a b => Before a b ∨ Before b a) (box z δ) := by
  intro w hw
  rcases le_or_gt w.1 z.1 with h | h
  · refine ⟨(z.1 + δ, w.2), ⟨⟨by simp only; linarith, le_rfl⟩, hw.2⟩, ?_⟩
    have k : Before w (z.1 + δ, w.2) := by simp only [Before, dist_self]; linarith
    filter_upwards [isOpen_before.mem_nhds (x := (w, (z.1 + δ, w.2))) k] with _ h using .inl h
  · refine ⟨(z.1 - δ, w.2), ⟨⟨le_rfl, by simp only; linarith⟩, hw.2⟩, ?_⟩
    have k : Before (z.1 - δ, w.2) w := by simp only [Before, dist_self]; linarith
    filter_upwards [(isOpen_before.preimage continuous_swap).mem_nhds (x := (w, (z.1 - δ, w.2))) k]
      with _ h using .inr h

/-- Every event of a small box is separated from another one by the samples in a neighborhood of the event at the place
`x₁` on the future light cone of the center. -/
theorem localIn_separates (hS : ShortestPaths X) (hN : NonBranching X) (h3 : ThreePoints X) {E : Set (ℝ × X)}
    (hE : Dense E) {z : ℝ × X} {x₁ : X} (hne : x₁ ≠ z.2)
    (hext : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ x in 𝓝 x₁, ∃ y, dist z.2 y = δ ∧ dist x y = dist x z.2 + δ)
    {𝒴 : Set (ℝ × X)} (h𝒴 : 𝒴 ∈ 𝓝 (z.1 + dist z.2 x₁, x₁)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, LocalIn (Separates (𝒴 ∩ E)) (box z δ) := by
  set D := dist z.2 x₁
  have hD : 0 < D := dist_pos.2 hne.symm
  have h1 : ∀ᶠ p : ℝ × X in 𝓝 (0, x₁), (z.1 + dist z.2 p.2 + p.1, p.2) ∈ interior 𝒴 := by
    have k : ContinuousAt (fun p : ℝ × X => (z.1 + dist z.2 p.2 + p.1, p.2)) (0, x₁) := by fun_prop
    refine k.eventually_mem (isOpen_interior.mem_nhds ?_)
    simp only [add_zero]
    exact mem_interior_iff_mem_nhds.2 h𝒴
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (ε / 2) (D / 4) by positivity), hext] with δ ⟨hδ, hδ'⟩ hext
  have hδε : 2 * δ < ε := by linarith [hδ'.trans_le (min_le_left _ _)]
  have hδD : δ < D / 4 := hδ'.trans_le (min_le_right _ _)
  obtain ⟨U₀, hU₀, hU₀o, hxU₀⟩ := _root_.eventually_nhds_iff.1 hext
  set U := U₀ ∩ ball x₁ (min ε (D / 4))
  have hU : IsOpen U := hU₀o.inter isOpen_ball
  have hxU : x₁ ∈ U := ⟨hxU₀, mem_ball_self (by positivity)⟩
  have hfar : ∀ x ∈ U, 2 * δ < dist z.2 x := fun x hx => by
    have k1 := dist_triangle z.2 x x₁
    have k2 : dist x x₁ < D / 4 := (mem_ball.1 hx.2).trans_le (min_le_right _ _)
    change D ≤ _ at k1
    linarith
  -- a sample between two arrivals
  have key : ∀ {w w' : ℝ × X} {x : X}, w ∈ box z δ → w' ∈ box z δ → x ∈ U → arrival w x < arrival w' x →
      ∃ y ∈ 𝒴 ∩ E, Before w y ∧ Spacelike w' y := fun {w w' x} hw hw' hx h => by
    have a1 := hfar x hx
    have a2 := dist_triangle z.2 w.2 x
    have a3 := dist_triangle z.2 w'.2 x
    have a4 := dist_triangle_left w.2 x z.2
    have a5 := dist_triangle_left w'.2 x z.2
    have a6 : dist z.2 w.2 ≤ δ := by rw [dist_comm]; exact hw.2
    have a7 : dist z.2 w'.2 ≤ δ := by rw [dist_comm]; exact hw'.2
    obtain ⟨⟨b1, b2⟩, -⟩ := hw
    obtain ⟨⟨b3, b4⟩, -⟩ := hw'
    simp only [arrival] at h
    set s := (w.1 + dist w.2 x + (w'.1 + dist w'.2 x)) / 2 with hs
    have c1 : ((s, x) : ℝ × X) ∈ interior 𝒴 := by
      have k := h1 (s - (z.1 + dist z.2 x), x) (by
        rw [mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs]
        refine max_lt ((abs_le.2 ⟨?_, ?_⟩).trans_lt hδε) ((mem_ball.1 hx.2).trans_le (min_le_left _ _)) <;> linarith)
      simpa only [add_sub_cancel] using k
    have c2 : Before w (s, x) := by simp only [Before]; linarith
    have c3 : Spacelike w' (s, x) := by simp only [Spacelike]; rw [abs_lt]; constructor <;> linarith
    obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hyE⟩ := hE.inter_open_nonempty _ ((isOpen_interior.inter
      (isOpen_before.preimage (by fun_prop : Continuous fun y => (w, y)))).inter
      (isOpen_spacelike.preimage (by fun_prop : Continuous fun y => (w', y)))) ⟨_, ⟨c1, c2⟩, c3⟩
    exact ⟨y, ⟨interior_subset hy1, hyE⟩, hy2, hy3⟩
  intro w hw
  obtain ⟨w', hw', ⟨x, hx, h2⟩, x', hx', h3⟩ := exists_separated_arrival hS hN h3 hU ⟨x₁, hxU⟩ (x₀ := z.2) (t₀ := z.1)
    hδ hδ (fun x hx => by linarith [hfar x hx]) (fun x hx => hU₀ x hx.1) hw
  obtain ⟨y, hy, c1, c2⟩ := key hw hw' hx h2
  obtain ⟨y', hy', c3, c4⟩ := key hw' hw hx' h3
  refine ⟨w', hw', ?_⟩
  filter_upwards [c1.eventually_left.prod_inl_nhds w', c4.eventually_left.prod_inl_nhds w',
    c2.eventually_left.prod_inr_nhds w, c3.eventually_left.prod_inr_nhds w] with p d1 d2 d3 d4
  exact ⟨⟨y, hy, d1, d3⟩, y', hy', d4, d2⟩

/-- The same for the past light cone. -/
theorem localIn_separatesBefore (hS : ShortestPaths X) (hN : NonBranching X) (h3 : ThreePoints X) {E : Set (ℝ × X)}
    (hE : Dense E) {z : ℝ × X} {x₁ : X} (hne : x₁ ≠ z.2)
    (hext : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ x in 𝓝 x₁, ∃ y, dist z.2 y = δ ∧ dist x y = dist x z.2 + δ)
    {𝒴 : Set (ℝ × X)} (h𝒴 : 𝒴 ∈ 𝓝 (z.1 - dist z.2 x₁, x₁)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, LocalIn (SeparatesBefore (𝒴 ∩ E)) (box z δ) := by
  let e : (ℝ × X) ≃ₜ (ℝ × X) := (Homeomorph.neg ℝ).prodCongr (.refl X)
  have he : ∀ p, e (e p) = p := fun p => Prod.ext (neg_neg _) rfl
  have hB : ∀ {p q : ℝ × X}, Before (e p) (e q) ↔ Before q p := fun {p q} => by
    change dist p.2 q.2 < -q.1 - -p.1 ↔ dist q.2 p.2 < p.1 - q.1
    rw [neg_sub_neg, dist_comm]
  have hSp : ∀ {p q : ℝ × X}, Spacelike (e p) (e q) ↔ Spacelike q p := fun {p q} => by
    change |-q.1 - -p.1| < dist p.2 q.2 ↔ |p.1 - q.1| < dist q.2 p.2
    rw [neg_sub_neg, dist_comm]
  have hbox : ∀ {δ p}, p ∈ box z δ → e p ∈ box (e z) δ := fun {δ p} hp =>
    ⟨⟨by change -z.1 - δ ≤ -p.1; linarith [hp.1.2], by change -p.1 ≤ -z.1 + δ; linarith [hp.1.1]⟩, hp.2⟩
  have hbox' : ∀ {δ p}, p ∈ box (e z) δ → e p ∈ box z δ := fun {δ p} hp => by
    have k1 : -z.1 - δ ≤ p.1 := hp.1.1
    have k2 : p.1 ≤ -z.1 + δ := hp.1.2
    exact ⟨⟨by change z.1 - δ ≤ -p.1; linarith, by change -p.1 ≤ z.1 + δ; linarith⟩, hp.2⟩
  have h𝒴' : e ⁻¹' 𝒴 ∈ 𝓝 ((e z).1 + dist (e z).2 x₁, x₁) := by
    refine e.continuous.continuousAt.preimage_mem_nhds ?_
    have : e ((e z).1 + dist (e z).2 x₁, x₁) = (z.1 - dist z.2 x₁, x₁) :=
      Prod.ext (by change -(-z.1 + dist z.2 x₁) = _; ring) rfl
    rwa [this]
  filter_upwards [localIn_separates hS hN h3 (hE.preimage e.isOpenMap) (z := e z) hne hext h𝒴'] with δ h w hw
  obtain ⟨w', hw', k⟩ := h (e w) (hbox hw)
  refine ⟨e w', hbox' hw', ?_⟩
  have k1 : Tendsto (fun p : (ℝ × X) × (ℝ × X) => (e p.1, e p.2)) (𝓝 (w, e w')) (𝓝 (e w, w')) := by
    have := (by fun_prop : Continuous fun p : (ℝ × X) × (ℝ × X) => (e p.1, e p.2)).tendsto (w, e w')
    rwa [he] at this
  filter_upwards [k1.eventually k] with p ⟨⟨y, hy, c1, c2⟩, y', hy', c3, c4⟩
  exact ⟨⟨e y, hy, hB.1 (by rwa [he]), hSp.1 (by rwa [he])⟩, e y', hy', hB.1 (by rwa [he]), hSp.1 (by rwa [he])⟩

end PhysicalMemory
