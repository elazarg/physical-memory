module

public import PhysicalMemory.Geometry.Collapse
public import PhysicalMemory.Geometry.Spread
public import PhysicalMemory.Geometry.Criterion
public import PhysicalMemory.Geometry.Similar
public import PhysicalMemory.Topology.Domain

/-!
# An inclusion of the sets of finite orders

If all finite orders over `X` occur over `Y`, for closed manifolds of the same dimension at least two, then the spaces
are similar, or every open set of events over `X` contains a region that is embedded in a plane wave. This is Theorem
1.2 of the geometry paper up to the last step, that such regions force constant curvature.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Bundle

/-- The two events are not lightlike related, and they are different. -/
def NotLight {X : Type*} [MetricSpace X] (p q : ℝ × X) : Prop := Before p q ∨ Before q p ∨ Spacelike p q

theorem NotLight.symm {X : Type*} [MetricSpace X] {p q : ℝ × X} (h : NotLight p q) : NotLight q p :=
  h.elim (fun k => .inr (.inl k)) fun h => h.elim .inl fun k => .inr (.inr k.symm)

/-- Close to every event there are events that are not lightlike related to finitely many given ones. -/
theorem exists_generic {X : Type*} [MetricSpace X] (s : Finset (ℝ × X)) {U : Set (ℝ × X)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ y ∈ U, ∀ x ∈ s, NotLight x y := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => obtain ⟨y, hy⟩ := hne; exact ⟨y, hy, by simp⟩
  | insert x s _ ih =>
    have ho : IsOpen {y | NotLight x y} := (isOpen_before.preimage (by fun_prop : Continuous fun y => (x, y))).union
      ((isOpen_before.preimage (by fun_prop : Continuous fun y => (y, x))).union
        (isOpen_spacelike.preimage (by fun_prop : Continuous fun y => (x, y))))
    obtain ⟨y, hy⟩ := hne
    have hne' : (U ∩ {y | NotLight x y}).Nonempty := by
      by_cases k : NotLight x y
      · exact ⟨y, hy, k⟩
      simp only [NotLight, not_or, Before, Spacelike, not_lt] at k
      obtain ⟨k1, k2, k3⟩ := k
      rw [dist_comm y.2] at k2
      rcases le_total x.1 y.1 with h | h
      · obtain ⟨y', h1, h2⟩ := exists_after (hU.mem_nhds hy)
        rw [abs_of_nonneg (sub_nonneg.2 h)] at k3
        exact ⟨y', h1, .inl (Causal.trans_before (q := y) k3 h2)⟩
      · obtain ⟨y', h1, h2⟩ := exists_before (hU.mem_nhds hy)
        rw [abs_of_nonpos (sub_nonpos.2 h)] at k3
        exact ⟨y', h1, .inr (.inl (h2.trans_causal (by unfold Causal; rw [dist_comm]; linarith)))⟩
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := ih (hU.inter ho) hne'
    exact ⟨z, z1, fun a ha => (Finset.mem_insert.1 ha).elim (fun k => k ▸ z2) (z3 a)⟩

/-- A sequence that is chosen step by step. -/
theorem exists_seq_of_finset {α : Type*} {P : ℕ → α → Prop} {r : α → α → Prop}
    (h : ∀ n (s : Finset α), ∃ y, P n y ∧ ∀ x ∈ s, r x y) : ∃ e : ℕ → α,
      (∀ n, P n (e n)) ∧ ∀ m n, m < n → r (e m) (e n) := by
  classical
  choose g h1 h2 using h
  let F : ℕ → Finset α := fun n => Nat.rec ∅ (fun n s => insert (g n s) s) n
  have hF : ∀ n, F (n + 1) = insert (g n (F n)) (F n) := fun n => rfl
  refine ⟨fun n => g n (F n), fun n => h1 _ _, fun m n hmn => h2 _ _ _ ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hF, Finset.mem_insert]
    rcases (Nat.lt_succ_iff.1 hmn).eq_or_lt with rfl | k
    · exact .inl rfl
    · exact .inr (ih k)

/-- A dense sequence of events, no two of them lightlike related. -/
theorem exists_samples (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] : ∃ e : ℕ → ℝ × X,
    Dense (range e) ∧ ∀ m n, m ≠ n → NotLight (e m) (e n) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (ℝ × X)
  obtain ⟨e, h1, h2⟩ := exists_seq_of_finset (P := fun n y => dist y (u n.unpair.1) < 1 / ((n.unpair.2 : ℝ) + 1))
    (r := NotLight) fun n s => exists_generic s (isOpen_ball (x := u n.unpair.1) (ε := 1 / ((n.unpair.2 : ℝ) + 1)))
      ⟨_, mem_ball_self (by positivity)⟩
  refine ⟨e, Metric.dense_iff.2 fun x r hr => ?_, fun m n hmn => ?_⟩
  · obtain ⟨y, hy, i, rfl⟩ := Metric.dense_iff.1 hu x (r / 2) (half_pos hr)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨e (Nat.pair i k), ?_, mem_range_self _⟩
    have := h1 (Nat.pair i k)
    rw [Nat.unpair_pair] at this
    have k2 := dist_triangle (e (Nat.pair i k)) (u i) x
    rw [mem_ball] at hy ⊢
    linarith
  · rcases lt_or_gt_of_ne hmn with k | k
    · exact h2 _ _ k
    · exact (h2 _ _ k).symm

/-- Maps that preserve strict comparisons converge along an ultrafilter, after a translation of the time. -/
theorem exists_limit_map {X Y : Type} [MetricSpace X] [MetricSpace Y] [ConnectedSpace X] [Nontrivial X] [CompactSpace Y]
    {E : Set (ℝ × X)} (hE : Dense E) {φ : ℕ → ℝ × X → ℝ × Y} (H : Preserves E φ) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) : ∃ (s : ℕ → ℝ) (f : ℝ × X → ℝ × Y),
      ∀ e ∈ E, Tendsto (fun n => delay (s n) (φ n e)) l (𝓝 (f e)) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨e₀, he₀⟩ : E.Nonempty := hE.nonempty_iff.2 ⟨(0, x₀)⟩
  let ψ (n : ℕ) (e : ℝ × X) : ℝ × Y := delay (-(φ n e₀).1) (φ n e)
  let Bdd (e : ℝ × X) : Prop := ∃ C : ℝ, ∀ᶠ n in (l : Filter ℕ), |(ψ n e).1| ≤ C
  have hstep : ∀ e ∈ E, ∀ e' ∈ E, Bdd e → Spacelike e e' → Bdd e' := by
    rintro e he e' he' ⟨C, hC⟩ hs
    refine ⟨C + Metric.diam (univ : Set Y), ?_⟩
    filter_upwards [hC, hl (H.spacelike e he e' he' hs)] with n h1 h2
    have h4 : Spacelike (ψ n e) (ψ n e') := spacelike_delay.2 h2
    have h4 : |(ψ n e').1 - (ψ n e).1| < dist (ψ n e).2 (ψ n e').2 := h4
    have h5 := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ (ψ n e).2) (mem_univ (ψ n e').2)
    have h6 := abs_sub_abs_le_abs_sub (ψ n e').1 (ψ n e).1
    linarith
  have hbdd : ∀ e ∈ E, Bdd e := by
    intro e he
    induction exists_chain hE he₀ he with
    | refl => exact ⟨0, by simp [ψ, delay]⟩
    | tail _ h ih => exact hstep _ h.1 _ h.2.1 (ih h.1) h.2.2
  have hlim : ∀ e ∈ E, ∃ y, Tendsto (fun n => ψ n e) l (𝓝 y) := by
    intro e he
    obtain ⟨C, hC⟩ := hbdd e he
    obtain ⟨y, -, hy⟩ := ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_univ (X := Y))).ultrafilter_le_nhds'
      (l.map fun n => ψ n e) (hC.mono fun n hn => ⟨abs_le.1 hn, trivial⟩)
    exact ⟨y, hy⟩
  have : Nonempty (ℝ × Y) := ⟨φ 0 e₀⟩
  choose! f hf using hlim
  exact ⟨_, f, hf⟩

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {E : Set (ℝ × X)} {φ : ℕ → ℝ × X → ℝ × Y} {l : Ultrafilter ℕ}
  {s : ℕ → ℝ} {f : ℝ × X → ℝ × Y}

theorem weakMap_of_tendsto [ProperSpace Y] (hY : NonBranching Y) (H : Preserves E φ) (hl : (l : Filter ℕ) ≤ atTop)
    (hf : ∀ e ∈ E, Tendsto (fun n => delay (s n) (φ n e)) l (𝓝 (f e))) : WeakMap (productOrder hY) f E where
  le p hp q hq h := isClosed_causal.mem_of_tendsto ((hf p hp).prodMk_nhds (hf q hq))
    (by
      filter_upwards [hl (H.before p hp q hq h)] with n k using (before_delay.2 k).causal)
  spacelike p hp q hq h h' := by
    obtain ⟨n, h1, h2⟩ := ((((hf p hp).prodMk_nhds (hf q hq)).eventually (isOpen_before.mem_nhds h')).and
      (hl (H.spacelike p hp q hq h))).exists
    exact (spacelike_delay.2 h2).not_causal (Before.causal h1)

omit [MetricSpace X] in
/-- If the limits of `p` and `q` are not strictly related, the margins of their images tend to zero. -/
theorem frequently_margin_lt (hl : (l : Filter ℕ) ≤ atTop)
    (hf : ∀ e ∈ E, Tendsto (fun n => delay (s n) (φ n e)) l (𝓝 (f e))) {p q : ℝ × X} (hp : p ∈ E) (hq : q ∈ E)
    (h : ¬ Before (f p) (f q)) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ n in atTop, margin (φ n p) (φ n q) < ε := by
  have hc : Continuous fun x : (ℝ × Y) × (ℝ × Y) => margin x.1 x.2 := by unfold margin; fun_prop
  have h1 : margin (f p) (f q) < ε := lt_of_le_of_lt (sub_nonpos.2 (not_lt.1 h)) hε
  have h2 : ∀ᶠ n in (l : Filter ℕ), margin (φ n p) (φ n q) < ε := by
    filter_upwards [((hc.tendsto _).comp ((hf p hp).prodMk_nhds (hf q hq))).eventually_lt_const h1] with n k
    simpa only [Function.comp, margin, delay, add_sub_add_left_eq_sub] using k
  exact h2.frequently.filter_mono hl

end

variable {d : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)]

/-- The set `O` of events over `X` has a continuous injective map to the points of a limit of the orders over `Y` close
to light rays, which preserves and reflects the strict order. -/
def WaveRegion (Y : Type) [MetricSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y] {X : Type} [MetricSpace X]
    (O : Set (ℝ × X)) : Prop :=
  ∃ (o : Y) (C : RayChart (EuclideanSpace ℝ (Fin (d + 1))) o)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (v₀ : EuclideanSpace ℝ (Fin (d + 1)))
    (ρ K : ℝ) (N : Magnified C A v₀ ρ K) (Ψ : ℝ × X → N.wave.Point), ContinuousOn Ψ O ∧ InjOn Ψ O ∧
      ∀ a ∈ O, ∀ b ∈ O, Before a b ↔ N.wave.Before (Ψ a) (Ψ b)

/-- If the limit of the maps preserves strict comparisons, the spaces are similar. -/
theorem similar_of_strict [CompactSpace Y] (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y) {e : ℕ → ℝ × X} (he : Dense (range e)) {f : ℝ × X → ℝ × Y}
    (hw : WeakMap (productOrder (hY.locallyNonBranching.nonBranching hY.shortestPaths)) f (range e))
    (hall : ∀ p ∈ range e, ∀ q ∈ range e, Before p q → Before (f p) (f q)) : Similar X Y := by
  have := hX.compact
  have := hX.connected
  have := hY.connected
  have : Nontrivial X := nontrivial_of_chartedSpace (d := d + 1) (by omega)
  have hYN := hY.locallyNonBranching.nonBranching hY.shortestPaths
  -- the limit preserves strict comparisons, and the theorem on all events applies
  have hP : PreservesStrict f (range e) := fun p hp q hq => ⟨hall p hp q hq, fun h => spacelike_iff.2
    ⟨hw.not_le he isOpen_univ (fun a ha b hb _ _ => hall a ha b hb) hp hq (mem_univ _) h,
      hw.not_le he isOpen_univ (fun a ha b hb _ _ => hall a ha b hb) hq hp (mem_univ _) h.symm⟩⟩
  refine similar_of_order (d := d + 1) (by omega) hX hY (exists_isomorphism
    (ι := {x : (ℝ × X) × (ℝ × X) // (x.1 ∈ range e ∧ x.2 ∈ range e) ∧ Before x.1 x.2}) (hX.wide (by omega)) hYN
    (fun _ => surjective_of_injective (d + 1)) he (fun i => i.1.1) (fun i => i.1.2) (fun i => i.2.1.1)
    (fun i => i.2.1.2) (fun U hU hne => ?_) (fun i => margin (f i.1.1) (f i.1.2))
    (fun i => sub_pos.2 (hall _ i.2.1.1 _ i.2.1.2 i.2.2)) fun S hS =>
      ⟨f, fun p hp q hq => hP p (hS hp) q (hS hq), fun _ _ _ => le_rfl⟩)
  obtain ⟨a, a1, a2⟩ := he.inter_open_nonempty U hU hne
  obtain ⟨x, b1, b2⟩ := exists_after (hU.mem_nhds a1)
  obtain ⟨b, ⟨c1, c2⟩, c3⟩ := he.inter_open_nonempty _ (hU.inter
    (isOpen_before.preimage (by fun_prop : Continuous fun y => (a, y)))) ⟨x, b1, b2⟩
  exact ⟨⟨(a, b), ⟨a2, c3⟩, c2⟩, a1, c1⟩

/-- The maps `φ` of the samples `S` collapse to a plane wave over `U`: a subsequence, after translations of the time,
converges at the samples in an open set `O` of events over `U`, in the coordinates of a limit of the orders over `Y`
close to light rays, and the limit extends to an embedding of `O`. -/
def CollapsesOver (d : ℕ) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y] (l : Ultrafilter ℕ) (S : Set (ℝ × X)) (φ : ℕ → ℝ × X → ℝ × Y)
    (U : Set X) (O : Set (ℝ × X)) : Prop :=
  IsOpen O ∧ O.Nonempty ∧ _root_.IsPreconnected O ∧ (∀ e ∈ O, e.2 ∈ U) ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (o : Y) (C : RayChart (EuclideanSpace ℝ (Fin (d + 1))) o)
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (v₀ : EuclideanSpace ℝ (Fin (d + 1)))
      (ρ K : ℝ) (N : Magnified C A v₀ ρ K) (τ : ℕ → ℝ) (Ψ : ℝ × X → N.wave.Point),
      ContinuousOn Ψ O ∧ InjOn Ψ O ∧ (∀ a ∈ O, ∀ b ∈ O, Before a b ↔ N.wave.Before (Ψ a) (Ψ b)) ∧
      ∀ e ∈ S, e ∈ O → N.TendsTo l (fun n e => delay (τ n) (φ (ψ n) e)) e (Ψ e)

/-- If the spaces are not similar, the maps of any dense set of samples collapse to a plane wave, over all places. -/
theorem similar_or_collapses (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r)
    {e : ℕ → ℝ × X} (he : Dense (range e)) (hgen : ∀ m n, m ≠ n → NotLight (e m) (e n)) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) :
    Similar X Y ∨ ∃ φ : ℕ → ℝ × X → ℝ × Y, Preserves (range e) φ ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ O, CollapsesOver d l (range e) φ U O := by
  classical
  have := hX.compact
  have := hX.connected
  have := hY.compact
  have := hY.connected
  have : Nontrivial X := nontrivial_of_chartedSpace (d := d + 1) (by omega)
  have hYN := hY.locallyNonBranching.nonBranching hY.shortestPaths
  -- the maps of finite sets of samples
  choose φ hφ using fun n : ℕ => exists_preservesStrict (Y := Y) hXY ((Finset.range n).image e)
  have hmem : ∀ p ∈ range e, ∀ᶠ n in atTop, p ∈ (Finset.range n).image e := by
    rintro _ ⟨i, rfl⟩
    filter_upwards [eventually_gt_atTop i] with n hn using Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)
  have H : Preserves (range e) φ :=
    ⟨fun p hp q hq h => ((hmem p hp).and (hmem q hq)).mono fun n k => (hφ n p k.1 q k.2).1 h,
      fun p hp q hq h => ((hmem p hp).and (hmem q hq)).mono fun n k => (hφ n p k.1 q k.2).2 h⟩
  refine or_iff_not_imp_right.2 fun hO => ?_
  push Not at hO
  obtain ⟨U₀, hOo, ⟨x₀, hx₀⟩, hO⟩ := hO φ H
  obtain ⟨s, f, hf⟩ := exists_limit_map he H hl
  have hw := weakMap_of_tendsto hYN H hl hf
  have hrel : ∀ p ∈ range e, ∀ q ∈ range e, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact hgen i j fun k => hij (k ▸ rfl)
  -- the strict relations over a small ball
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hOo _ hx₀
  have hstrict : StrictOver (productOrder hYN) f (range e) (ball x₀ (δ / 2)) := by
    intro p hp q hq hpN _ hpq
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := exists_after (p := p) (inter_mem hpq.eventually_left
      (ball_mem_nhds p (show 0 < δ / 2 by positivity)))
    have h1 : Before x q := h1
    obtain ⟨U, hU, hUo, hUx⟩ := _root_.eventually_nhds_iff.1 ((h1.eventually_left.and h3.eventually_right).and
      ((isOpen_ball (x := p) (ε := δ / 2)).mem_nhds h2 : ∀ᶠ y in 𝓝 x, y ∈ ball p (δ / 2)))
    obtain ⟨a, a1, a2⟩ := he.inter_open_nonempty U hUo ⟨x, hUx⟩
    obtain ⟨⟨a3, a4⟩, a5⟩ := hU a a1
    refine (productOrder hYN).before_of_before_of_le _ _ _ ?_ (hw.le a a2 q hq a3)
    by_contra hcon
    obtain ⟨O', b1, b2, b4, b3, ψ, hψ, o, C, A, v₀, ρ, K, N, τ, Ψ, c⟩ :=
      exists_embedding (d := d) (d' := d + 1) (by omega) hX hY he hrel H hp a2 a4
        (fun ε hε => frequently_margin_lt hl hf hp a2 hcon hε) hl
    refine hO O' ⟨b1, b2, b4, fun y hy => hball ?_, ψ, hψ, o, C, A, v₀, ρ, K, N, τ, Ψ, c⟩
    obtain ⟨k1, k2⟩ := b3 _ hy
    have k3 := dist_le_of_between k1.causal k2.causal
    have k4 : a.1 - p.1 < δ / 2 := by
      have := (le_max_left _ _).trans_lt (Prod.dist_eq (x := a) (y := p) ▸ mem_ball.1 a5)
      rw [Real.dist_eq] at this
      exact (le_abs_self _).trans_lt this
    have k5 : dist y.2 p.2 ≤ dist y p := (le_max_right _ _).trans_eq Prod.dist_eq.symm
    have k6 : dist p.2 x₀ < δ / 2 := hpN
    rw [mem_ball]
    linarith [dist_triangle y.2 p.2 x₀]
  have hall := hw.strict he hX.shortestPaths (hX.locallyNonBranching.nonBranching hX.shortestPaths)
    (threePoints_of_chartedSpace (d := d + 1) (by omega)) hX.locallyExtendable isOpen_ball
    ⟨x₀, mem_ball_self (show 0 < δ / 2 by positivity)⟩ hstrict
  exact similar_of_strict hd hX hY he hw hall

/-- Proposition 9.1 up to the step from regions of plane waves to constant curvature. -/
theorem similar_or_waveRegion (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y ∨ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ O : Set (ℝ × X), IsOpen O ∧ O.Nonempty ∧
      (∀ e ∈ O, e.2 ∈ U) ∧ WaveRegion (d := d) Y O := by
  have := hX.compact
  have := hX.connected
  obtain ⟨e, he, hgen⟩ := exists_samples X
  refine (similar_or_collapses hd hX hY hXY he hgen (Ultrafilter.of_le atTop)).imp_right ?_
  rintro ⟨φ, -, h⟩ U hU hne
  obtain ⟨O, h1, h2, -, h3, ψ, -, o, C, A, v₀, ρ, K, N, τ, Ψ, c1, c2, c3, -⟩ := h U hU hne
  exact ⟨O, h1, h2, h3, o, C, A, v₀, ρ, K, N, Ψ, c1, c2, c3⟩

end PhysicalMemory
