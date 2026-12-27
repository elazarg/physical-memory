module

public import PhysicalMemory.Geometry.Extension
public import PhysicalMemory.Free
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Tactic.TFAE
public import Mathlib.Logic.Relation

/-!
# Placing a countable set of events

Theorem 6.1 of the geometry paper, for compact metric spaces with three properties of closed Riemannian manifolds of
the same dimension at least two. The space `X` is `Wide`, shortest paths of `Y` do not branch, and a continuous
injective map from `X` to `Y` is onto.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

/-- The causal relations of events over `Y`. -/
def productOrder {Y : Type*} [MetricSpace Y] [ProperSpace Y] (hY : NonBranching Y) : CausalOrder (ℝ × Y) where
  before := Before
  le := Causal
  isOpen_before := isOpen_before
  isClosed_le := isClosed_causal
  refl := .refl
  trans _ _ _ := .trans
  antisymm _ _ := Causal.antisymm
  irrefl := Before.irrefl
  le_of_before _ _ := Before.causal
  before_of_le_of_before _ _ _ := Causal.trans_before
  before_of_before_of_le _ _ _ := Before.trans_causal
  corner a b c c' hab hne hbc hac hbc' hac' := by
    have h0 : a.2 ≠ b.2 := fun h => hac (Before.trans_causal (by
      have h1 : dist a.2 b.2 ≤ b.1 - a.1 := hab
      unfold Before
      rw [h, dist_self] at h1 ⊢
      exact lt_of_le_of_ne h1 fun h2 => hne (Prod.ext (by linarith) h)) hbc)
    have key : ∀ {c}, Causal b c → ¬ Before a c → c.1 - b.1 = dist b.2 c.2 ∧
        dist a.2 c.2 = dist a.2 b.2 + dist b.2 c.2 := by
      intro c hbc hac
      unfold Causal at *; unfold Before at hac
      have h1 := dist_triangle a.2 b.2 c.2
      constructor <;> linarith
    obtain ⟨h1, h2⟩ := key hbc hac
    obtain ⟨h3, h4⟩ := key hbc' hac'
    have h5 := hY _ _ _ _ h0 h2 h4
    rw [← h1, ← h3] at h5
    unfold Causal
    rcases abs_cases (c.1 - b.1 - (c'.1 - b.1)) with h | h
    · right; rw [dist_comm, ← h5]; linarith
    · left; rw [← h5]; linarith
  time _ _ := ⟨Prod.fst, fun C C' _ _ h hne => by
    have h1 : dist C.2 C'.2 ≤ C'.1 - C.1 := h
    refine lt_of_le_of_ne (by linarith [dist_nonneg (x := C.2) (y := C'.2)]) fun h2 => hne (Prod.ext h2 ?_)
    exact dist_le_zero.1 (by linarith)⟩
  isCompact_diamond a b := by
    refine (isCompact_closedBall a (b.1 - a.1)).of_isClosed_subset ?_ fun c ⟨h1, h2⟩ => ?_
    · exact (isClosed_causal.preimage (by fun_prop : Continuous fun c => (a, c))).inter
        (isClosed_causal.preimage (by fun_prop : Continuous fun c => (c, b)))
    · unfold Causal at h1 h2
      have h3 := dist_nonneg (x := a.2) (y := c.2)
      have h4 := dist_nonneg (x := c.2) (y := b.2)
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_comm c.2, abs_of_nonneg (by linarith)]
      exact max_le (by linarith) (by linarith)

/-- The map takes events that are strictly related to such events, and spacelike separated events to such events. -/
def PreservesStrict {X Y : Type*} [MetricSpace X] [MetricSpace Y] (φ : ℝ × X → ℝ × Y) (S : Set (ℝ × X)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, (Before p q → Before (φ p) (φ q)) ∧ (Spacelike p q → Spacelike (φ p) (φ q))

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Lemma 6.2. Two events of a dense set are joined by a finite chain in the set, in which successive events are
spacelike separated. -/
theorem exists_chain [ConnectedSpace X] [Nontrivial X] {E : Set (ℝ × X)} (hE : Dense E) {e₀ e : ℝ × X}
    (he₀ : e₀ ∈ E) (he : e ∈ E) : Relation.ReflTransGen (fun p q => p ∈ E ∧ q ∈ E ∧ Spacelike p q) e₀ e := by
  let C : Set (ℝ × X) := {w | w ∈ E ∧ Relation.ReflTransGen (fun p q => p ∈ E ∧ q ∈ E ∧ Spacelike p q) e₀ w}
  let U : Set (ℝ × X) := ⋃ w ∈ C, {p | Spacelike w p}
  have hsp : ∀ p : ℝ × X, ∃ u, Spacelike p u := fun p =>
    let ⟨y, hy⟩ := exists_ne p.2; ⟨(p.1, y), by simpa [Spacelike] using hy.symm⟩
  have hUo : IsOpen U := isOpen_biUnion fun w _ =>
    isOpen_spacelike.preimage (by fun_prop : Continuous fun x => (w, x))
  have hUn : U.Nonempty := let ⟨u, hu⟩ := hsp e₀; ⟨u, mem_biUnion (show e₀ ∈ C from ⟨he₀, .refl⟩) hu⟩
  have hUc : IsClosed U := by
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨u, hu⟩ := hsp p
    obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 (isOpen_spacelike.mem_nhds hu)
    obtain ⟨V₁, hV₁, hVo, hpV⟩ := mem_nhds_iff.1 hV
    obtain ⟨w', ⟨h1, h2⟩, h3⟩ := hE.inter_open_nonempty _ (hVo.inter hUo)
      (mem_closure_iff_nhds.1 hp _ (hVo.mem_nhds hpV))
    obtain ⟨u', h4, h5⟩ := mem_closure_iff_nhds.1 (hE u) V' hV'
    obtain ⟨w, ⟨hw, hwc⟩, h6⟩ := mem_iUnion₂.1 h2
    exact mem_biUnion (show u' ∈ C from
      ⟨h5, (hwc.tail ⟨hw, h3, h6⟩).tail ⟨h3, h5, hVV (mk_mem_prod (hV₁ h1) h4)⟩⟩)
      (Spacelike.symm (hVV (mk_mem_prod (hV₁ hpV) h4)))
  have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ hUn
  obtain ⟨w, ⟨hw, hwc⟩, h1⟩ := mem_iUnion₂.1 (hU ▸ mem_univ e : e ∈ U)
  exact hwc.tail ⟨hw, he, h1⟩

/-- Maps of finite sets of events that keep certain margins have a limit. -/
theorem exists_limit [ConnectedSpace X] [Nontrivial X] [CompactSpace Y] (hY : NonBranching Y) {E : Set (ℝ × X)}
    (hE : Dense E) {ι : Type*} (a b : ι → ℝ × X) (ha : ∀ i, a i ∈ E) (hb : ∀ i, b i ∈ E)
    (hab : ∀ U : Set (ℝ × X), IsOpen U → U.Nonempty → ∃ i, a i ∈ U ∧ b i ∈ U)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (h : ∀ S : Finset (ℝ × X), (S : Set (ℝ × X)) ⊆ E → ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S ∧
      ∀ i, a i ∈ S → b i ∈ S → c i ≤ (φ (b i)).1 - (φ (a i)).1 - dist (φ (a i)).2 (φ (b i)).2) :
    ∃ f : ℝ × X → ℝ × Y, Extension.Data (productOrder hY) f E univ := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨e₀, he₀⟩ : E.Nonempty := hE.nonempty_iff.2 ⟨(0, x₀)⟩
  choose φ hφ hm using fun S : Finset E => h (S.map (Function.Embedding.subtype _)) (by simp)
  have hmem : ∀ {S : Finset E} {e} (he : e ∈ E), ⟨e, he⟩ ∈ S → e ∈ S.map (Function.Embedding.subtype _) :=
    fun he h => Finset.mem_map.2 ⟨⟨_, he⟩, h, rfl⟩
  -- all of these maps take `e₀` to an event at the time zero
  let ψ (S : Finset E) (e : ℝ × X) : ℝ × Y := ((φ S e).1 - (φ S e₀).1, (φ S e).2)
  have hψb : ∀ S p q, Before (ψ S p) (ψ S q) ↔ Before (φ S p) (φ S q) := fun S p q => by
    simp only [Before, ψ, sub_sub_sub_cancel_right]
  have hψs : ∀ S p q, Spacelike (ψ S p) (ψ S q) ↔ Spacelike (φ S p) (φ S q) := fun S p q => by
    simp only [Spacelike, ψ, sub_sub_sub_cancel_right]
  have hev : ∀ e (he : e ∈ E), ∀ᶠ S : Finset E in atTop, e ∈ S.map (Function.Embedding.subtype _) := fun e he =>
    (eventually_ge_atTop {⟨e, he⟩}).mono fun S hS => hmem he (hS (Finset.mem_singleton_self _))
  -- the times are bounded for every event, by induction along a chain
  let Bdd (e : ℝ × X) : Prop := ∃ C : ℝ, ∀ᶠ S in atTop, |(ψ S e).1| ≤ C
  have hstep : ∀ e ∈ E, ∀ e' ∈ E, Bdd e → Spacelike e e' → Bdd e' := by
    rintro e he e' he' ⟨C, hC⟩ hs
    refine ⟨C + Metric.diam (univ : Set Y), ?_⟩
    filter_upwards [hC, hev e he, hev e' he'] with S h1 h2 h3
    have h4 : |(ψ S e').1 - (ψ S e).1| < dist (ψ S e).2 (ψ S e').2 := (hψs S e e').2 ((hφ S e h2 e' h3).2 hs)
    have h5 := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ (ψ S e).2) (mem_univ (ψ S e').2)
    have h6 := abs_sub_abs_le_abs_sub (ψ S e').1 (ψ S e).1
    linarith
  have hbdd : ∀ e ∈ E, Bdd e := by
    intro e he
    induction exists_chain hE he₀ he with
    | refl => exact ⟨0, by simp [ψ]⟩
    | tail _ h ih => exact hstep _ h.1 _ h.2.1 (ih h.1) h.2.2
  let 𝒰 : Ultrafilter (Finset E) := Ultrafilter.of atTop
  have h𝒰 : ∀ {p : Finset E → Prop}, (∀ᶠ S in atTop, p S) → ∀ᶠ S in 𝒰, p S := fun h => Ultrafilter.of_le _ h
  have hlim : ∀ e ∈ E, ∃ y, Tendsto (fun S => ψ S e) 𝒰 (𝓝 y) := by
    intro e he
    obtain ⟨C, hC⟩ := hbdd e he
    obtain ⟨y, -, hy⟩ := ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_univ (X := Y))).ultrafilter_le_nhds'
      (𝒰.map fun S => ψ S e) (h𝒰 (hC.mono fun S hS => ⟨abs_le.1 hS, trivial⟩))
    exact ⟨y, hy⟩
  have : Nonempty (ℝ × Y) := ⟨φ ∅ e₀⟩
  choose! f hf using hlim
  have hweak : ∀ p ∈ E, ∀ q ∈ E, Before p q → Causal (f p) (f q) := fun p hp q hq h =>
    isClosed_causal.mem_of_tendsto ((hf p hp).prodMk_nhds (hf q hq)) (h𝒰 (by
      filter_upwards [hev p hp, hev q hq] with S h1 h2
      exact ((hψb S p q).2 ((hφ S p h1 q h2).1 h)).causal))
  refine ⟨f, isOpen_univ, subset_univ _, fun p _ => hE p, fun p hp q hq h => ?_, fun p hp q hq h h' => ?_⟩
  · obtain ⟨i, ⟨h1, -⟩, -, h2⟩ := hab {e | Before p e ∧ Before e q}
      ((isOpen_before.preimage (by fun_prop : Continuous fun e => (p, e))).inter
        (isOpen_before.preimage (by fun_prop : Continuous fun e => (e, q)))) (by
          obtain ⟨e, h1, h2⟩ := exists_after (U := {e | Before e q}) h.eventually_left
          exact ⟨e, h2, h1⟩)
    have hi : Before (f (a i)) (f (b i)) := by
      have h3 : c i ≤ (f (b i)).1 - (f (a i)).1 - dist (f (a i)).2 (f (b i)).2 := by
        refine ge_of_tendsto (f := fun S => (ψ S (b i)).1 - (ψ S (a i)).1 -
          dist (ψ S (a i)).2 (ψ S (b i)).2) (x := (𝒰 : Filter (Finset E))) ?_ (h𝒰 ?_)
        · have t1 := hf _ (ha i)
          have t2 := hf _ (hb i)
          exact (((continuous_fst.tendsto _).comp t2).sub ((continuous_fst.tendsto _).comp t1)).sub
            (((continuous_snd.tendsto _).comp t1).dist ((continuous_snd.tendsto _).comp t2))
        · filter_upwards [hev _ (ha i), hev _ (hb i)] with S h1 h2
          have := hm S i h1 h2
          simp only [ψ]; linarith
      unfold Before; linarith [hc i]
    exact ((hweak p hp _ (ha i) h1).trans_before hi).trans_causal (hweak _ (hb i) q hq h2)
  · have h1 : ∀ᶠ S in (𝒰 : Filter (Finset E)), Before (ψ S p) (ψ S q) :=
      ((hf p hp).prodMk_nhds (hf q hq)).eventually (isOpen_before.mem_nhds h')
    obtain ⟨S, h2, h3, h4⟩ := (h1.and (h𝒰 ((hev p hp).and (hev q hq)))).exists
    exact ((hψs S p q).2 ((hφ S p h3 q h4).2 h)).not_causal h2.causal

/-- A continuous map of all events that preserves the relations is onto, if this holds for continuous injective maps
from `X` to `Y`. -/
theorem surjective_of_relations [CompactSpace X] [Nontrivial X]
    (hXY : ∀ ψ : X → Y, Continuous ψ → Function.Injective ψ → Function.Surjective ψ) {F : ℝ × X → ℝ × Y}
    (hF : Continuous F) (hb : ∀ p q, Before p q → Before (F p) (F q))
    (hs : ∀ p q, Spacelike p q → ¬ Causal (F p) (F q)) : Function.Surjective F := by
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  have hinj : ∀ t, Function.Injective fun x => (F (t, x)).2 := by
    intro t x x' (h : (F (t, x)).2 = (F (t, x')).2)
    by_contra hne
    have h1 : Spacelike (t, x) (t, x') := by simpa [Spacelike] using hne
    rcases le_total (F (t, x)).1 (F (t, x')).1 with h2 | h2
    · exact hs _ _ h1 (by unfold Causal; rw [h, dist_self]; linarith)
    · exact hs _ _ h1.symm (by unfold Causal; rw [h, dist_self]; linarith)
  choose ξ hξ using fun y t => hXY (fun x => (F (t, x)).2) (by fun_prop) (hinj t) y
  have hξ : ∀ y t, (F (t, ξ y t)).2 = y := hξ
  have hcont : ∀ y, Continuous (ξ y) := fun y => continuous_iff_continuousAt.2 fun t =>
    tendsto_nhds_of_unique_mapClusterPt fun x' hx' => by
      by_contra hne
      have h1 : (F (t, x')).2 ≠ y := fun h => hne (hinj t (h.trans (hξ y t).symm))
      obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1
        ((isOpen_ne_fun (by fun_prop : Continuous fun p => (F p).2) continuous_const).mem_nhds h1)
      obtain ⟨s, h2, h3⟩ := ((hx'.frequently hV').and_eventually hV).exists
      exact hVV (mk_mem_prod h3 h2) (hξ y s)
  let θ (t : ℝ) : ℝ := (F (t, x₀)).1
  let D : ℝ := Metric.diam (univ : Set X) + 1
  have hD : 0 < D := by have := Metric.diam_nonneg (s := (univ : Set X)); simp only [D]; linarith
  have hd : ∀ x x' : X, dist x x' < D := fun x x' =>
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ x')).trans_lt (lt_add_one _)
  have h1 : ∀ t x, Before (F (t - D, x₀)) (F (t, x)) := fun t x => hb _ _ (by simpa [Before] using hd x₀ x)
  have h2 : ∀ t x, Before (F (t, x)) (F (t + D, x₀)) := fun t x => hb _ _ (by simpa [Before] using hd x x₀)
  -- the time grows by a fixed amount
  let y₀ := (F (0, x₀)).2
  let y₁ := (F (0, x₁)).2
  have hy : 0 < dist y₀ y₁ := dist_pos.2 fun h => hx (hinj 0 h)
  have hgrow : ∀ t, θ (t - D) + dist y₀ y₁ / 2 ≤ θ (t + D) := by
    intro t
    have key : ∀ y, dist y (F (t - D, x₀)).2 < θ (t + D) - θ (t - D) := fun y => by
      have h3 := h1 t (ξ y t)
      have h4 := (h2 t (ξ y t)).lt
      unfold Before at h3
      rw [hξ, dist_comm] at h3
      simp only [θ]; linarith
    linarith [key y₀, key y₁, dist_triangle_right y₀ y₁ (F (t - D, x₀)).2]
  have hup : ∀ n : ℕ, θ 0 + n * (dist y₀ y₁ / 2) ≤ θ (n * (2 * D)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := hgrow (n * (2 * D) + D)
      rw [add_sub_cancel_right, show n * (2 * D) + D + D = ((n + 1 : ℕ) : ℝ) * (2 * D) by push_cast; ring] at h3
      push_cast at h3 ⊢; linarith
  have hdown : ∀ n : ℕ, θ (-(n * (2 * D))) ≤ θ 0 - n * (dist y₀ y₁ / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := hgrow (-(n * (2 * D)) - D)
      rw [sub_add_cancel, show -(n * (2 * D)) - D - D = -(((n + 1 : ℕ) : ℝ) * (2 * D)) by push_cast; ring] at h3
      push_cast at h3 ⊢; linarith
  rintro ⟨τ, y⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|τ - θ 0| / (dist y₀ y₁ / 2))
  rw [div_lt_iff₀ (by linarith)] at hn
  obtain ⟨t, ht⟩ : τ ∈ range fun t => (F (t, ξ y t)).1 := by
    have hc := hcont y
    refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨-(n * (2 * D)) - D, ?_⟩ ⟨n * (2 * D) + D, ?_⟩
    · have h3 := (h2 (-(n * (2 * D)) - D) (ξ y (-(n * (2 * D)) - D))).lt
      rw [sub_add_cancel] at h3
      have h4 := hdown n
      simp only [θ] at h4 hn
      linarith [neg_abs_le (τ - (F (0, x₀)).1)]
    · have h3 := (h1 (n * (2 * D) + D) (ξ y (n * (2 * D) + D))).lt
      rw [add_sub_cancel_right] at h3
      have h4 := hup n
      simp only [θ] at h4 hn
      linarith [le_abs_self (τ - (F (0, x₀)).1)]
  exact ⟨(t, ξ y t), Prod.ext ht (hξ y t)⟩

/-- The implication from (3) in Theorem 6.1, up to the theorem on the order on all events. -/
theorem exists_isomorphism [ConnectedSpace X] [CompactSpace X] [Nontrivial X] [CompactSpace Y] (hX : Wide X)
    (hY : NonBranching Y) (hXY : ∀ ψ : X → Y, Continuous ψ → Function.Injective ψ → Function.Surjective ψ)
    {E : Set (ℝ × X)} (hE : Dense E) {ι : Type*} (a b : ι → ℝ × X) (ha : ∀ i, a i ∈ E) (hb : ∀ i, b i ∈ E)
    (hab : ∀ U : Set (ℝ × X), IsOpen U → U.Nonempty → ∃ i, a i ∈ U ∧ b i ∈ U)
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (h : ∀ S : Finset (ℝ × X), (S : Set (ℝ × X)) ⊆ E → ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S ∧
      ∀ i, a i ∈ S → b i ∈ S → c i ≤ (φ (b i)).1 - (φ (a i)).1 - dist (φ (a i)).2 (φ (b i)).2) :
    ∃ Φ : ℝ × X ≃ ℝ × Y, ∀ p q, Before p q ↔ Before (Φ p) (Φ q) := by
  obtain ⟨f, H⟩ := exists_limit hY hE a b ha hb hab c hc h
  obtain ⟨F, -, h1, h2, h3, h4⟩ := H.exists_extension hX
  exact ⟨.ofBijective F ⟨injOn_univ.1 h2, surjective_of_relations hXY (continuousOn_univ.1 h1)
    (fun p q => (h3 p trivial q trivial).1) fun p q => h4 p trivial q trivial⟩, fun p q => h3 p trivial q trivial⟩

/-- If the time is slowed down a little, finitely many events keep their strict relations, and no two are lightlike
related. -/
theorem exists_slow {X σ : Type} [MetricSpace X] [Finite σ] (z : σ → ℝ × X) : ∃ ε > 0,
    (∀ i j, Before (z i) (z j) → dist (z i).2 (z j).2 < ε * (z j).1 - ε * (z i).1) ∧
      ∀ i j, z i ≠ z j → ¬ Before (z i) (z j) → ¬ Before (z j) (z i) →
        |ε * (z j).1 - ε * (z i).1| < dist (z i).2 (z j).2 := by
  have h : ∀ i j, ∀ᶠ ε in 𝓝[<] (1 : ℝ), Before (z i) (z j) →
      dist (z i).2 (z j).2 < ε * (z j).1 - ε * (z i).1 := by
    intro i j
    by_cases hx : Before (z i) (z j)
    · refine Eventually.mono (nhdsWithin_le_nhds ((isOpen_lt continuous_const (by fun_prop :
        Continuous fun ε : ℝ => ε * (z j).1 - ε * (z i).1)).mem_nhds (?_ : dist _ _ < _))) fun ε h _ => h
      simpa [Before] using hx
    · exact .of_forall fun _ h => absurd h hx
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((eventually_all.2 fun i => eventually_all.2 (h i)).and (mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (zero_lt_one' ℝ)))).and self_mem_nhdsWithin).exists
  have h2 : 0 < ε := h2
  have h3 : ε < 1 := h3
  refine ⟨ε, h2, h1, fun p q hne hpq hqp => ?_⟩
  have h4 : |(z q).1 - (z p).1| ≤ dist (z p).2 (z q).2 := by
    unfold Before at hpq hqp
    rw [dist_comm] at hqp
    rw [abs_le]; constructor <;> linarith
  have h5 : 0 < dist (z p).2 (z q).2 := by
    refine dist_pos.2 fun h => hne (Prod.ext ?_ h)
    rw [h, dist_self, abs_nonpos_iff] at h4; linarith
  rw [← mul_sub, abs_mul, abs_of_pos h2]
  nlinarith

/-- Lemma 2.2. The order of finitely many events occurs, also if some of them are lightlike related. -/
theorem occursOver_before {X : Type} [MetricSpace X] (S : Finset (ℝ × X)) :
    OccursOver X fun p q : S => Before p.1 q.1 := by
  obtain ⟨ε, -, h1, h2⟩ := exists_slow fun p : S => p.1
  exact ⟨fun p => ε * p.1.1, fun p => p.1.2, h1, fun p q h => h2 p q fun h' => h (Subtype.ext h')⟩

/-- A finite set of events over `X` has a map to events over `Y` that preserves strict comparisons, if all
orders that occur over `X` occur over `Y`. -/
theorem exists_preservesStrict {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty Y]
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r)
    (S : Finset (ℝ × X)) : ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S := by
  classical
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hr : IsStrictOrder S fun p q => Before p.1 q.1 :=
    { irrefl := fun p => Before.irrefl _, trans := fun _ _ _ => Before.trans }
  obtain ⟨t, y, h1, h2⟩ := hXY S _ (occursOver_before S)
  refine ⟨fun p => if h : p ∈ S then (t ⟨p, h⟩, y ⟨p, h⟩) else (0, y₀), fun p hp q hq => ?_⟩
  have hp : p ∈ S := hp
  have hq : q ∈ S := hq
  simp only [hp, hq, dite_true]
  refine ⟨fun h => h1 ⟨p, hp⟩ ⟨q, hq⟩ h, fun h => h2 ⟨p, hp⟩ ⟨q, hq⟩ (fun he => ?_)
    (fun h' => h.not_causal h'.causal) fun h' => h.symm.not_causal h'.causal⟩
  obtain rfl : p = q := congrArg Subtype.val he
  exact h.not_causal (.refl p)

/-- Theorem 6.1, with the theorem on the order on all events as a hypothesis. -/
theorem criterion {X Y : Type} [MetricSpace X] [MetricSpace Y] [ConnectedSpace X] [CompactSpace X] [Nontrivial X]
    [CompactSpace Y] (hd : Metric.diam (univ : Set X) = Metric.diam (univ : Set Y)) (hX : Wide X)
    (hY : NonBranching Y) (hXY : ∀ ψ : X → Y, Continuous ψ → Function.Injective ψ → Function.Surjective ψ)
    (all : (∃ Φ : ℝ × X ≃ ℝ × Y, ∀ p q, Before p q ↔ Before (Φ p) (Φ q)) → Similar X Y)
    {E : Set (ℝ × X)} (hE : Dense E) {ι : Type} (a b : ι → ℝ × X) (ha : ∀ i, a i ∈ E) (hb : ∀ i, b i ∈ E)
    (hab : ∀ U : Set (ℝ × X), IsOpen U → U.Nonempty → ∃ i, a i ∈ U ∧ b i ∈ U) (hlt : ∀ i, Before (a i) (b i)) :
    [Nonempty (X ≃ᵢ Y), ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ E,
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ S : Finset (ℝ × X), (S : Set (ℝ × X)) ⊆ E →
        ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S ∧
          ∀ i, a i ∈ S → b i ∈ S → c i ≤ (φ (b i)).1 - (φ (a i)).1 - dist (φ (a i)).2 (φ (b i)).2].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨f⟩
    exact ⟨fun p => (p.1, f p.2), fun p _ q _ => by simp [Before, Spacelike, f.dist_eq]⟩
  tfae_have 2 → 3 := by
    rintro ⟨φ, hφ⟩
    exact ⟨fun i => (φ (b i)).1 - (φ (a i)).1 - dist (φ (a i)).2 (φ (b i)).2,
      fun i => sub_pos.2 ((hφ _ (ha i) _ (hb i)).1 (hlt i)),
      fun S hS => ⟨φ, fun p hp q hq => hφ p (hS hp) q (hS hq), fun _ _ _ => le_rfl⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, h⟩
    obtain ⟨k, hk, f, hf⟩ := all (exists_isomorphism hX hY hXY hE a b ha hb hab c hc h)
    -- the diameters agree, so the factor is one
    have h1 : ∀ x x' : X, dist x x' ≤ Metric.diam (univ : Set X) := fun x x' =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ x')
    have h2 : ∀ y y' : Y, dist y y' ≤ Metric.diam (univ : Set Y) := fun y y' =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ y')
    obtain ⟨x, x', hx⟩ := exists_pair_ne X
    have h0 : 0 < Metric.diam (univ : Set X) := (dist_pos.2 hx).trans_le (h1 x x')
    have h3 : Metric.diam (univ : Set X) ≤ Metric.diam (univ : Set Y) / k :=
      Metric.diam_le_of_forall_dist_le (by rw [← hd]; positivity) fun x _ x' _ => by
        rw [le_div_iff₀ hk, mul_comm, ← hf]; exact h2 _ _
    have h4 : Metric.diam (univ : Set Y) ≤ k * Metric.diam (univ : Set X) :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y _ y' _ => by
        obtain ⟨x, rfl⟩ := f.surjective y
        obtain ⟨x', rfl⟩ := f.surjective y'
        rw [hf]; exact mul_le_mul_of_nonneg_left (h1 _ _) hk.le
    rw [le_div_iff₀ hk, ← hd] at h3
    rw [← hd] at h4
    have h5 : k = 1 := le_antisymm (by nlinarith) (by nlinarith)
    exact ⟨⟨f, Isometry.of_dist_eq fun x x' => (hf x x').trans (by rw [h5, one_mul])⟩⟩
  tfae_finish

end PhysicalMemory
