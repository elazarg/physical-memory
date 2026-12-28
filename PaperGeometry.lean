module

public import PhysicalMemory

/-!
# Audit of the statements of the geometry paper

The entry point for comparing Lean with the manuscript "Recovering Closed Riemannian Manifolds from Finite Causal
Orders", in the same form as `Paper.lean`. Definitions are in `PhysicalMemory/Geometry/`, and `OccursOver` is in
`PhysicalMemory/Free.lean`.

Events over a space `X` are the pairs `ℝ × X`. `IsClosedRiemannian d X` says that `X` is a connected closed Riemannian
manifold of dimension `d`, in terms of the Riemannian manifolds of Mathlib: `ChartedSpace` gives the charts,
`RiemannianBundle` the inner products of the tangent spaces, and the distance is the infimum of the lengths of paths.
Where no more is used, the statements are for metric spaces.

Except for Lemma 2.3 and Corollary 1.4, Sections 2 to 6 use only the following properties of closed Riemannian
manifolds, which are proved in `PhysicalMemory/Geometry/Riemannian.lean`: any two points are joined by a shortest
path, close to a point shortest paths do not branch and are determined by their ends, and close to a point finite sets
of points of `ℝ^d` can be drawn on small scales with almost the right distances. Theorem 5.2 also uses that the square
of the distance is twice continuously differentiable close to the diagonal (`PhysicalMemory/Geometry/Distance.lean`).
Lemma 2.3 uses the velocities of shortest paths, and Corollary 1.4 the smoothness of similarities and the Hausdorff
measure.
-/

@[expose] public section

namespace PaperGeometry

open PhysicalMemory Set Manifold Bundle Metric Filter Topology
open scoped ContDiff

/-- `lem:strict`, Lemma 2.2, for a finite set of events: `OccursOver` does not allow lightlike related events, and the
order of the events occurs nevertheless. -/
theorem lem_strict {X : Type} [MetricSpace X] (S : Finset (ℝ × X)) :
    OccursOver X fun p q : S => dist p.1.2 q.1.2 < q.1.1 - p.1.1 :=
  occursOver_before S

/-- `lem:conformal`, Lemma 2.3. A conformal isometry is a continuously differentiable bijection with a continuously
differentiable inverse that preserves the metric `-dt² + g` up to a positive factor. The dimensions are positive. -/
theorem lem_conformal {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (e + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (e + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (e + 1) Y) (Φ : ℝ × X ≃ ℝ × Y)
    (h : IsConformalIsometry (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (e + 1))) 1 Φ)
    (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r] : OccursOver X r ↔ OccursOver Y r :=
  have h' := hX.ordersSubset_of_isConformalIsometry hY h
  ⟨h'.1 E r, h'.2 E r⟩

/-- The last sentence of Lemma 2.3, for all metric spaces. -/
theorem lem_similar {X Y : Type} [MetricSpace X] [MetricSpace Y] (c : ℝ) (hc : 0 < c) (f : X ≃ Y)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r] :
    OccursOver X r ↔ OccursOver Y r :=
  have h : Similar X Y := ⟨c, hc, f, hf⟩
  ⟨h.ordersSubset E r, h.symm.ordersSubset E r⟩

/-- `prop:dimension`, Proposition 3.1. -/
theorem prop_dimension {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [RiemannianBundle (fun y : Y => TangentSpace (𝓡 e) y)]
    (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian e Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    d ≤ e :=
  hX.dimension_le hY hXY

/-- `prop:support`, Proposition 3.2. The law `m` of one event only has to charge every nonempty open set. The set in the
second line consists of the families of events whose order is isomorphic to `r`. -/
theorem prop_support {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (m : MeasureTheory.Measure (ℝ × X)) [MeasureTheory.IsProbabilityMeasure m]
    [m.IsOpenPosMeasure] {σ : Type} [Fintype σ] (r : σ → σ → Prop) [IsStrictOrder σ r] :
    OccursOver X r ↔ 0 < MeasureTheory.Measure.pi (fun _ : σ => m)
      {z | ∃ e : σ ≃ σ, ∀ i j, r i j ↔ Before (z (e i)) (z (e j))} :=
  occursOver_iff_measure_pos m

/-- `prop:local`, Proposition 4.1. `Stack r k` is the poset `σ[k]`, and `LocalOver X r` says that every neighborhood of
some event contains a placement of `r`. -/
theorem prop_local {X : Type} [MetricSpace X] [CompactSpace X] [Nontrivial X] {σ : Type} (r : σ → σ → Prop) :
    LocalOver X r ↔ ∀ k, OccursOver X (Stack r k) :=
  localOver_iff

/-- `thm:allevents`, Theorem 5.2: if the orders on all events are isomorphic, the spaces are similar. -/
theorem thm_allevents {d : ℕ} (h2 : 2 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [RiemannianBundle (fun y : Y => TangentSpace (𝓡 d) y)]
    (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian d Y)
    (h : ∃ Φ : ℝ × X ≃ ℝ × Y, ∀ p q, Before p q ↔ Before (Φ p) (Φ q)) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y :=
  similar_of_order h2 hX hY h

/-- `lem:chains`, Lemma 6.2. -/
theorem lem_chains {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X] (E : Set (ℝ × X)) (hE : Dense E)
    (e₁ e : ℝ × X) (h₁ : e₁ ∈ E) (h : e ∈ E) :
    Relation.ReflTransGen (fun p q => p ∈ E ∧ q ∈ E ∧ Spacelike p q) e₁ e :=
  exists_chain hE h₁ h

/-- `prop:extension`, Proposition 6.3. `D` is the set `E ∩ O`. `CausalOrder M` contains the properties (M1)–(M4), where
(M3) is weaker than in the paper: the time function need not be continuous, and there is one for each set
`{C | A ≤ C ≤ B}` in place of each compact set. The dimension is at least two,
as everywhere in Section 6 of the paper. -/
theorem prop_extension {d : ℕ} (h2d : 2 ≤ d) {X M : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (hX : IsClosedRiemannian d X)
    [TopologicalSpace M] (𝒞 : CausalOrder M) (O D : Set (ℝ × X)) (hO : IsOpen O) (hD : D ⊆ O)
    (hdense : O ⊆ closure D) (f : ℝ × X → M)
    (h1 : ∀ p ∈ D, ∀ q ∈ D, Before p q → 𝒞.before (f p) (f q))
    (h2 : ∀ p ∈ D, ∀ q ∈ D, Spacelike p q → ¬ 𝒞.before (f p) (f q)) :
    ∃ F : ℝ × X → M, EqOn F f D ∧ ContinuousOn F O ∧ InjOn F O ∧
      (∀ p ∈ O, ∀ q ∈ O, Before p q ↔ 𝒞.before (F p) (F q)) ∧
      ∀ p ∈ O, ∀ q ∈ O, Spacelike p q → ¬ 𝒞.le (F p) (F q) ∧ ¬ 𝒞.le (F q) (F p) :=
  let ⟨F, h3, h4, h5, h6, h7⟩ := Extension.Data.exists_extension ⟨hO, hD, hdense, h1, h2⟩ (hX.wide h2d)
  ⟨F, h3, h4, h5, h6, fun p hp q hq h => ⟨h7 p hp q hq h, h7 q hq p hp h.symm⟩⟩

/-- `thm:criterion`, Theorem 6.1. -/
theorem thm_criterion {d : ℕ} (h2 : 2 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [RiemannianBundle (fun y : Y => TangentSpace (𝓡 d) y)]
    (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian d Y)
    (hd : Metric.diam (univ : Set X) = Metric.diam (univ : Set Y))
    {E : Set (ℝ × X)} (hE : Dense E) {ι : Type} (a b : ι → ℝ × X) (ha : ∀ i, a i ∈ E) (hb : ∀ i, b i ∈ E)
    (hab : ∀ U : Set (ℝ × X), IsOpen U → U.Nonempty → ∃ i, a i ∈ U ∧ b i ∈ U) (hlt : ∀ i, Before (a i) (b i)) :
    [Nonempty (X ≃ᵢ Y), ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ E,
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ S : Finset (ℝ × X), (S : Set (ℝ × X)) ⊆ E →
        ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S ∧
          ∀ i, a i ∈ S → b i ∈ S → c i ≤ (φ (b i)).1 - (φ (a i)).1 - dist (φ (a i)).2 (φ (b i)).2].TFAE :=
  have := hX.connected
  have := hY.connected
  have := hX.compact
  have := hY.compact
  have : Nontrivial X := nontrivial_of_chartedSpace (d := d) (by omega)
  criterion hd (hX.wide h2) (hY.locallyNonBranching.nonBranching hY.shortestPaths)
    (fun _ => surjective_of_injective d) (similar_of_order h2 hX hY) hE a b ha hb hab hlt

/-- The remark after `thm:criterion`: without the numbers `c i`, statement (3) follows from the inclusion of the sets
of finite orders. -/
theorem finite_maps {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty Y]
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r)
    (S : Finset (ℝ × X)) : ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S :=
  exists_preservesStrict hXY S

/-- `lem:waveorder`, Lemma 7.1, in another form: the orders on the events between `p n` and `p' n` converge when the
Lorentzian distance of the two tends to zero. The points of the limit are triples `(u, v, ζ)`, and `v` is in an open
interval `m.dom`. `χ n` gives the event with these coordinates. For large `n` every event between `p n` and `p' n` has
coordinates, in a compact set `K` that does not depend on `n`. That they are unique is not stated. The function
`m.sep` is `S` of the paper: `S(P, Q)` is the product of the differences of `u` and of `v`, minus `m.form` at `v, v'`,
a quadratic form in `(ζ, ζ')`. It is the limit of the squared time difference minus the squared distance of the
places, divided by the same quantity for `p n` and `p' n`. It is negative for some pairs that are not related. The
last two lines are part (3) of the lemma. For part (2), `CausalOrder` has the properties (M1)–(M4), with (M3) as in
`prop_extension`. `m.Null P Q` says that one of the points is before the other, but not strictly. Two different points
with this relation determine a null line, whose points all have this relation to each other. That these lines are the
null geodesics of a plane wave metric, and part (1), which finds `S` from a variational problem for this metric, are
not formalized. The origin of the coordinates is in the middle between the two events, not at the first. -/
theorem lem_waveorder {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)] (hX : IsClosedRiemannian (d + 1) X) :
    ∃ β > 0, ∀ p p' : ℕ → ℝ × X, (∀ n, Before (p n) (p' n)) → (∀ n, (p' n).1 - (p n).1 ≤ β / 2) →
      Tendsto (fun n => ((p' n).1 - (p n).1) ^ 2 - dist (p n).2 (p' n).2 ^ 2) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (m : WaveForm (EuclideanSpace ℝ (Fin d))) (𝒞 : CausalOrder m.Point)
        (χ : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ × X) (P₀ Q₀ : m.Point),
        (∀ P Q, 𝒞.before P Q ↔ P.1.2.1 < Q.1.2.1 ∧ 0 < m.sep P Q) ∧
        (∀ P Q, 𝒞.le P Q ↔ P.1.2.1 ≤ Q.1.2.1 ∧ 0 ≤ m.sep P Q ∧ (P.1.2.1 = Q.1.2.1 → P.1.1 ≤ Q.1.1)) ∧
        (∀ A B C C' : m.Point, A ≠ B → m.Null A B → m.Null A C → m.Null B C → m.Null A C' → m.Null B C' →
          m.Null C C') ∧
        P₀.1 = (-1 / 2, -1 / 2, 0) ∧ Q₀.1 = (1 / 2, 1 / 2, 0) ∧
        (∀ n, χ n P₀ = p (φ n) ∧ χ n Q₀ = p' (φ n)) ∧
        (∃ K : Set m.Point, IsCompact K ∧ ∀ᶠ n in atTop, ∀ y : ℝ × X, Causal (p (φ n)) y → Causal y (p' (φ n)) →
          ∃ D ∈ K, χ n D.1 = y) ∧
        ∀ (P Q : m.Point) (a b : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)), Tendsto a atTop (𝓝 P.1) →
          Tendsto b atTop (𝓝 Q.1) →
          Tendsto (fun n => (((χ n (b n)).1 - (χ n (a n)).1) ^ 2 - dist (χ n (a n)).2 (χ n (b n)).2 ^ 2) /
            (((p' (φ n)).1 - (p (φ n)).1) ^ 2 - dist (p (φ n)).2 (p' (φ n)).2 ^ 2)) atTop (𝓝 (m.sep P Q)) ∧
          (𝒞.before P Q → ∀ᶠ n in atTop, Before (χ n (a n)) (χ n (b n))) ∧
          ((∃ᶠ n in atTop, Causal (χ n (a n)) (χ n (b n))) → 𝒞.le P Q) :=
  hX.exists_limit_order

/-- `prop:magnify`, Proposition 8.2. The samples are the events in `S`, and no two of them are lightlike related. The
maps `φ n` preserve each strict comparison of samples from some `n` on. The margins of the images of `p` and `q` tend to
zero along a subsequence. Then there are two samples `a` and `b` strictly between `p` and `q` such that the set `O` of
all events between them is not empty and has a continuous injective map `Ψ` to the points of a limit order as in
`lem_waveorder`, which preserves and reflects the strict order. If the dimensions agree, its image is open, and `Ψ` is a
conformal diffeomorphism of class `C^2` onto it, for the metric recovered from the separation function. For every sample
in `O` the coordinates of its images converge to its value under `Ψ`. The function `χ n` assigns events to coordinates,
and the last two lines say that `m` is the limit of the orders of these events.

There are differences from the paper. The limits are taken along a given ultrafilter `l` and not along a
subsequence, and `S` need not be countable. The dimension of `W` may be different from that of `X`. -/
theorem prop_magnify {d d' : ℕ} (hd : 2 ≤ d') {W X : Type} [MetricSpace W] [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d')) W] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
    [RiemannianBundle (fun x : W => TangentSpace (𝓡 d') x)] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    (hW : IsClosedRiemannian d' W) (hX : IsClosedRiemannian (d + 1) X) {S : Set (ℝ × W)} (hS : Dense S)
    (hrel : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q) {φ : ℕ → ℝ × W → ℝ × X}
    (hb : ∀ p ∈ S, ∀ q ∈ S, Before p q → ∀ᶠ n in atTop, Before (φ n p) (φ n q))
    (hs : ∀ p ∈ S, ∀ q ∈ S, Spacelike p q → ∀ᶠ n in atTop, Spacelike (φ n p) (φ n q))
    {p q : ℝ × W} (hp : p ∈ S) (hq : q ∈ S) (hpq : Before p q)
    (hm : ∀ ε > 0, ∃ᶠ n in atTop, (φ n q).1 - (φ n p).1 - dist (φ n p).2 (φ n q).2 < ε)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) :
    ∃ a ∈ S, ∃ b ∈ S, Before p a ∧ Before a q ∧ Before p b ∧ Before b q ∧ ∃ O : Set (ℝ × W),
      O = {e | Before a e ∧ Before e b} ∧ O.Nonempty ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (m : WaveForm (EuclideanSpace ℝ (Fin d))) (Ψ : ℝ × W → m.Point)
        (χ : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ × X),
        ContinuousOn Ψ O ∧ InjOn Ψ O ∧ (d' = d + 1 → IsOpen (Ψ '' O)) ∧
        (d' = d + 1 →
          haveI : Nonempty W := ⟨p.2⟩
          WaveMap.ConformalOn (EuclideanSpace ℝ (Fin d')) m O (fun a => (Ψ a).1) 2) ∧
        (∀ a ∈ O, ∀ b ∈ O, Before a b ↔ (Ψ a).1.2.1 < (Ψ b).1.2.1 ∧ 0 < m.sep (Ψ a) (Ψ b)) ∧
        (∀ e ∈ S, e ∈ O → ∃ a : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d), Tendsto a l (𝓝 (Ψ e).1) ∧
          ∀ᶠ n in (l : Filter ℕ), χ n (a n) = φ (ψ n) e) ∧
        ∀ (P Q : m.Point) (a b : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)), Tendsto a l (𝓝 P.1) → Tendsto b l (𝓝 Q.1) →
          (m.Before P Q → ∀ᶠ n in (l : Filter ℕ), Before (χ n (a n)) (χ n (b n))) ∧
          ((∀ᶠ n in (l : Filter ℕ), Causal (χ n (a n)) (χ n (b n))) → m.Le P Q) := by
  obtain ⟨O, h1, h2, h3, h4, ψ, hψ, o, C, A, v₀, ρ, K, N, τ, Ψ, k1, k2, k3, k4⟩ :=
    exists_embedding hd hW hX hS hrel ⟨hb, hs⟩ hp hq hpq hm hl
  obtain ⟨a₀, ha, b₀, hb₀, i1, i2, i3, i4⟩ := exists_between_subset hS h1 h2
  refine ⟨a₀, ha, b₀, hb₀, (h4 _ i1).1, (h4 _ i1).2, (h4 _ i2).1, (h4 _ i2).2, _, rfl, i3, ψ, hψ, N.wave, Ψ,
    fun n P => delay (-τ n) (N.event n P), k1.mono i4, k2.mono i4, ?_, ?_, fun x hx y hy => k3 x (i4 hx) y (i4 hy),
    fun e he heO => ?_, fun P Q a b ha hb => ⟨fun k => ?_, fun k => ?_⟩⟩
  · rintro rfl
    exact N.wave.isOpen_image (isOpen_between a₀ b₀) (k1.mono i4) (k2.mono i4)
  · intro he
    have := hW.manifold
    have := hW.distance
    have := hW.smooth
    have := hW.compact
    have : Nonempty W := ⟨p.2⟩
    exact N.conformal hX.shortestPaths (isOpen_between a₀ b₀) (k1.mono i4) (k2.mono i4)
      (fun x hx y hy => k3 x (i4 hx) y (i4 hy)) (by simpa using hd) (by simpa using he)
  · obtain ⟨a, a1, a2⟩ := k4 e he (i4 heO)
    exact ⟨a, a1, a2.mono fun n k => (congrArg (delay (-τ n)) k).trans delay_neg_delay⟩
  · exact (N.eventually_before hl ha hb P.2 Q.2 k).mono fun n k => before_delay.2 k
  · exact N.le_of_causal hl ha hb P.2 Q.2 (k.mono fun n k => causal_delay.1 k)

/-- `thm:collapse`, Theorem 8.1. The samples and the maps are as in `prop_magnify`, and the spaces have the same
dimension, at least two. If the margins of the images of `p` and `q` tend to zero along a subsequence, then the
sectional curvature of `X` is constant on a nonempty open set `U` of places of events strictly between `p` and `q`.

`HasConstantCurvatureOn E X U k` says that for every point `q` of `U` the curvature tensor close to `q` is
`R(ζ, ξ) η = k (⟨ξ, η⟩ ζ - ⟨ζ, η⟩ ξ)`. It is computed from the metric in the chart at `q` by the usual formula
(`curv` and `christoffel`), because Mathlib has no curvature of Riemannian manifolds. The proof does not use the tensors
of Weyl and Cotton (`notes/CURVATURE.md`). -/
theorem thm_collapse {d : ℕ} (hd : 1 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y) {S : Set (ℝ × X)} (hS : Dense S)
    (hrel : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q) {φ : ℕ → ℝ × X → ℝ × Y}
    (hb : ∀ p ∈ S, ∀ q ∈ S, Before p q → ∀ᶠ n in atTop, Before (φ n p) (φ n q))
    (hs : ∀ p ∈ S, ∀ q ∈ S, Spacelike p q → ∀ᶠ n in atTop, Spacelike (φ n p) (φ n q))
    {p q : ℝ × X} (hp : p ∈ S) (hq : q ∈ S) (hpq : Before p q)
    (hm : ∀ ε > 0, ∃ᶠ n in atTop, (φ n q).1 - (φ n p).1 - dist (φ n p).2 (φ n q).2 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, ∃ t, Before p (t, x) ∧ Before (t, x) q) ∧
      ∃ k, HasConstantCurvatureOn (EuclideanSpace ℝ (Fin (d + 1))) X U k :=
  collapse_constantCurvature hd hX hY hS hrel ⟨hb, hs⟩ hp hq hpq hm

/-- `prop:variable`, Proposition 9.1. The dimension of the paper is `d + 1`. This is the part of `thm:inclusion`,
Theorem 1.2, for variable curvature. -/
theorem prop_variable {d : ℕ} (hd : 1 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y)
    (hvar : ¬ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 1))) X k)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y :=
  (similar_or_constantCurvature hd hX hY hXY).resolve_right hvar

/-- `thm:inclusion`, Theorem 1.2. The dimension of the paper is `d + 1`. `UnitSphere V` is the set of the unit vectors
of `V`, with the angle between two vectors as their distance. This is the length of the shortest arc between them. -/
theorem thm_inclusion {d : ℕ} (hd : 1 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y ∨ Similar X (UnitSphere (EuclideanSpace ℝ (Fin (d + 2)))) :=
  similar_or_unitSphere hd hX hY hXY

/-- `thm:main`, Theorem 1.1. The dimensions `d + 1` and `e + 1` are positive and need not be equal. In dimension one
both spaces are circles. -/
theorem thm_main {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (e + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (e + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (e + 1) Y) :
    (∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r ↔ OccursOver Y r) ↔
      Similar X Y :=
  ⟨hX.similar hY, fun h E _ r _ => ⟨h.ordersSubset E r, h.symm.ordersSubset E r⟩⟩

/-- `cor:equivalent`, Corollary 1.4. The conformal isometry in (3) is smooth, and so is its inverse. By `lem_conformal`
it is enough that they are continuously differentiable. In (4) the volume of `X` is the Hausdorff measure of its
dimension, which differs from the Riemannian volume by a constant factor. The law of the causal order of the events
`z i` consists of the probabilities that this order is isomorphic to `r`, for each `r` on a finite set. -/
theorem cor_equivalent {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (e + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (e + 1)) y)]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (e + 1) Y) : List.TFAE [
      Similar X Y,
      ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r ↔ OccursOver Y r,
      ∃ Φ : ℝ × X ≃ ℝ × Y,
        IsConformalIsometry (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (e + 1))) ∞ Φ,
      ∃ (m : MeasureTheory.Measure (ℝ × X)) (m' : MeasureTheory.Measure (ℝ × Y)),
        MeasureTheory.IsProbabilityMeasure m ∧ MeasureTheory.IsProbabilityMeasure m' ∧
        HasPositiveDensity (d + 1) m ∧ HasPositiveDensity (e + 1) m' ∧
        ∀ (σ : Type) [Fintype σ] (r : σ → σ → Prop),
          MeasureTheory.Measure.pi (fun _ : σ => m) {z | ∃ s : σ ≃ σ, ∀ i j, r i j ↔ Before (z (s i)) (z (s j))} =
          MeasureTheory.Measure.pi (fun _ : σ => m') {z | ∃ s : σ ≃ σ, ∀ i j, r i j ↔ Before (z (s i)) (z (s j))}] :=
  hX.tfae hY

/-- `thm:sphere`, Theorem 1.3, first part. Every closed manifold of dimension at least two has a metric of variable
curvature for which all finite orders over the round sphere occur, and other ones. Constant curvature is defined as in
`prop_variable`. -/
theorem thm_sphere {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 2))) X]
    [IsManifold (𝓡 (d + 2)) ∞ X] [CompactSpace X] [T3Space X] [ConnectedSpace X] :
    ∃ g : SmoothMetric (d + 2) X,
      letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x) := ⟨g.toRiemannianMetric⟩
      letI : MetricSpace X := metricSpaceOf g
      (¬ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2))) X k) ∧
      (∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
        OccursOver (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) r → OccursOver X r) ∧
      ¬ ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
        OccursOver X r → OccursOver (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) r :=
  exists_ordersSubset_unitSphere

/-- `thm:sphere`, Theorem 1.3, second part. On the sphere of dimension at least two there is an analytic function `f`
with values in `[0, 1]` such that for every `a > 0` the metric `(1 + a f) ^ 2 h` has these properties, where `h` is
the round metric. These metrics are real analytic, and they converge to `h` for `a → 0`, since `f` does not depend on
`a`. The differential of the inclusion of the sphere in the Euclidean space is `derivTo Subtype.val`. By
`sphere_round` the distance of `h` is the angle. -/
theorem thm_sphere_analytic {d : ℕ} :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 → ℝ,
      ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, ℝ) ω f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ a > 0,
      ∃ g : ContMDiffRiemannianMetric (𝓡 (d + 2)) ω (EuclideanSpace ℝ (Fin (d + 2)))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x),
        (∀ x v w, g.inner x v w = (1 + a * f x) ^ 2 *
          inner ℝ (derivTo (d := d + 2) Subtype.val x v) (derivTo (d := d + 2) Subtype.val x w)) ∧
        haveI := connectedSpace_sphere (d := d + 2) (by omega)
        letI : RiemannianBundle
            (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x) :=
          ⟨(smoothOfAnalytic g).toRiemannianMetric⟩
        letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) := metricSpaceOf (smoothOfAnalytic g)
        (¬ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2)))
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) k) ∧
        (∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
          OccursOver (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) r →
            OccursOver (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) r) ∧
        ¬ ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
          OccursOver (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) r →
            OccursOver (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) r :=
  exists_analytic_ordersSubset

/-- `lem:regular`, Lemma A.1. The given order isomorphism is smooth and conformal,
and its differential preserves the future timelike cone. -/
theorem lem_regular {d : ℕ} (h2 : 2 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [RiemannianBundle (fun y : Y => TangentSpace (𝓡 d) y)]
    (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian d Y)
    (Φ : ℝ × X ≃ ℝ × Y) (h : ∀ p q, Before p q ↔ Before (Φ p) (Φ q)) :
    IsConformalIsometry (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ∞ Φ ∧
      ∀ (p : ℝ × X) (v : ℝ × EuclideanSpace ℝ (Fin d)), speed p.2 v.2 < v.1 →
        let w := differential (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) Φ p v
        speed (Φ p).2 w.2 < w.1 := by
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  have := hX.compact
  have := hY.manifold
  have := hY.distance
  have := hY.smooth
  have := hY.compact
  exact hkmm_product (by simpa using h2) rfl Φ h

/-- `rem:local`. Strong causality in the diamond basis formulation, with the
local signed squared intervals of the remark. The factor scales the metric. -/
theorem rem_local {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ W H} {J : ModelWithCorners ℝ W' H'}
    [I.Boundaryless] [J.Boundaryless] [ChartedSpace H M] [ChartedSpace H' N]
    {R : M → M → Prop} {S : N → N → Prop} {Q : M → W → ℝ} {P : N → W' → ℝ}
    (A : HKMM.HasIntervals I R Q) (B : HKMM.HasIntervals J S P)
    (r : HKMM.DiamondBasis R) (s : HKMM.DiamondBasis S)
    (hn : 3 ≤ Module.finrank ℝ W) (he : Module.finrank ℝ W' = Module.finrank ℝ W)
    (f : M ≃ N) (h : ∀ x y, R x y ↔ S (f x) (f y)) :
    ContMDiff I J ∞ f ∧ ContMDiff J I ∞ f.symm ∧
    ∃ Ω : M → ℝ, (∀ x, 0 < Ω x) ∧ ∀ x v, P (f x) (mfderiv I J f x v) = Ω x * Q x v :=
  HKMM.hkmm A B r s hn he f h

/-- A check of the definition of the curvature: the metric `(1 - (k / 2) |x|²) ⟨v, w⟩` has the curvature `k` at the
origin. For `k = 1` it agrees up to second order with the unit sphere in stereographic coordinates. -/
theorem curvature_example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℝ) :
    CurvatureAt (fun x : E => (1 - k / 2 * ‖x‖ ^ 2) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) 0 k :=
  curvatureAt_roundMetric k

/-- A check of the definition of `IsClosedRiemannian`: every compact connected smooth manifold has Riemannian metrics,
and with the distance of any of them, `metricSpaceOf g`, it satisfies the definition. -/
theorem closed_exists {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] [CompactSpace X] [T3Space X] [ConnectedSpace X] :
    Nonempty (SmoothMetric d X) ∧ ∀ g : SmoothMetric d X,
      letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
      letI : MetricSpace X := metricSpaceOf g
      IsClosedRiemannian d X :=
  ⟨exists_metric, isClosedRiemannian_of_metric⟩

/-- The spheres of dimension `d ≥ 1` are examples. -/
theorem sphere_closed {d : ℕ} (hd : 1 ≤ d) : ∃ g : SmoothMetric d (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
    letI : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => TangentSpace (𝓡 d) x) :=
      ⟨g.toRiemannianMetric⟩
    haveI := connectedSpace_sphere hd
    letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := metricSpaceOf g
    IsClosedRiemannian d (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  exists_isClosedRiemannian_sphere hd

/-- A check of the definition of `UnitSphere`: the angle between two unit vectors is their distance for the metric that
the unit sphere has as a submanifold of the Euclidean space. -/
theorem sphere_round {d : ℕ} :
    ∃ h : ContMDiffRiemannianMetric (𝓡 (d + 1)) ω (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 => TangentSpace (𝓡 (d + 1)) x),
      (∀ x v w, h.inner x v w =
        inner ℝ (derivTo (d := d + 1) Subtype.val x v) (derivTo (d := d + 1) Subtype.val x w)) ∧
      haveI := connectedSpace_sphere (d := d + 1) (by omega)
      ∀ x y, dist (toUnitSphere x) (toUnitSphere y) = (metricSpaceOf (smoothOfAnalytic h)).dist x y :=
  exists_roundMetric

end PaperGeometry
