module

public import PhysicalMemory

/-!
# Audit of the statements of the geometry paper

The entry point for comparing Lean with the manuscript "Recovering Closed Riemannian Manifolds from Finite Causal
Orders", in the same form as `Paper.lean`. Only a part of the manuscript is formalized. Definitions are in
`PhysicalMemory/Geometry/`, and `OccursOver` is in `PhysicalMemory/Free.lean`.

The spaces are metric spaces, and events over `X` are the pairs `ℝ × X`. In place of a closed Riemannian manifold of
dimension at least two we ask for the properties that the proofs use:

* `Wide X`: close to every point there are a short shortest path through it and two points that are not in line with
  it.
* `NonBranching Y`: two shortest paths with a common beginning lie on one line.
* The invariance of domain, in the form that a continuous injective map from `X` to `Y` is onto.

That closed manifolds have these properties is not proved here. `flat_wide` and `flat_nonBranching` check the first
two in Euclidean space.
-/

@[expose] public section

namespace PaperGeometry

open PhysicalMemory Set

/-- `lem:strict`, Lemma 2.2, for a finite set of events: `OccursOver` does not allow lightlike related events, and the
order of the events occurs nevertheless. -/
theorem lem_strict {X : Type} [MetricSpace X] (S : Finset (ℝ × X)) :
    OccursOver X fun p q : S => dist p.1.2 q.1.2 < q.1.1 - p.1.1 :=
  occursOver_before S

/-- `lem:conformal`, Lemma 2.3, for similar spaces only. -/
theorem lem_similar {X Y : Type} [MetricSpace X] [MetricSpace Y] (c : ℝ) (hc : 0 < c) (f : X ≃ Y)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r] :
    OccursOver X r ↔ OccursOver Y r :=
  have h : Similar X Y := ⟨c, hc, f, hf⟩
  ⟨h.ordersSubset E r, h.symm.ordersSubset E r⟩

/-- `prop:support`, Proposition 3.3. The law `m` of one event only has to charge every nonempty open set. The set in the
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

/-- `lem:chains`, Lemma 6.2. -/
theorem lem_chains {X : Type} [MetricSpace X] [ConnectedSpace X] [Nontrivial X] (E : Set (ℝ × X)) (hE : Dense E)
    (e₁ e : ℝ × X) (h₁ : e₁ ∈ E) (h : e ∈ E) :
    Relation.ReflTransGen (fun p q => p ∈ E ∧ q ∈ E ∧ Spacelike p q) e₁ e :=
  exists_chain hE h₁ h

/-- `prop:extension`, Proposition 6.3. `D` is the set `E ∩ O`. `CausalOrder M` contains the properties (M1)–(M4), where
(M3) is weaker than in the paper: the time function need not be continuous, and there is one for each set
`{C | A ≤ C ≤ B}` in place of each compact set. -/
theorem prop_extension {X M : Type} [MetricSpace X] (hX : Wide X) [TopologicalSpace M] (𝒞 : CausalOrder M)
    (O D : Set (ℝ × X)) (hO : IsOpen O) (hD : D ⊆ O) (hdense : O ⊆ closure D) (f : ℝ × X → M)
    (h1 : ∀ p ∈ D, ∀ q ∈ D, Before p q → 𝒞.before (f p) (f q))
    (h2 : ∀ p ∈ D, ∀ q ∈ D, Spacelike p q → ¬ 𝒞.before (f p) (f q)) :
    ∃ F : ℝ × X → M, EqOn F f D ∧ ContinuousOn F O ∧ InjOn F O ∧
      (∀ p ∈ O, ∀ q ∈ O, Before p q ↔ 𝒞.before (F p) (F q)) ∧
      ∀ p ∈ O, ∀ q ∈ O, Spacelike p q → ¬ 𝒞.le (F p) (F q) ∧ ¬ 𝒞.le (F q) (F p) :=
  let ⟨F, h3, h4, h5, h6, h7⟩ := Extension.Data.exists_extension ⟨hO, hD, hdense, h1, h2⟩ hX
  ⟨F, h3, h4, h5, h6, fun p hp q hq h => ⟨h7 p hp q hq h, h7 q hq p hp h.symm⟩⟩

/-- `thm:criterion`, Theorem 6.1. The hypothesis `all` is Theorem 5.2, which is not proved here. -/
theorem thm_criterion {X Y : Type} [MetricSpace X] [MetricSpace Y] [ConnectedSpace X] [CompactSpace X]
    [Nontrivial X] [CompactSpace Y] (hd : Metric.diam (univ : Set X) = Metric.diam (univ : Set Y)) (hX : Wide X)
    (hY : NonBranching Y) (domain : ∀ ψ : X → Y, Continuous ψ → Function.Injective ψ → Function.Surjective ψ)
    (all : (∃ Φ : ℝ × X ≃ ℝ × Y, ∀ p q, Before p q ↔ Before (Φ p) (Φ q)) →
      ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y)
    {E : Set (ℝ × X)} (hE : Dense E) {ι : Type} (a b : ι → ℝ × X) (ha : ∀ i, a i ∈ E) (hb : ∀ i, b i ∈ E)
    (hab : ∀ U : Set (ℝ × X), IsOpen U → U.Nonempty → ∃ i, a i ∈ U ∧ b i ∈ U) (hlt : ∀ i, Before (a i) (b i)) :
    [Nonempty (X ≃ᵢ Y), ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ E,
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ S : Finset (ℝ × X), (S : Set (ℝ × X)) ⊆ E →
        ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S ∧
          ∀ i, a i ∈ S → b i ∈ S → c i ≤ (φ (b i)).1 - (φ (a i)).1 - dist (φ (a i)).2 (φ (b i)).2].TFAE :=
  criterion hd hX hY domain all hE a b ha hb hab hlt

/-- The remark after `thm:criterion`: without the numbers `c i`, statement (3) follows from the inclusion of the sets
of finite orders. -/
theorem finite_maps {X Y : Type} [MetricSpace X] [MetricSpace Y] [Nonempty Y]
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r)
    (S : Finset (ℝ × X)) : ∃ φ : ℝ × X → ℝ × Y, PreservesStrict φ S :=
  exists_preservesStrict hXY S

/-- A check of the definition of `Wide`. -/
theorem flat_wide {d : ℕ} (hd : 2 ≤ d) : Wide (EuclideanSpace ℝ (Fin d)) :=
  wide_euclidean hd

/-- A check of the definition of `NonBranching`. -/
theorem flat_nonBranching (d : ℕ) : NonBranching (EuclideanSpace ℝ (Fin d)) :=
  nonBranching_of_strictConvexSpace

end PaperGeometry
