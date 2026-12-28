module

public import PhysicalMemory.Geometry.Volume
public import PhysicalMemory.Geometry.Main

/-!
# Finite orders, conformal isometries and random events

For closed Riemannian manifolds similarity, equality of the finite orders, a conformal isometry of the spacetimes, and
equality of the laws of the orders of random events are equivalent. This is Corollary 1.4 of the geometry paper.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Manifold Module Bundle MeasureTheory Measure
open scoped ContDiff

/-- An isomorphism of the orders of all events maps the finite orders over `X` to finite orders over `Y`. -/
theorem OrderMap.ordersSubset {X Y : Type} [MetricSpace X] [MetricSpace Y] [ConnectedSpace Y] [Nontrivial Y]
    (Φ : OrderMap X Y) : OrdersSubset X Y := by
  rintro E _ r _ ⟨t, x, h1, h2⟩
  refine occursOver_of_iff (fun e => Φ (t e, x e)) fun i j =>
    Iff.trans ⟨h1 i j, fun h => ?_⟩ (Φ.before (t i, x i) (t j, x j)).symm
  have h : dist (x i) (x j) < t j - t i := h
  by_contra h3
  by_cases h4 : r j i
  · have := h1 j i h4
    linarith [dist_nonneg (x := x i) (y := x j), dist_nonneg (x := x j) (y := x i)]
  · by_cases h5 : i = j
    · subst h5; simp at h
    · linarith [h2 i j h5 h3 h4, le_abs_self (t j - t i)]

section

variable {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (e + 1))) Y]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (e + 1)) y)]

namespace IsClosedRiemannian

/-- Lemma 2.3. Spaces with conformally isometric spacetimes have the same finite orders. -/
theorem ordersSubset_of_isConformalIsometry (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (e + 1) Y)
    {Φ : ℝ × X ≃ ℝ × Y}
    (h : IsConformalIsometry (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (e + 1))) 1 Φ) :
    OrdersSubset X Y ∧ OrdersSubset Y X := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  have := hX.compact
  have := hX.connected
  have := hY.manifold
  have := hY.smooth
  have := hY.distance
  have := hY.compact
  have := hY.connected
  have : Nontrivial X := nontrivial_of_chartedSpace d.succ_pos
  have : Nontrivial Y := nontrivial_of_chartedSpace e.succ_pos
  obtain ⟨-, Ψ, -, -⟩ := h.exists_orderMap
  exact ⟨Ψ.ordersSubset, Ψ.symm.ordersSubset⟩

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Corollary 1.4. -/
theorem tfae (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (e + 1) Y) : List.TFAE [
    Similar X Y,
    ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r ↔ OccursOver Y r,
    ∃ Φ : ℝ × X ≃ ℝ × Y,
      IsConformalIsometry (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin (e + 1))) ∞ Φ,
    ∃ (m : Measure (ℝ × X)) (m' : Measure (ℝ × Y)), IsProbabilityMeasure m ∧ IsProbabilityMeasure m' ∧
      HasPositiveDensity (d + 1) m ∧ HasPositiveDensity (e + 1) m' ∧ ∀ (σ : Type) [Fintype σ] (r : σ → σ → Prop),
        Measure.pi (fun _ : σ => m) {z | ∃ s : σ ≃ σ, ∀ i j, r i j ↔ Before (z (s i)) (z (s j))} =
          Measure.pi (fun _ : σ => m') {z | ∃ s : σ ≃ σ, ∀ i j, r i j ↔ Before (z (s i)) (z (s j))}] := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  have := hX.compact
  have := hX.connected
  have := hY.manifold
  have := hY.smooth
  have := hY.distance
  have := hY.compact
  have := hY.connected
  have : Nontrivial X := nontrivial_of_chartedSpace d.succ_pos
  have : Nontrivial Y := nontrivial_of_chartedSpace e.succ_pos
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  have dX : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  have dY : finrank ℝ (EuclideanSpace ℝ (Fin (e + 1))) = e + 1 := by simp
  have lX := isLocallyFiniteMeasure_hausdorff (EuclideanSpace ℝ (Fin (d + 1))) X
  have lY := isLocallyFiniteMeasure_hausdorff (EuclideanSpace ℝ (Fin (e + 1))) Y
  have oX := isOpenPosMeasure_hausdorff (EuclideanSpace ℝ (Fin (d + 1))) X
  have oY := isOpenPosMeasure_hausdorff (EuclideanSpace ℝ (Fin (e + 1))) Y
  rw [dX] at lX oX
  rw [dY] at lY oY
  tfae_have 1 → 2 := fun h E _ r _ => ⟨h.ordersSubset E r, h.symm.ordersSubset E r⟩
  tfae_have 2 → 1 := fun h => hX.similar hY h
  tfae_have 1 → 3 := fun h => by
    obtain ⟨Φ, hΦ, -⟩ := h.exists_isConformalIsometry (E := EuclideanSpace ℝ (Fin (d + 1)))
      (E' := EuclideanSpace ℝ (Fin (e + 1)))
    exact ⟨Φ, hΦ⟩
  tfae_have 3 → 2 := fun ⟨Φ, hΦ⟩ E _ r _ => by
    obtain ⟨h1, h2⟩ := hX.ordersSubset_of_isConformalIsometry hY (hΦ.of_le (by simp))
    exact ⟨h1 E r, h2 E r⟩
  tfae_have 1 → 4 := fun h => by
    have hde : d = e := by
      have h1 := hX.dimension_le hY fun E _ r _ => h.ordersSubset E r
      have h2 := hY.dimension_le hX fun E _ r _ => h.symm.ordersSubset E r
      omega
    subst hde
    exact h.exists_measures (d + 1) (isOpen_univ.measure_ne_zero _ univ_nonempty)
  tfae_have 4 → 2 := fun ⟨m, m', hm, hm', p, p', h⟩ E _ r _ => by
    have := Fintype.ofFinite E
    have := p.isOpenPosMeasure
    have := p'.isOpenPosMeasure
    rw [occursOver_iff_measure_pos m, occursOver_iff_measure_pos m', h E r]
  tfae_finish

end IsClosedRiemannian

end

end PhysicalMemory
