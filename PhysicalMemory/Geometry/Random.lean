module

public import PhysicalMemory.Geometry.Criterion
public import PhysicalMemory.Laws
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Random events

Proposition 3.2 of the geometry paper. A finite order occurs over `X` if and only if it is the order of independent
random events with positive probability. We only need that the law of an event charges every nonempty open set.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology MeasureTheory

variable {X : Type} [MetricSpace X] {σ : Type} {r : σ → σ → Prop}

/-- If `r` is the order of the events `z i`, which need not be distinct, then it occurs over `X`. -/
theorem occursOver_of_iff [ConnectedSpace X] [Nontrivial X] [Finite σ] (z : σ → ℝ × X)
    (h : ∀ i j, r i j ↔ Before (z i) (z j)) : OccursOver X r := by
  classical
  have := Fintype.ofFinite σ
  -- slow the time down a little
  obtain ⟨ε, h0, h1, h2⟩ : ∃ ε > 0, (∀ i j, r i j → dist (z i).2 (z j).2 < ε * (z j).1 - ε * (z i).1) ∧
      ∀ i j, z i ≠ z j → ¬ r i j → ¬ r j i → |ε * (z j).1 - ε * (z i).1| < dist (z i).2 (z j).2 := by
    obtain ⟨ε, h0, h1, h2⟩ := exists_slow z
    exact ⟨ε, h0, fun i j hr => h1 i j ((h i j).1 hr), fun i j hz hr hr' =>
      h2 i j hz ((h i j).not.1 hr) ((h j i).not.1 hr')⟩
  have hW : ∀ᶠ x : σ → X in 𝓝 fun i => (z i).2, ∀ i j,
      (r i j → dist (x i) (x j) < ε * (z j).1 - ε * (z i).1) ∧
      (z i ≠ z j → ¬ r i j → ¬ r j i → |ε * (z j).1 - ε * (z i).1| < dist (x i) (x j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => Eventually.and ?_ ?_
    · by_cases hr : r i j
      · exact ((by fun_prop : Continuous fun x : σ → X => dist (x i) (x j)).tendsto _ |>.eventually_lt_const
          (h1 i j hr)).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h hr
    · by_cases hr : z i ≠ z j ∧ ¬ r i j ∧ ¬ r j i
      · exact ((by fun_prop : Continuous fun x : σ → X => dist (x i) (x j)).tendsto _ |>.eventually_const_lt
          (h2 i j hr.1 hr.2.1 hr.2.2)).mono fun _ h _ _ _ => h
      · exact .of_forall fun _ h h' h'' => absurd ⟨h, h', h''⟩ hr
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hW
  -- distinct places close to the given ones
  obtain ⟨x, hx, hxδ⟩ := exists_injective_mem (A := fun i => Metric.ball (z i).2 δ) fun i =>
    haveI : (𝓝[≠] (z i).2).NeBot := inferInstanceAs (𝓝[{(z i).2}ᶜ] (z i).2).NeBot
    infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hδ)
  have h3 := hball x (by rw [Metric.mem_ball, dist_pi_lt_iff hδ]; exact hxδ)
  refine ⟨fun i => ε * (z i).1, x, fun i j => (h3 i j).1, fun i j hij hr hr' => ?_⟩
  by_cases hz : z i = z j
  · simp only [hz, sub_self, abs_zero]; exact dist_pos.2 fun h => hij (hx h)
  · exact (h3 i j).2 hz hr hr'

/-- Proposition 3.2. The second line says that the order of the events `z i` is isomorphic to `r`. -/
theorem occursOver_iff_measure_pos [ConnectedSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype σ] [IsStrictOrder σ r] (m : Measure (ℝ × X)) [IsProbabilityMeasure m]
    [m.IsOpenPosMeasure] : OccursOver X r ↔ 0 < Measure.pi (fun _ : σ => m)
      {z | ∃ e : σ ≃ σ, ∀ i j, r i j ↔ Before (z (e i)) (z (e j))} := by
  constructor
  · rintro ⟨t, x, h1, h2⟩
    let U : Set (σ → ℝ × X) := {z | ∀ i j, (r i j → Before (z i) (z j)) ∧
      (i ≠ j → ¬ r i j → ¬ r j i → Spacelike (z i) (z j))}
    have hU : IsOpen U := by
      refine isOpen_iff_eventually.2 fun z hz => eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have hc : Tendsto (fun z : σ → ℝ × X => (z i, z j)) (𝓝 z) (𝓝 (z i, z j)) :=
        (by fun_prop : Continuous fun z : σ → ℝ × X => (z i, z j)).tendsto z
      refine Eventually.and ?_ ?_
      · by_cases hr : r i j
        · exact (hc.eventually (isOpen_before.mem_nhds ((hz i j).1 hr))).mono fun _ h _ => h
        · exact .of_forall fun _ h => absurd h hr
      · by_cases hr : i ≠ j ∧ ¬ r i j ∧ ¬ r j i
        · exact (hc.eventually (isOpen_spacelike.mem_nhds ((hz i j).2 hr.1 hr.2.1 hr.2.2))).mono fun _ h _ _ _ => h
        · exact .of_forall fun _ h h' h'' => absurd ⟨h, h', h''⟩ hr
    refine (hU.measure_pos _ ⟨fun i => (t i, x i), fun i j => ⟨h1 i j, h2 i j⟩⟩).trans_le (measure_mono ?_)
    refine fun z hz => ⟨.refl σ, fun i j => ⟨(hz i j).1, fun hb => by_contra fun hr => ?_⟩⟩
    have hij : i ≠ j := by rintro rfl; exact Before.irrefl _ hb
    by_cases hr' : r j i
    · exact Before.irrefl _ (hb.trans ((hz j i).1 hr'))
    · exact ((hz i j).2 hij hr hr').not_causal hb.causal
  · intro h
    obtain ⟨z, e, hz⟩ := nonempty_of_measure_ne_zero h.ne'
    exact occursOver_of_iff (z ∘ e) hz

end PhysicalMemory
