module

public import PhysicalMemory.SegmentContinuity
public import PhysicalMemory.LocalCAT
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform closeness of segments from a fixed point

In a proper geodesic space with unique segments the point dividing a
segment varies continuously with its endpoint and fraction. Restrict
the endpoint to a compact set to get a bound uniform in the fraction.
-/

namespace PhysicalMemory

open Set Filter Metric

variable {X : Type} [MetricSpace X] [ProperSpace X]

/-- On a compact set of endpoints one choice of δ works for every
pair of segments starting at z. -/
public theorem close_segments_on (hs : ShortestPaths X) (hu : ∀ p q : X, ¬ TwoPaths p q)
    (z : X) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist a b < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u v, Divides z a t u → Divides z b t v → dist u v < ε := by
  obtain ⟨f, hc, _, uniq⟩ := hs.continuous_dividers z (hu z)
  have hprod : IsCompact ((univ : Set unitInterval) ×ˢ K) := isCompact_univ.prod hK
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hprod.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hab t ht u v hu hv
  let s : unitInterval := ⟨t, ht⟩
  rw [uniq (s, a) u hu, uniq (s, b) v hv]
  apply h _ ⟨mem_univ _, ha⟩ _ ⟨mem_univ _, hb⟩
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hδ) hab

/-- All segments from z to nearby endpoints stay close at equal fractions. -/
public theorem close_segments (hs : ShortestPaths X) (hu : ∀ p q : X, ¬ TwoPaths p q)
    (z p : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ a ∈ ball p r, ∀ b ∈ ball p r, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u v, Divides z a t u → Divides z b t v → dist u v < ε := by
  obtain ⟨δ, hδ, h⟩ := close_segments_on hs hu z (isCompact_closedBall p 1) hε
  refine ⟨min 1 (δ/2), lt_min one_pos (half_pos hδ), ?_⟩
  intro a ha b hb
  obtain ⟨ha, ha'⟩ := lt_min_iff.mp (mem_ball.mp ha)
  obtain ⟨hb, hb'⟩ := lt_min_iff.mp (mem_ball.mp hb)
  exact h a (mem_closedBall.mpr ha.le) b (mem_closedBall.mpr hb.le)
    (by linarith [dist_triangle_right a b p])

end PhysicalMemory
