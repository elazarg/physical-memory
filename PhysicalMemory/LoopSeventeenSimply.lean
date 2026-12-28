module

public import PhysicalMemory.SegmentContinuity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A point with unique shortest paths contracts the space

In a proper geodesic space, unique interpolation from one fixed point
is continuous in both the destination and the fraction of the way.
-/

@[expose] public section

namespace PhysicalMemory.LoopSeventeen

open Filter Topology

variable {X : Type} [MetricSpace X] [ProperSpace X]

theorem contractible_of_unique (hS : ShortestPaths X) (p : X)
    (h : ∀ q, ¬ TwoPaths p q) : ContractibleSpace X := by
  obtain ⟨f, hc, hf, _⟩ := hS.continuous_dividers p h
  refine (contractible_iff_id_nullhomotopic X).mpr ⟨p, ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  refine { toFun := f, continuous_toFun := hc, map_zero_left := ?_, map_one_left := ?_ }
  · intro x
    exact (dist_eq_zero.mp (by simpa using (hf (0,x)).1 : dist p (f (0,x)) = 0)).symm
  · intro x
    exact dist_eq_zero.mp (by simpa using (hf (1,x)).2 : dist (f (1,x)) x = 0)

/-- When a space admits a noncontractible loop, every base point has
more than one shortest path to some point. -/
theorem two_of_not_simplyConnected (hS : ShortestPaths X) (ht : ¬ SimplyConnectedSpace X)
    (p : X) : ∃ q, TwoPaths p q := by
  by_contra! h
  have := contractible_of_unique hS p h
  exact ht inferInstance

end PhysicalMemory.LoopSeventeen
