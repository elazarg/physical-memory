module

public import PhysicalMemory.Geometry.Cut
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
  choose f hf using fun z : unitInterval × X => hS.exists_divides p z.2 z.1.property
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    refine tendsto_divides (x := p) (y := z.2) (s := z.1.val) tendsto_const_nhds
      continuous_snd.continuousAt (continuous_subtypeVal.comp continuous_fst).continuousAt hf ?_
    intro w hw
    by_contra hne
    exact h z.2 ⟨w, f z, hne, hw.1.trans (hf z).1.symm, hw.add_eq, (hf z).add_eq⟩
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
