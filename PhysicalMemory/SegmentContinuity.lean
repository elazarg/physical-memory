module

public import PhysicalMemory.Geometry.Cut

/-!
# Continuous interpolation from a point with unique shortest paths

The fraction and the other endpoint vary together. Properness keeps
the dividing points of convergent segments in a compact set.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology

variable {X : Type} [MetricSpace X] [ProperSpace X]

theorem ShortestPaths.continuous_dividers (hs : ShortestPaths X) (p : X)
    (hu : ∀ q, ¬ TwoPaths p q) :
    ∃ f : unitInterval × X → X, Continuous f ∧
      (∀ w, Divides p w.2 w.1.val (f w)) ∧
      ∀ w u, Divides p w.2 w.1.val u → u = f w := by
  choose f hf using fun w : unitInterval × X => hs.exists_divides p w.2 w.1.property
  have uniq (w : unitInterval × X) (u : X) (h : Divides p w.2 w.1.val u) : u = f w := by
    by_contra hne
    exact hu w.2 ⟨u, f w, hne, h.1.trans (hf w).1.symm, h.add_eq, (hf w).add_eq⟩
  refine ⟨f, continuous_iff_continuousAt.mpr (fun w => ?_), hf, uniq⟩
  exact tendsto_divides (x := p) (y := w.2) (s := w.1.val) tendsto_const_nhds
    continuous_snd.continuousAt (continuous_subtypeVal.comp continuous_fst).continuousAt hf (uniq w)

end PhysicalMemory
