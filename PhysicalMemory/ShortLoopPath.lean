module

public import PhysicalMemory.Geometry.Paths
public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Path classes with a length budget

A budget records a finite concatenation of Lipschitz paths. It suffices for
cuts and shortcuts without assuming that any shortest essential loop exists.
-/

@[expose] public section

namespace PhysicalMemory.ShortLoop

open scoped unitInterval

variable {X : Type} [MetricSpace X]

inductive Cost : {x y : X} → Path.Homotopic.Quotient x y → ℝ → Prop
  | arc {x y : X} (p : Path x y) (L : ℝ) (hn : 0 ≤ L)
      (hl : ∀ s t : I, dist (p s) (p t) ≤ L * |(t : ℝ) - s|) :
      Cost (.mk p) L
  | join {x y z : X} {p : Path.Homotopic.Quotient x y} {q : Path.Homotopic.Quotient y z}
      {L M : ℝ} : Cost p L → Cost q M → Cost (p.trans q) (L + M)

/-- Each point has a ball in which paths with shared endpoints
are homotopic in the ambient space. -/
def Local (X : Type) [MetricSpace X] : Prop :=
  ∀ a : X, ∃ r > 0, ∀ {x y : X} (p q : Path x y),
    (∀ t, dist a (p t) < r) → (∀ t, dist a (q t) < r) → Path.Homotopic p q

end PhysicalMemory.ShortLoop
