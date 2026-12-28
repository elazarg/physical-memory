module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A two-plane in normal coordinates

Use ordinary Euclidean coordinates on a tangent two-plane and measure
ambient distance on its exponential image. Distances along a diameter
agree with their flat values. Near the centre the squared distance is smooth.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology

abbrev PlaneCoord := ℝ × ℝ

namespace PlaneCoord

noncomputable def sq (x : PlaneCoord) : ℝ := x.1^2 + x.2^2
noncomputable def det (x y : PlaneCoord) : ℝ := x.1*y.2 - x.2*y.1

end PlaneCoord

variable {X : Type} [MetricSpace X]

noncomputable def excess (F : PlaneCoord → X) (z : PlaneCoord × PlaneCoord) : ℝ :=
  dist (F z.1) (F z.2) ^ 2 - PlaneCoord.sq (z.1 - z.2)

/-- The local metric data on a two-plane of a normal chart. -/
structure NormalDisk (F : PlaneCoord → X) : Prop where
  smooth : ContDiffAt ℝ 4 (excess F) 0
  radial : ∀ᶠ z : PlaneCoord × PlaneCoord in 𝓝 0, PlaneCoord.det z.1 z.2 = 0 → excess F z = 0

/-- Sectional curvature measured by two equal perpendicular radial segments. -/
def Section (F : PlaneCoord → X) (K : ℝ) : Prop :=
  Tendsto (fun t : ℝ => excess F ((t,0),(0,t)) / t^4) (𝓝[>] 0) (𝓝 (-K/3))

end PhysicalMemory
