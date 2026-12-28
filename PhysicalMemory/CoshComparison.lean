module

public import PhysicalMemory.LocalCAT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Midpoint comparison for an upper curvature bound −1/R²

The function cosh of the distance divided by R obeys a weighted
midpoint inequality. For the local form only the three vertices
must lie in the indicated set.
-/

@[expose] public section

namespace PhysicalMemory

open Real Set Metric

variable {X : Type} [MetricSpace X]

def CoshOn (R : ℝ) (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ w ∈ U, ∀ m : X, Divides a b (1/2) m →
    2 * cosh (dist a b / (2*R)) * cosh (dist m w / R) ≤ cosh (dist a w / R) + cosh (dist b w / R)

def LocalCosh (R : ℝ) (X : Type) [MetricSpace X] : Prop :=
  ∀ p : X, ∃ r > 0, CoshOn R (ball p r)

theorem CoshOn.mono {R : ℝ} {U V : Set X} (h : CoshOn R U) (hV : V ⊆ U) : CoshOn R V :=
  fun a ha b hb u hu => h a (hV ha) b (hV hb) u (hV hu)

/-- The vectors at o have hyperbolic sine lengths. Opposite segments
of equal length at the same point give opposite vectors. -/
structure CoshModel (R : ℝ) (X : Type) [MetricSpace X] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  vec : X → X → V
  norm : ∀ o a, ‖vec o a‖ = sinh (dist o a / R)
  opposite : ∀ {a b m}, Divides a b (1/2) m → vec m a = -vec m b
  twice : ∀ {a b m}, Divides a b (1/2) m → vec a b = (2 * cosh (dist a b / (2*R))) • vec a m

/-- The comparison at the vertex o, in the form of the law of cosines. -/
def CoshModel.Hinge {R : ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : CoshModel R X V) (o a b : X) : Prop :=
  cosh (dist o a / R) * cosh (dist o b / R) ≤
    cosh (dist a b / R) + inner ℝ (F.vec o a) (F.vec o b)

end PhysicalMemory
