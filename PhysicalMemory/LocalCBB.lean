module

public import PhysicalMemory.LocalCAT

/-!
# Local triangle comparison from below

The three vertices belong to the indicated set. Dividing points are
taken along arbitrary shortest paths in the ambient metric.
-/

@[expose] public section

namespace PhysicalMemory

open Set Metric

variable {X : Type} [MetricSpace X]

/-- Alexandrov comparison from below with curvature zero. Every point m
dividing a shortest path from a to c is at least as far from u as the
corresponding point of the Euclidean comparison triangle. -/
def CBBZeroComparison (X : Type) [MetricSpace X] : Prop :=
  ∀ a c : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ m : X, Divides a c t m → ∀ u : X,
    (1-t) * dist a u ^ 2 + t * dist c u ^ 2 - t*(1-t) * dist a c ^ 2 ≤ dist m u ^ 2

def CBBOn (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : X, Divides a b t m →
    (1-t) * dist a u ^ 2 + t * dist b u ^ 2 - t * (1-t) * dist a b ^ 2 ≤ dist m u ^ 2

def LocalCBBZero (X : Type) [MetricSpace X] : Prop :=
  ∀ p : X, ∃ r > 0, CBBOn (ball p r)

theorem CBBOn.mono {U V : Set X} (h : CBBOn U) (hV : V ⊆ U) : CBBOn V :=
  fun a ha b hb u hu => h a (hV ha) b (hV hb) u (hV hu)

end PhysicalMemory
