module

public import PhysicalMemory.GeodesicSegment
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Distance along shortest paths

On a segment, distances from a fixed point are bounded below and above
by the triangle inequalities at the two ends. The two possible profiles
in `notes/RING.md` follow one bound for the whole segment.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {X : Type} [MetricSpace X]

def LowerProfile (γ : ℝ → X) (L : ℝ) (c : X) : Prop :=
  ∀ t ∈ Icc 0 L, dist c (γ t) = max (dist c (γ 0) - t) (dist c (γ L) - (L-t))

def UpperProfile (γ : ℝ → X) (L : ℝ) (c : X) : Prop :=
  ∀ t ∈ Icc 0 L, dist c (γ t) = min (dist c (γ 0) + t) (dist c (γ L) + (L-t))

def TwoProfiles (X : Type) [MetricSpace X] : Prop :=
  ∀ (γ : ℝ → X) (L : ℝ), 0 ≤ L → IsRay γ 0 L → ∀ c : X, LowerProfile γ L c ∨ UpperProfile γ L c

/-- A single point at which both endpoint bounds are strict. -/
def StrictProfile (X : Type) [MetricSpace X] : Prop :=
  ∃ (γ : ℝ → X) (L : ℝ) (c : X), IsRay γ 0 L ∧ ∃ t ∈ Icc 0 L,
    max (dist c (γ 0) - t) (dist c (γ L) - (L-t)) < dist c (γ t) ∧
    dist c (γ t) < min (dist c (γ 0) + t) (dist c (γ L) + (L-t))

def IsIntrinsicCircle (X : Type) [MetricSpace X] : Prop :=
  ∃ L : ℝ, 0 < L ∧ Nonempty (AddCircle L ≃ᵢ X)

/-- In a geodesic space any two points have a unique segment between
them and every triangle has a common meeting point on its three sides. -/
def IsRealTree (X : Type) [MetricSpace X] : Prop :=
  ShortestPaths X ∧ (∀ p q : X, ¬ TwoPaths p q) ∧
    ∀ p q c : X, ∃ m : X, dist p m + dist m q = dist p q ∧
      dist p m + dist m c = dist p c ∧ dist q m + dist m c = dist q c

end PhysicalMemory
