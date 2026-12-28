module

public import PhysicalMemory.LocalCAT
public import PhysicalMemory.Geometry.Trig

/-!
# Triangle comparisons at nonzero model curvature

The signed multiple −k of the model cosine has the same direction
of comparison for spherical and hyperbolic triangles.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {X : Type} [MetricSpace X]

def ModelMidOn (k : ℝ) (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ w ∈ U, ∀ m : X, Divides a b (1/2) m →
    (-k) * (2 * cs k (dist a b / 2) * cs k (dist m w)) ≤
      (-k) * (cs k (dist a w) + cs k (dist b w))

def ModelChordOn (k : ℝ) (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : X, Divides a b t m →
    (-k) * (sn k (dist a b) * cs k (dist m w)) ≤
      (-k) * (sn k ((1-t)*dist a b) * cs k (dist a w) + sn k (t*dist a b) * cs k (dist b w))

theorem ModelMidOn.mono {k : ℝ} {U V : Set X} (h : ModelMidOn k U) (hV : V ⊆ U) : ModelMidOn k V :=
  fun a ha b hb u hu => h a (hV ha) b (hV hb) u (hV hu)

end PhysicalMemory
