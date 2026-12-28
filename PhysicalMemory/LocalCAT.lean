module

public import PhysicalMemory.Geometry.Cut
public import PhysicalMemory.Quadrilateral

/-!
# Local triangle comparison

All dividing points are allowed. The three vertices of the triangle
lie in the indicated set. The sides are shortest paths in the ambient
metric.
-/

@[expose] public section

namespace PhysicalMemory

open Set Metric

variable {X : Type} [MetricSpace X]

def CATOn (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : X, Divides a b t m →
    dist m u ^ 2 ≤ (1-t) * dist a u ^ 2 + t * dist b u ^ 2 - t * (1-t) * dist a b ^ 2

def LocalCATZero (X : Type) [MetricSpace X] : Prop :=
  ∀ p : X, ∃ r > 0, CATOn (ball p r)

theorem CATOn.mono {U V : Set X} (h : CATOn U) (hV : V ⊆ U) : CATOn V :=
  fun a ha b hb u hu => h a (hV ha) b (hV hb) u (hV hu)

theorem LocalCATZero.uniform [ProperSpace X] (h : LocalCATZero X) (p : X) (R : ℝ) :
    ∃ r > 0, ∀ x ∈ closedBall p R, CATOn (ball x r) := by
  choose r hr hcmp using h
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall p R)
    (fun q => isOpen_ball (x := q) (ε := r q))
    fun q _ => Set.mem_iUnion.2 ⟨q, mem_ball_self (hr q)⟩
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨q,hq⟩ := hcov x hx
  exact (hcmp q).mono hq

end PhysicalMemory
