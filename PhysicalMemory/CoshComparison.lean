module

public import PhysicalMemory.ModelChord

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

theorem sn_hyperbolic {R : ℝ} (hR : 0 < R) (s : ℝ) :
    sn (-(1/R^2)) s = R * sinh (s/R) := by
  rw [show 1/R^2 = (R⁻¹)^2 by ring, sn_neg_sq (inv_pos.mpr hR), div_inv_eq_mul,
    inv_mul_eq_div, mul_comm]

theorem cs_hyperbolic {R : ℝ} (hR : 0 < R) (s : ℝ) :
    cs (-(1/R^2)) s = cosh (s/R) := by
  rw [show 1/R^2 = (R⁻¹)^2 by ring, cs_neg_sq (inv_pos.mpr hR), inv_mul_eq_div]

theorem coshOn_iff {R : ℝ} (hR : 0 < R) {U : Set X} :
    CoshOn R U ↔ ModelMidOn (-(1/R^2)) U := by
  have hp : 0 < 1/R^2 := by positivity
  simp only [CoshOn, ModelMidOn, neg_neg, mul_le_mul_iff_right₀ hp, cs_hyperbolic hR, div_div]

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
