module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# A common metric obstruction

The quadrilateral inequality used by the seventeen- and nineteen-operation
tests in `notes/MINIMAL.md`. In a real inner product space the excess of
the two squared distances on the left over the two on the right is twice
the inner product of the other two sides, oriented suitably.
-/

@[expose] public section

namespace PhysicalMemory

/-- The four-point inequality with bounding sides ab and ce. -/
def Quadrilateral (X : Type) [MetricSpace X] : Prop :=
  ∀ a b c e : X, dist a c ^ 2 + dist b e ^ 2 ≤
    dist a e ^ 2 + dist b c ^ 2 + 2 * dist a b * dist c e

/-- The squared-distance comparison used here from CAT(0) geometry. The same
point m, a fraction t along ac, must work for every third vertex u. -/
def CATZeroComparison (X : Type) [MetricSpace X] : Prop :=
  ∀ a c : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ m : X, ∀ u : X, dist m u ^ 2 ≤
    (1-t) * dist a u ^ 2 + t * dist c u ^ 2 - t*(1-t) * dist a c ^ 2

/-- Compare the points a fraction t along ac and be. Choosing t in
proportion to ab makes the two remaining square terms equal. -/
theorem CATZeroComparison.quadrilateral {X : Type} [MetricSpace X]
    (h : CATZeroComparison X) : Quadrilateral X := by
  intro a b c e
  by_cases hab : a = b
  · subst b; simp [add_comm]
  by_cases hce : c = e
  · subst e; simp
  let t := dist a b / (dist a b + dist c e)
  have ha := dist_pos.mpr hab
  have hc := dist_pos.mpr hce
  have hd := add_pos ha hc
  have h₀ : 0 < t := div_pos ha hd
  have h₁ : t < 1 := (div_lt_one hd).2 (by linarith)
  have heq : (1-t)*dist a b - t*dist c e = 0 := by
    have eq : t * (dist a b + dist c e) = dist a b := div_mul_cancel₀ _ hd.ne'
    linarith
  obtain ⟨m, hm⟩ := h a c t h₀.le h₁.le
  obtain ⟨n, hn⟩ := h b e t h₀.le h₁.le
  have hb := mul_le_mul_of_nonneg_left (hm b) (sub_nonneg.mpr h₁.le)
  have he := mul_le_mul_of_nonneg_left (hm e) h₀.le
  have hmn := (sq_nonneg _).trans (hn m)
  rw [dist_comm b m, dist_comm e m] at hmn
  rw [dist_comm c b] at hb
  apply (mul_le_mul_iff_right₀ (mul_pos h₀ (sub_pos.mpr h₁))).mp
  have hs : ((1-t)*dist a b - t*dist c e)^2 = 0 := by rw [heq]; norm_num
  linarith only [hb, he, hmn, hs]

theorem quadrilateral_inner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Quadrilateral V := by
  intro a b c e
  have h := real_inner_le_norm (a-b) (e-c)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, norm_sub_rev e c] at h
  simp only [dist_eq_norm, norm_sub_sq_real]
  linarith

end PhysicalMemory
