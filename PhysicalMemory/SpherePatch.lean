module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import PhysicalMemory.SpherePatchScalar

/-!
# A flat realization of a spherical patch

Project the sphere onto the hyperplane perpendicular to the omitted
direction. Scale that projection and the sine of the time by the same
positive denominator. The difference of time squared and distance
squared then has the sign of the difference of two cosines.
-/

namespace PhysicalMemory.SpherePatch

open Real InnerProductGeometry
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem projection_inner {p : V} (hp : ‖p‖ = 1) (x y : V) :
    ⟪x - ⟪p,x⟫ • p, y - ⟪p,y⟫ • p⟫ = ⟪x,y⟫ - ⟪p,x⟫*⟪p,y⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, real_inner_comm x p]
  ring

private theorem interval {p x y : V} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {s t D E : ℝ} (hD : D = cos s - ⟪p,x⟫) (hE : E = cos t - ⟪p,y⟫)
    (hd : 0 < D) (he : 0 < E) :
    (sin t / E - sin s / D)^2 -
      dist (D⁻¹ • (x - ⟪p,x⟫ • p)) (E⁻¹ • (y - ⟪p,y⟫ • p)) ^ 2 =
      2 * (⟪x,y⟫ - cos (t-s)) / (D*E) := by
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right, projection_inner hp]
  simp only [real_inner_self_eq_norm_sq, hx, hy, one_pow, cos_sub]
  field_simp
  rw [hD, hE]
  linear_combination (cos s - ⟪p,x⟫)^2 * sin_sq_add_cos_sq t +
    (cos t - ⟪p,y⟫)^2 * sin_sq_add_cos_sq s

private theorem pair {p x y : V} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {s t : ℝ} (hs : |s| < angle p x) (ht : |t| < angle p y) :
    let D := cos s - cos (angle p x)
    let E := cos t - cos (angle p y)
    let z := D⁻¹ • (x - ⟪p,x⟫ • p)
    let w := E⁻¹ • (y - ⟪p,y⟫ • p)
    let Δ := sin t / E - sin s / D
    dist z w ≤ Δ ↔ angle x y ≤ t-s := by
  intro D E z w Δ
  have h₁ : |angle p x - angle p y| ≤ angle x y := by
    have h := angle_le_angle_add_angle p y x
    rw [angle_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [angle_le_angle_add_angle p x y], by linarith only [h]⟩
  have h₂ : angle p x + angle p y + angle x y ≤ 2*π := by
    have h := angle_le_angle_add_angle x (-p) y
    rw [angle_neg_right, angle_neg_left, angle_comm x p] at h
    linarith only [h]
  have hd : 0 < D := denom_pos (angle_le_pi _ _) hs
  have he : 0 < E := denom_pos (angle_le_pi _ _) ht
  have hid : Δ^2 - dist z w ^ 2 = 2 * (cos (angle x y) - cos (t-s)) / (D*E) := by
    rw [← inner_eq_cos_angle_of_norm_eq_one hx hy]
    exact interval hp hx hy (by rw [inner_eq_cos_angle_of_norm_eq_one hp hx])
      (by rw [inner_eq_cos_angle_of_norm_eq_one hp hy]) hd he
  have habs : dist z w ≤ |Δ| ↔ angle x y ≤ |t-s| := by
    rw [← sq_le_sq₀ dist_nonneg (abs_nonneg _), sq_abs, ← sub_nonneg, hid,
        le_div_iff₀ (mul_pos hd he), zero_mul, ← mul_zero (2 : ℝ), mul_le_mul_iff_right₀ zero_lt_two, sub_nonneg]
    exact cos_le_iff (angle_le_pi _ _) (angle_nonneg _ _) h₂ hs ht
  constructor
  · intro h
    have hc := habs.mp (h.trans (le_abs_self _))
    rcases le_or_gt s t with hst | hts
    · rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at hc
    rw [abs_of_neg (sub_neg.mpr hts), neg_sub] at hc
    rw [abs_sub_comm] at h₁
    have hneg : Δ < 0 := sub_neg.mpr
      (clock_lt (angle_le_pi _ _) (angle_le_pi _ _) ht hs (h₁.trans hc) hts)
    exact absurd (dist_nonneg.trans h) hneg.not_ge
  · intro h
    have hΔ : 0 ≤ Δ := by
      rcases (sub_nonneg.mp ((angle_nonneg _ _).trans h)).eq_or_lt with rfl | hst
      · have heq : angle p x = angle p y :=
          sub_eq_zero.mp (abs_nonpos_iff.mp ((h₁.trans h).trans (sub_self _).le))
        simp [Δ, D, E, heq]
      exact (sub_pos.mpr (clock_lt (angle_le_pi _ _) (angle_le_pi _ _) hs ht (h₁.trans h) hst)).le
    rwa [← abs_of_nonneg hΔ, habs, abs_of_nonneg ((angle_nonneg _ _).trans h)]

/-- A family of events spacelike to one event on the round sphere has
a realization in Euclidean space of the same spatial dimension with exactly
the same possible signals, including arrivals on the light cone. -/
public theorem flatten {d : ℕ} {I : Type} (R : Set.Ioi (0 : ℝ))
    (p : EuclideanSpace ℝ (Fin (d+1))) (hp : ‖p‖ = 1)
    (t : I → ℝ) (x : I → EuclideanSpace ℝ (Fin (d+1))) (hx : ∀ i, ‖x i‖ = 1)
    (h : ∀ i, |t i| < R.val * arccos ⟪p,x i⟫) :
    ∃ T : I → ℝ, ∃ X : I → EuclideanSpace ℝ (Fin d),
      ∀ i j, dist (X i) (X j) ≤ T j - T i ↔ R.val * arccos ⟪x i,x j⟫ ≤ t j - t i := by
  have hR : 0 < R.val := R.property
  let s (i : I) := t i / R.val
  have hs (i : I) : |s i| < angle p (x i) := by
    unfold s
    rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR, angle, hp, hx, one_mul, div_one, mul_comm]
    exact h i
  let D (i : I) := cos (s i) - cos (angle p (x i))
  let z : I → (ℝ ∙ p)ᗮ := fun i => ⟨(D i)⁻¹ • (x i - ⟪p,x i⟫ • p), by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp]
    ring⟩
  have hp' : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let F := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d hp').repr
  refine ⟨fun i => sin (s i) / D i, fun i => F (z i), ?_⟩
  intro i j
  rw [F.isometry.dist_eq]
  refine (pair hp (hx i) (hx j) (hs i) (hs j)).trans ?_
  unfold s
  rw [← sub_div, le_div_iff₀ hR, angle, hx, hx, one_mul, div_one, mul_comm]

end PhysicalMemory.SpherePatch
