module

public import PhysicalMemory.SectionTests

/-!
# Sectional curvature bounds for arbitrary tangent vectors

Orthonormalizing a pair scales its curvature numerator and Gram
determinant by the same positive factor. A dependent pair gives zero
for both. Swapping the last two entries reverses the curvature sign,
which gives the form used in the variation of geodesics.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.SectionalCurvature

open Manifold Bundle Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem all_pairs {s k : ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E}
    (hp : ∀ a, a ≠ 0 → 0 < B a a)
    (hs : ∀ a b, B a b = B b a)
    (hz : ∀ a b, B (curv Γ x a b a) a = 0)
    (hk : ∀ a b, B a a = 1 → B b b = 1 → B a b = 0 →
      0 ≤ s * B (curv Γ x a b a) b + k * (B a a * B b b - B a b ^ 2))
    (u v : E) : 0 ≤ s * B (curv Γ x u v u) v + k * (B u u * B v v - B u v ^ 2) := by
  by_cases hu : u = 0
  · simp [hu, curv]
  let w := v - (B u v / B u u) • u
  have hw : B u w = 0 := by
    unfold w
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hp _ hu).ne', sub_self]
  have hcurv : curv Γ x u w u = curv Γ x u v u := by
    simp only [w, curv, map_smul, map_sub, smul_apply, sub_apply]
    abel
  have he : B (curv Γ x u w u) w = B (curv Γ x u v u) v := by
    rw [hcurv]
    simp [w, hz]
  have gram : B u u * B v v - B u v ^ 2 = B u u * B w w - B u w ^ 2 := by
    simp only [hw, zero_pow (by decide : 2 ≠ 0), sub_zero]
    simp only [w, map_sub, map_smul, smul_apply, sub_apply, smul_eq_mul, hs v u]
    field_simp [(hp _ hu).ne']
    ring
  rw [← he, gram]
  by_cases hzero : w = 0
  · simp [hzero]
  obtain ⟨a, ha, ha'⟩ := exists_unit hp hu
  obtain ⟨b, hb, hb'⟩ := exists_unit hp hzero
  have h := hk (a • u) (b • w) ha' hb' (by simp [hw])
  have hm : B (curv Γ x (a • u) (b • w) (a • u)) (b • w) =
      (a*b)^2 * B (curv Γ x u w u) w := by
    simp only [curv, map_smul, map_sub, map_add, smul_apply, sub_apply, add_apply, smul_eq_mul]
    ring
  have hg : B (a • u) (a • u) * B (b • w) (b • w) - B (a • u) (b • w) ^ 2 =
      (a*b)^2 * (B u u * B w w - B u w ^ 2) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hm, hg, mul_left_comm s, mul_left_comm k, ← mul_add] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (mul_ne_zero ha hb))

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- The bound on orthonormal pairs extends to arbitrary vectors with
the Gram determinant as weight. The factor `s` allows either sign. -/
theorem bound_center_iff (s k : ℝ) {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)
    (hg : IsForm q C.g) :
    (∀ K, SectionalCurvature d q K → s * K ≤ k) ↔
      ∀ u v, 0 ≤ s * C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v +
        k * (C.g (C.coord q) u u * C.g (C.coord q) v v - C.g (C.coord q) u v ^ 2) := by
  unfold RayChart.coord
  have h := C.leviCivita hg
  have skew := h.skew isOpen_ball C.center_mem_ball
    (((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (C.differentiableAt_christoffel hg C.center_mem_ball)
  have symm := h.symm _ C.center_mem_ball
  constructor
  · intro hk
    refine all_pairs (h.pos _ C.center_mem_ball) symm ?_ ?_
    · intro u v
      have hz := skew u v u u
      rw [symm u] at hz
      linarith
    · intro u v hu hv huv
      rw [skew u v u v, symm u, mul_neg, hu, hv, huv]
      have hK := hk _ ⟨C.g, hg.eq_inner, u, v, hu, hv, huv, rfl⟩
      linarith only [hK]
  · rintro hn K ⟨g, hg', u, v, hu, hv, huv, rfl⟩
    have he : g = C.g := by
      ext x a b
      rw [hg', hg.eq_inner]
    subst g
    have hneg := hn u v
    rw [skew u v u v, symm u, mul_neg, hu, hv, huv] at hneg
    linarith only [hneg]

theorem le_center_iff {k : ℝ} {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)
    (hg : IsForm q C.g) :
    (∀ K, SectionalCurvature d q K → K ≤ k) ↔
      ∀ u v, 0 ≤ C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v +
        k * (C.g (C.coord q) u u * C.g (C.coord q) v v - C.g (C.coord q) u v ^ 2) := by
  simpa using bound_center_iff 1 k C hg

/-- Swapping the last two entries reverses the curvature sign. -/
theorem sign_center_iff (s : ℝ) {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)
    (hg : IsForm q C.g) :
    (∀ K, SectionalCurvature d q K → s * K ≤ 0) ↔
      ∀ u v, 0 ≤ s * C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v := by
  simpa using bound_center_iff s 0 C hg

/-- Nonpositivity on orthonormal pairs at a point is equivalent to the
opposite sign on arbitrary pairs with the last two entries reversed. -/
theorem nonpositive_center_iff {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)
    (hg : IsForm q C.g) :
    (∀ K, SectionalCurvature d q K → K ≤ 0) ↔
      ∀ u v, 0 ≤ C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v := by
  simpa using sign_center_iff 1 C hg

theorem nonnegative_center_iff {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)
    (hg : IsForm q C.g) :
    (∀ K, SectionalCurvature d q K → 0 ≤ K) ↔
      ∀ u v, C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v ≤ 0 := by
  simpa using sign_center_iff (-1) C hg

/-- The curvature term at the centre of any geodesic chart has the
required sign for arbitrary tangent vectors. -/
theorem nonpositive_center (_hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0) {q : X}
    (C : RayChart (EuclideanSpace ℝ (Fin d)) q) (hg : IsForm q C.g)
    (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v :=
  (nonpositive_center_iff C hg).mp (hk q) u v

theorem nonnegative_center (_hX : IsCompleteRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → 0 ≤ K) {q : X}
    (C : RayChart (EuclideanSpace ℝ (Fin d)) q) (hg : IsForm q C.g)
    (u v : EuclideanSpace ℝ (Fin d)) :
    C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v ≤ 0 :=
  (nonnegative_center_iff C hg).mp (hk q) u v

end PhysicalMemory.SectionalCurvature
