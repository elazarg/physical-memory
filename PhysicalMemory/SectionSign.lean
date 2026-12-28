module

public import PhysicalMemory.SectionTests

/-!
# The curvature sign for arbitrary tangent vectors

Orthonormalizing a pair preserves the sign of its curvature numerator.
A dependent pair gives zero. Swapping the last two entries reverses the
sign, which gives the form used in the variation of geodesics.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.SectionalCurvature

open Manifold Bundle Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem all_pairs {s : ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E}
    (hp : ∀ a, a ≠ 0 → 0 < B a a)
    (hz : ∀ a b, B (curv Γ x a b a) a = 0)
    (hk : ∀ a b, B a a = 1 → B b b = 1 → B a b = 0 → 0 ≤ s * B (curv Γ x a b a) b)
    (u v : E) : 0 ≤ s * B (curv Γ x u v u) v := by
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
  rw [← he]
  by_cases hzero : w = 0
  · simp [hzero]
  obtain ⟨a, ha, ha'⟩ := exists_unit hp hu
  obtain ⟨b, hb, hb'⟩ := exists_unit hp hzero
  have h := hk (a • u) (b • w) ha' hb' (by simp [hw])
  have hm : B (curv Γ x (a • u) (b • w) (a • u)) (b • w) =
      (a*b)^2 * B (curv Γ x u w u) w := by
    simp only [curv, map_smul, map_sub, map_add, smul_apply, sub_apply, add_apply, smul_eq_mul]
    ring
  rw [hm, mul_left_comm s] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (mul_ne_zero ha hb))

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- Swapping the last two entries reverses the curvature sign. The
factor `s` lets us use the same argument for both signs. -/
theorem sign_center_iff (s : ℝ) {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)
    (hg : IsForm q C.g) :
    (∀ K, SectionalCurvature d q K → s * K ≤ 0) ↔
      ∀ u v, 0 ≤ s * C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v u) v := by
  unfold RayChart.coord
  have h := C.leviCivita hg
  have skew := h.skew isOpen_ball C.center_mem_ball
    (((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (C.differentiableAt_christoffel hg C.center_mem_ball)
  have symm := h.symm _ C.center_mem_ball
  constructor
  · intro hk
    refine all_pairs (h.pos _ C.center_mem_ball) ?_ ?_
    · intro u v
      have hz := skew u v u u
      rw [symm u] at hz
      linarith
    · intro u v hu hv huv
      rw [skew u v u v, symm u, mul_neg, neg_nonneg]
      exact hk _ ⟨C.g, hg.eq_inner, u, v, hu, hv, huv, rfl⟩
  · rintro hn K ⟨g,hg',u,v,_,_,_,rfl⟩
    have he : g = C.g := by
      ext x a b
      rw [hg', hg.eq_inner]
    subst g
    have hneg := hn u v
    rw [skew u v u v, symm u, mul_neg, neg_nonneg] at hneg
    exact hneg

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
