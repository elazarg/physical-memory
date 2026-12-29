module

public import PhysicalMemory.RoundTest.Rank
public import PhysicalMemory.Geometry.UnitSphere

/-!
# Excluding the 35 events on the round sphere and in flat space

Both placements would give a factorization in dimension six. On the
sphere a missed signal at each target bounds even the longest time gap.
-/

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Real Module InnerProductGeometry
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def spherical (p : UnitSphere V) (t : ℝ) : Dual ℝ (V × ℝ × ℝ) where
  toFun z := ⟪z.1, p.val⟫ - (cos t * z.2.1 + sin t * z.2.2)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
    ring

private theorem spherical_apply (p q : UnitSphere V) (s t : ℝ) :
    spherical q t (p.val, cos s, sin s) = cos (dist p q) - cos (t - s) := by
  rw [UnitSphere.cos_dist, cos_sub]
  rfl

private theorem perimeter (x z y : UnitSphere V) : dist x z + dist z y + dist x y ≤ 2 * π := by
  have h := angle_le_angle_add_angle x.val (-z.val) y.val
  rw [angle_neg_right, angle_neg_left] at h
  simp only [UnitSphere.dist_eq]
  linarith

private theorem cos_gap {t : Event → ℝ} {p : Event → UnitSphere V}
    (hs : ∀ i j, i ≠ j → ¬ before i j → ¬ before j i → |t j - t i| < dist (p i) (p j))
    (i j : Event) (hij : before i j) (hd : dist (p i) (p j) < t j - t i) :
    cos (t j - t i) < cos (dist (p i) (p j)) := by
  rcases le_or_gt (t j - t i) π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi dist_nonneg h hd
  rw [← cos_two_pi_sub (t j - t i)]
  apply cos_lt_cos_of_nonneg_of_le_pi dist_nonneg (by linarith)
  cases i with
  | inr => cases j <;> contradiction
  | inl x =>
    cases j with
    | inl => contradiction
    | inr y =>
      obtain ⟨z, hz⟩ := exists_miss y
      have hn : x ≠ z := by
        intro he
        subst x
        exact Bool.false_ne_true (hz.symm.trans hij)
      have h₁ := (abs_lt.mp (hs (.inl x) (.inl z) (by simpa) id id)).2
      have h₂ := (abs_lt.mp (hs (.inl z) (.inr y) (by simp) (by simp [before, hz]) id)).2
      linarith only [h₁, h₂, perimeter (p (.inl x)) (p (.inl z)) (p (.inr y))]

theorem sphere_rank [FiniteDimensional ℝ V] (h : OccursOver (UnitSphere V) before) :
    5 ≤ finrank ℝ V := by
  obtain ⟨t, p, ht, hs⟩ := h
  have repr : Represents (fun i => ((p i).val, cos (t i), sin (t i))) (fun j => spherical (p j) (t j)) := by
    constructor
    · intro i
      rw [spherical_apply, dist_self, sub_self, sub_self]
    · intro i j hij
      rw [spherical_apply, sub_pos]
      exact cos_gap hs i j hij (ht i j hij)
    · intro i j hn h₁ h₂
      rw [spherical_apply, sub_neg, ← cos_abs (t j - t i)]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (UnitSphere.dist_le_pi _ _) (hs i j hn h₁ h₂)
  have hr := repr.rank
  simp only [finrank_prod, Module.finrank_self] at hr
  omega

/-- Includes every radius, with angular distance scaled by that radius. -/
theorem round {X : Type} [MetricSpace X] (h : Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4)))) :
    ¬ OccursOver X before := by
  intro ho
  have hr := sphere_rank (h.ordersSubset Event before ho)
  simp at hr

private def interval (p : V) (t : ℝ) : Dual ℝ (V × ℝ × ℝ × ℝ) where
  toFun z := z.2.2.1 + (t^2 - ‖p‖^2) * z.2.2.2 + 2 * (⟪z.1, p⟫ - t * z.2.1)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
    ring

private theorem interval_apply (p q : V) (s t : ℝ) :
    interval q t (p, s, s^2 - ‖p‖^2, 1) = (t-s)^2 - dist p q ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real]
  change s^2 - ‖p‖^2 + (t^2 - ‖q‖^2) * 1 + 2 * (⟪p, q⟫ - t * s) = _
  ring

theorem flat_rank [FiniteDimensional ℝ V] (h : OccursOver V before) : 4 ≤ finrank ℝ V := by
  obtain ⟨t, p, ht, hs⟩ := h
  have repr : Represents (fun i => (p i, t i, t i ^ 2 - ‖p i‖ ^ 2, 1)) (fun j => interval (p j) (t j)) := by
    constructor
    · intro i
      simp [interval_apply]
    · intro i j hij
      rw [interval_apply, sub_pos]
      exact (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans (ht i j hij).le)).mpr (ht i j hij)
    · intro i j hn h₁ h₂
      rw [interval_apply, sub_neg, ← sq_abs (t j - t i)]
      exact (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mpr (hs i j hn h₁ h₂)
  have hr := repr.rank
  simp only [finrank_prod, Module.finrank_self] at hr
  omega

theorem flat : ¬ OccursOver (EuclideanSpace ℝ (Fin 3)) before := by
  intro h
  have hr := flat_rank h
  simp at hr

end PhysicalMemory.RoundTest
