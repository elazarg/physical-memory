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

private theorem cos_gap {E : Type} {t : E → ℝ} {p : E → UnitSphere V}
    (i j z : E) (h₁ : |t z - t i| < dist (p i) (p z))
    (h₂ : |t j - t z| < dist (p z) (p j)) (hd : dist (p i) (p j) < t j - t i) :
    cos (t j - t i) < cos (dist (p i) (p j)) := by
  rcases le_or_gt (t j - t i) π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi dist_nonneg h hd
  rw [← cos_two_pi_sub (t j - t i)]
  apply cos_lt_cos_of_nonneg_of_le_pi dist_nonneg (by linarith)
  linarith only [(abs_lt.mp h₁).2, (abs_lt.mp h₂).2, perimeter (p i) (p z) (p j)]

/-- The extra event bounds the time gap on the sphere, for any finite order
whose comparable pairs have such a witness. -/
theorem sphere_signs {E : Type} {r : E → E → Prop} (h : OccursOver (UnitSphere V) r)
    (miss : ∀ i j, r i j → ∃ z, i ≠ z ∧ ¬r i z ∧ ¬r z i ∧ z ≠ j ∧ ¬r z j ∧ ¬r j z) :
    ∃ (u : E → V × ℝ × ℝ) (v : E → Dual ℝ (V × ℝ × ℝ)),
      (∀ i, v i (u i) = 0) ∧ (∀ i j, r i j → 0 < v j (u i)) ∧
      (∀ i j, i ≠ j → ¬r i j → ¬r j i → v j (u i) < 0) := by
  obtain ⟨t, p, ht, hs⟩ := h
  refine ⟨fun i => ((p i).val, cos (t i), sin (t i)), fun j => spherical (p j) (t j), ?_, ?_, ?_⟩
  · intro i
    rw [spherical_apply, dist_self, sub_self, sub_self]
  · intro i j hij
    obtain ⟨z, a, b, c, d, e, f⟩ := miss i j hij
    rw [spherical_apply, sub_pos]
    exact cos_gap (t := t) (p := p) i j z (hs i z a b c) (hs z j d e f) (ht i j hij)
  · intro i j hn h₁ h₂
    rw [spherical_apply, sub_neg, ← cos_abs (t j - t i)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (UnitSphere.dist_le_pi _ _) (hs i j hn h₁ h₂)

theorem sphere_rank [FiniteDimensional ℝ V] (h : OccursOver (UnitSphere V) before) :
    5 ≤ finrank ℝ V := by
  have miss : ∀ i j, before i j → ∃ z, i ≠ z ∧ ¬before i z ∧ ¬before z i ∧
      z ≠ j ∧ ¬before z j ∧ ¬before j z := by
    rintro (x | x) (y | y) hij <;> try contradiction
    obtain ⟨z, hz⟩ := exists_miss y
    refine ⟨.inl z, ?_, id, id, by simp, by simp [before, hz], id⟩
    intro he
    exact Bool.false_ne_true (hz.symm.trans (Sum.inl.inj he ▸ (show hit x y = true from hij)))
  obtain ⟨u, v, hd, hp, hn⟩ := sphere_signs h miss
  have repr : Represents u v := ⟨hd, hp, hn⟩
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
