module

public import PhysicalMemory.CoshChord

/-!
# Hyperbolic comparison at the vertex of a triangle

Apply chord comparison on both radial sides at the same fraction `t`.
The squared distance between the shortened endpoints, divided by `t²`,
converges along a common ultrafilter to a squared tangent distance.
The law of cosines follows by giving each tangent vector the length
`sinh (dist o a / R)`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Real Set Filter Topology Metric Manifold Bundle

variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : ℝ}

namespace CoshModel

/-- The two chord inequalities imply a bound involving squared lengths.
The lower bound for cosh and the arithmetic mean bound for a product
of hyperbolic cosines both have the correct quadratic term at zero. -/
private theorem radial_bound {A B C D L t : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h₁ : sinh A * cosh L ≤ sinh ((1-t)*A) * cosh (t*B) + sinh (t*A) * D)
    (h₂ : sinh B * D ≤ sinh ((1-t)*B) * cosh A + sinh (t*B) * C) :
    2 * (sinh (t*A) / t) * (sinh (t*B) / t) * (cosh A * cosh B - C) ≤
      sinh A * sinh B * ((sinh (t*A) / t)^2 + (sinh (t*B) / t)^2 - L^2 / t^2) := by
  have h₃ : L^2 + 2 ≤ 2 * cosh L := by
    have h := self_le_sinh_iff.mpr (show 0 ≤ L/2 by positivity)
    have he := cosh_two_mul (L/2)
    rw [mul_div_cancel₀ _ two_ne_zero, cosh_sq] at he
    nlinarith only [he, pow_le_pow_left₀ (by positivity) h 2]
  have h₄ : 2 * cosh (t*A) * cosh (t*B) ≤ sinh (t*A)^2 + sinh (t*B)^2 + 2 := by
    linarith only [sq_nonneg (cosh (t*A) - cosh (t*B)), cosh_sq (t*A), cosh_sq (t*B)]
  rw [sub_mul, one_mul, sinh_sub] at h₁ h₂
  have h₅ := mul_le_mul_of_nonneg_left h₁ (sinh_nonneg_iff.mpr hB)
  have h₆ := mul_le_mul_of_nonneg_left h₂ (sinh_nonneg_iff.mpr (mul_nonneg ht.le hA))
  have hs := mul_nonneg (sinh_nonneg_iff.mpr hA) (sinh_nonneg_iff.mpr hB)
  field_simp
  linarith only [h₅, h₆, mul_le_mul_of_nonneg_left h₃ hs, mul_le_mul_of_nonneg_left h₄ hs]

private theorem sinh_slope (A : ℝ) :
    Tendsto (fun t => sinh (t*A) / t) (𝓝[>] (0:ℝ)) (𝓝 A) := by
  simpa [smul_eq_mul, inv_mul_eq_div] using
    (((hasDerivAt_id' (0:ℝ)).mul_const A).sinh).tendsto_slope_zero_right

private theorem inner_bound {u v : V} {A B C : ℝ} (hR : 0 < R)
    (hA : 0 < A) (hB : 0 < B) (hu : ‖u‖ = A) (hv : ‖v‖ = B)
    (h : 2 * (A/R) * (B/R) * (cosh (A/R) * cosh (B/R) - C) ≤
      sinh (A/R) * sinh (B/R) * ((A/R)^2 + (B/R)^2 - dist u v ^ 2 / R^2)) :
    cosh (A/R) * cosh (B/R) ≤ C +
      inner ℝ ((sinh (A/R) / A) • u) ((sinh (B/R) / B) • v) := by
  rw [dist_eq_norm, norm_sub_sq_real, hu, hv] at h
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp at h ⊢
  linarith only [h]

private theorem opposite_of_sq {u v : V} (h : 2 * (‖u‖^2 + ‖v‖^2) ≤ dist u v ^ 2) : u = -v := by
  rw [dist_eq_norm, norm_sub_sq_real] at h
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  nlinarith only [h, norm_add_sq_real u v]

private theorem twice_of_dist {u v : V} (h : ‖u‖ = 2 * ‖v‖) (hd : dist u v ≤ ‖v‖) :
    u = (2:ℝ) • v := by
  have he : u - v = - -v := by
    apply opposite_of_sq
    rw [norm_neg, ← dist_eq_norm, dist_eq_norm (u-v), sub_neg_eq_add, sub_add_cancel, h]
    linarith only [pow_le_pow_left₀ dist_nonneg hd 2]
  rw [neg_neg, sub_eq_iff_eq_add] at he
  rw [two_smul, he]

private theorem double_sinh (R A : ℝ) (v : V) :
    (sinh (2*A/R) / (2*A)) • ((2:ℝ) • v) =
      (2 * cosh (2*A / (2*R))) • ((sinh (A/R) / A) • v) := by
  rw [mul_div_mul_left _ _ two_ne_zero, mul_div_assoc, sinh_two_mul, smul_smul, smul_smul]
  congr 1
  ring

/-- Collinear triples have exact tangent distances. At a midpoint the
triangle inequality gives the required lower bound, and at an endpoint
CAT(0) comparison gives the required upper bound. -/
private theorem of_limits (hR : 0 < R) (hcat : CATZeroComparison X)
    (c : X → ℝ → X → X) (f : X → X → V)
    (hc : ∀ o t a, t ∈ Icc (0:ℝ) 1 → Divides o a t (c o t a))
    (hf : ∀ o a, ‖f o a‖ = dist o a)
    (hl : ∀ o a b, Tendsto (fun t => dist (c o t a) (c o t b)^2 / t^2)
      (Ultrafilter.of (𝓝[>] (0:ℝ))) (𝓝 (dist (f o a) (f o b)^2))) :
    ∃ F : CoshModel R X V, ∀ o a, F.vec o a = (sinh (dist o a / R) / dist o a) • f o a := by
  have hu : (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  refine ⟨⟨fun o a => (sinh (dist o a / R) / dist o a) • f o a, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro o a
    rw [norm_smul, hf, Real.norm_of_nonneg (div_nonneg
      (sinh_nonneg_iff.mpr (div_nonneg dist_nonneg hR.le)) dist_nonneg)]
    by_cases ha : dist o a = 0
    · simp [ha]
    exact div_mul_cancel₀ _ ha
  · intro a b m hm
    have he : f m a = -f m b := by
      apply opposite_of_sq
      rw [hf, hf, dist_comm m a, hm.1, hm.2]
      apply ge_of_tendsto (hl m a b)
      filter_upwards [hu (Ioc_mem_nhdsGT zero_lt_one)] with t ht
      have ht' := Ioc_subset_Icc_self ht
      have hd : t * dist a b ≤ dist (c m t a) (c m t b) := by
        have h₁ := (hc m t a ht').2
        have h₂ := (hc m t b ht').2
        rw [dist_comm m a, hm.1] at h₁
        rw [hm.2] at h₂
        linarith only [h₁, h₂, dist_triangle (c m t a) (c m t b) b, dist_triangle a (c m t a) b,
          dist_comm (c m t a) a]
      rw [le_div_iff₀ (sq_pos_of_pos ht.1)]
      linarith only [pow_le_pow_left₀ (mul_nonneg ht.1.le dist_nonneg) hd 2]
    have he' : dist m a = dist m b := by rw [dist_comm m a, hm.1, hm.2]; ring
    rw [he, he', smul_neg]
  · intro a b m hm
    have hdist : dist (f a b) (f a m) ≤ dist b m := by
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      apply le_of_tendsto (hl a b m)
      filter_upwards [hu (Ioc_mem_nhdsGT zero_lt_one)] with t ht
      have ht' := Ioc_subset_Icc_self ht
      rw [div_le_iff₀ (sq_pos_of_pos ht.1), mul_comm]
      exact hcat.radial ht' (hc a t b ht') (hc a t m ht')
    have hd : dist a b = 2 * dist a m := by rw [hm.1]; ring
    have he : f a b = (2:ℝ) • f a m := by
      apply twice_of_dist (by rw [hf, hf, hd])
      rw [hf, hm.1]
      rw [dist_comm b m, hm.2] at hdist
      linarith
    rw [he, hd, double_sinh]

end CoshModel

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- One choice of tangent vectors gives the hyperbolic hinge inequality
in every ball where hyperbolic midpoint comparison holds. -/
theorem IsCompleteRiemannian.cosh_model (hX : IsCompleteRiemannian d X) {R : ℝ} (hR : 0 < R)
    (hcat : CATZeroComparison X) :
    ∃ F : CoshModel R X (EuclideanSpace ℝ (Fin d)), ∀ p : X, ∀ r > 0, CoshOn R (ball p r) →
      ∀ o ∈ ball p r, ∀ a ∈ ball p r, ∀ b ∈ ball p r, F.Hinge o a b := by
  choose c f hc hf hl using hX.tangent_limits
  have hn (o a : X) : ‖f o a‖ = dist o a := (hf o a).trans (dist_comm _ _)
  obtain ⟨F, hF⟩ := CoshModel.of_limits hR hcat c f hc hn hl
  refine ⟨F, ?_⟩
  intro p r _ h o ho a ha b hb
  unfold CoshModel.Hinge
  rw [hF, hF]
  by_cases hoa : o = a
  · subst a
    simp
  by_cases hob : o = b
  · subst b
    simp [dist_comm a o]
  apply CoshModel.inner_bound hR (dist_pos.mpr hoa) (dist_pos.mpr hob) (hn o a) (hn o b)
  have hu : (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have hA := (CoshModel.sinh_slope (dist o a / R)).mono_left hu
  have hB := (CoshModel.sinh_slope (dist o b / R)).mono_left hu
  have h₁ := ((hA.const_mul 2).mul hB).mul_const
    (cosh (dist o a / R) * cosh (dist o b / R) - cosh (dist a b / R))
  have h₂ := (((hA.pow 2).add (hB.pow 2)).sub ((hl o a b).div_const (R^2))).const_mul
    (sinh (dist o a / R) * sinh (dist o b / R))
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [hu (Ioc_mem_nhdsGT zero_lt_one)] with t ht
  have ht' := Ioc_subset_Icc_self ht
  have hy := hc o t b ht'
  have hy' := hcat.ball_convex o ho b hb t ht' _ hy
  have h₃ := h.chord hR hX.shortestPaths hcat hcat.ball_convex ho ha hy' ht' (hc o t a ht')
  have h₄ := h.chord hR hX.shortestPaths hcat hcat.ball_convex ho hb ha ht' hy
  rw [hy.1, mul_div_assoc] at h₃
  rw [dist_comm (c o t b) a, dist_comm b a] at h₄
  have h₅ := CoshModel.radial_bound ht.1 (by positivity) (by positivity) (by positivity) h₃ h₄
  rw [div_pow (dist (c o t a) (c o t b)) R, div_right_comm] at h₅
  exact h₅

end PhysicalMemory
