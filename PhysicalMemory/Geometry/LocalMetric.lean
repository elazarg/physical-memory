module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import PhysicalMemory.Geometry.Calculus

/-!
# Shortest paths in a chart

A distance on a ball of a normed space `E` comes from a family of bilinear forms `g x` with a Lipschitz derivative. Two
short shortest paths with a common beginning, or with the same ends, are equal.

The proof uses no geodesic equation of second order and no exponential map. Consecutive pieces of a shortest path have
almost the same direction by the parallelogram law, so the path has a continuous derivative. It minimizes the energy,
and the first variation gives an equation for the derivative. The equation bounds the change of the difference of two
derivatives along the path by a small multiple of the largest difference.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology MeasureTheory intervalIntegral Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance `D` on the ball of radius `R` around `x₀` comes from the forms `g x`, with derivative `g' x`. -/
structure LocalMetric (D : E → E → ℝ) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (x₀ : E)
    (R K : ℝ) : Prop where
  one_le : 1 ≤ K
  radius : 8 * K ^ 2 * R ≤ 1
  symm : ∀ x ∈ ball x₀ R, ∀ v w, g x v w = g x w v
  lower : ∀ x ∈ ball x₀ R, ∀ v, ‖v‖ ^ 2 ≤ K * g x v v
  bound : ∀ x ∈ ball x₀ R, ‖g x‖ ≤ K
  hasFDerivAt : ∀ x ∈ ball x₀ R, HasFDerivAt g (g' x) x
  bound' : ∀ x ∈ ball x₀ R, ‖g' x‖ ≤ K
  lipschitz : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖g' x - g' y‖ ≤ K * ‖x - y‖
  near : ∀ a ∈ ball x₀ R, ∀ b ∈ ball x₀ R, |D a b ^ 2 - g a (b - a) (b - a)| ≤ K * ‖b - a‖ ^ 3
  /-- The distance is at most the length of a curve, and so the square is at most the energy. -/
  energy : ∀ (c c' : ℝ → E) (ℓ : ℝ), 0 < ℓ → Continuous c' → (∀ t, HasDerivAt c (c' t) t) →
    (∀ t ∈ Icc 0 ℓ, c t ∈ ball x₀ R) → D (c 0) (c ℓ) ^ 2 ≤ ℓ * ∫ t in (0)..ℓ, g (c t) (c' t) (c' t)

/-- `c` is a shortest path of length `ℓ` in the ball. -/
structure IsShortest (D : E → E → ℝ) (x₀ : E) (R : ℝ) (c : ℝ → E) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  mem : ∀ t ∈ Icc 0 ℓ, c t ∈ ball x₀ R
  dist : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, s ≤ t → D (c s) (c t) = t - s

theorem abs_apply_le (T : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : |T v w| ≤ ‖T‖ * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]; exact T.le_opNorm₂ v w

/-- Bounds for the values of a form, in a shape that is easy to combine. -/
theorem abs_apply_le_of_le {T : E →L[ℝ] E →L[ℝ] ℝ} {v w : E} {a b c : ℝ} (ha : ‖T‖ ≤ a) (hb : ‖v‖ ≤ b) (hc : ‖w‖ ≤ c) :
    |T v w| ≤ a * b * c := by
  have h1 : 0 ≤ a := (norm_nonneg _).trans ha
  have h2 : 0 ≤ b := (norm_nonneg _).trans hb
  exact (abs_apply_le T v w).trans (by gcongr)

namespace LocalMetric

variable {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {x₀ : E} {R K ℓ : ℝ}
  {c : ℝ → E} (H : LocalMetric D g g' x₀ R K)

include H

theorem norm_sub_le {x y : E} (hx : x ∈ ball x₀ R) (hy : y ∈ ball x₀ R) : ‖g x - g y‖ ≤ K * ‖x - y‖ :=
  (convex_ball x₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (H.hasFDerivAt z hz).hasFDerivWithinAt) H.bound' hy hx

theorem norm_taylor_le {x z : E} (hx : x ∈ ball x₀ R) (hz : x + z ∈ ball x₀ R) :
    ‖g (x + z) - g x - g' x z‖ ≤ K * ‖z‖ ^ 2 := by
  have hK : 0 ≤ K := zero_le_one.trans H.one_le
  have h := ((convex_ball x₀ R).inter (convex_closedBall x ‖z‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := g) (f' := g') (φ := g' x) (C := K * ‖z‖)
    (s := ball x₀ R ∩ closedBall x ‖z‖) (x := x) (y := x + z) (fun y hy => (H.hasFDerivAt y hy.1).hasFDerivWithinAt)
    (fun y hy => (H.lipschitz y hy.1 x hx).trans (by
      have : ‖y - x‖ ≤ ‖z‖ := by rw [← dist_eq_norm]; exact hy.2
      gcongr))
    ⟨hx, mem_closedBall_self (norm_nonneg _)⟩ ⟨hz, by simp⟩
  rw [add_sub_cancel_left] at h
  exact h.trans_eq (by ring)

theorem norm_le {a b : E} (ha : a ∈ ball x₀ R) (hb : b ∈ ball x₀ R) (hD : 0 ≤ D a b) : ‖b - a‖ ≤ 2 * K * D a b := by
  have hK := H.one_le
  have h1 := H.lower a ha (b - a)
  have h2 := (abs_le.1 (H.near a ha b hb)).1
  have h3 : ‖b - a‖ ≤ 2 * R := by
    have h4 := dist_triangle_right b a x₀
    rw [dist_eq_norm] at h4
    linarith [mem_ball.1 ha, mem_ball.1 hb]
  set n := ‖b - a‖
  have hn : 0 ≤ n := norm_nonneg _
  have h5 : K ^ 2 * n ≤ 1 / 4 := by nlinarith [H.radius, sq_nonneg K]
  have h6 : n ^ 2 ≤ K * D a b ^ 2 + K ^ 2 * n * n ^ 2 := by nlinarith
  have h7 : K ^ 2 * n * n ^ 2 ≤ 1 / 4 * n ^ 2 := by gcongr
  have h8 : K * D a b ^ 2 ≤ K ^ 2 * D a b ^ 2 := by
    have : K ≤ K ^ 2 := by nlinarith
    gcongr
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (K * D a b)]

theorem norm_sub_le_of_isShortest (hc : IsShortest D x₀ R c ℓ) {s t : ℝ} (hs : s ∈ Icc 0 ℓ) (ht : t ∈ Icc 0 ℓ)
    (h : s ≤ t) : ‖c t - c s‖ ≤ 2 * K * (t - s) := by
  have h1 := hc.dist s hs t ht h
  have := H.norm_le (hc.mem s hs) (hc.mem t ht) (by rw [h1]; linarith)
  rwa [h1] at this

theorem continuousOn_of_isShortest (hc : IsShortest D x₀ R c ℓ) : ContinuousOn c (Icc 0 ℓ) := by
  have hK : 0 ≤ 2 * K := by linarith [H.one_le]
  refine LipschitzOnWith.continuousOn (K := ⟨2 * K, hK⟩) (.of_dist_le_mul fun s hs t ht => ?_)
  rcases le_total s t with h | h
  · rw [dist_comm, dist_eq_norm, dist_comm s t, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    exact H.norm_sub_le_of_isShortest hc hs ht h
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    exact H.norm_sub_le_of_isShortest hc ht hs h

/-- By the parallelogram law, consecutive pieces of a shortest path have almost the same direction. -/
theorem second_difference (hc : IsShortest D x₀ R c ℓ) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hsh : s + 2 * h ≤ ℓ) :
    ‖c (s + 2 * h) - (2 : ℝ) • c (s + h) + c s‖ ≤ 11 * K ^ 3 * (h * √h) := by
  have hK := H.one_le
  have hK0 : 0 ≤ K := by linarith
  have m0 : s ∈ Icc 0 ℓ := ⟨hs, by linarith⟩
  have m1 : s + h ∈ Icc 0 ℓ := ⟨by linarith, by linarith⟩
  have m2 : s + 2 * h ∈ Icc 0 ℓ := ⟨by linarith, hsh⟩
  have ha := hc.mem _ m0
  have hb := hc.mem _ m1
  have he := hc.mem _ m2
  have n1 := H.norm_sub_le_of_isShortest hc m0 m1 (by linarith)
  have n2 := H.norm_sub_le_of_isShortest hc m1 m2 (by linarith)
  have n3 := H.norm_sub_le_of_isShortest hc m0 m2 (by linarith)
  have d1 := (abs_le.1 (H.near _ ha _ hb)).1
  have d2 := (abs_le.1 (H.near _ hb _ he)).1
  have d3 := (abs_le.1 (H.near _ ha _ he)).2
  rw [hc.dist _ m0 _ m1 (by linarith)] at d1
  rw [hc.dist _ m1 _ m2 (by linarith)] at d2
  rw [hc.dist _ m0 _ m2 (by linarith)] at d3
  have eac : c (s + 2 * h) - c s = (c (s + h) - c s) + (c (s + 2 * h) - c (s + h)) := by abel
  have hgg := H.norm_sub_le ha hb
  rw [norm_sub_rev (c s)] at hgg
  rw [eac] at d3 n3
  rw [show c (s + 2 * h) - (2 : ℝ) • c (s + h) + c s = (c (s + 2 * h) - c (s + h)) - (c (s + h) - c s) by module]
  generalize c (s + h) - c s = u at *
  generalize c (s + 2 * h) - c (s + h) = v at *
  ring_nf at n1 n2 n3 d1 d2 d3
  have n1 : ‖u‖ ≤ 2 * K * h := by linarith
  have n2 : ‖v‖ ≤ 2 * K * h := by linarith
  have n3 : ‖u + v‖ ≤ 4 * K * h := by linarith
  have c1 : ‖u‖ ^ 3 ≤ (2 * K * h) ^ 3 := by gcongr
  have c2 : ‖v‖ ^ 3 ≤ (2 * K * h) ^ 3 := by gcongr
  have c3 : ‖u + v‖ ^ 3 ≤ (4 * K * h) ^ 3 := by gcongr
  have c1 := mul_le_mul_of_nonneg_left c1 hK0
  have c2 := mul_le_mul_of_nonneg_left c2 hK0
  have c3 := mul_le_mul_of_nonneg_left c3 hK0
  have c4 : |(g (c s) - g (c (s + h))) v v| ≤ K * (2 * K * h) * (2 * K * h) * (2 * K * h) :=
    abs_apply_le_of_le (hgg.trans (by gcongr)) n2 n2
  have c4 := (abs_le.1 c4).2
  have c5 := H.lower _ ha (v - u)
  simp only [sub_apply, map_add, map_sub, add_apply] at c4 c5 d3
  have c6 : ‖v - u‖ ^ 2 ≤ K * (112 * K ^ 4 * h ^ 3) := c5.trans (by gcongr; linarith)
  have c7 : K ^ 5 * h ^ 3 ≤ K ^ 6 * h ^ 3 := by gcongr; norm_num
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have c8 : (11 * K ^ 3 * (h * √h)) ^ 2 = 121 * (K ^ 6 * h ^ 3) := by
    rw [mul_pow, mul_pow h, Real.sq_sqrt hh]; ring
  have : 0 ≤ K ^ 5 * h ^ 3 := by positivity
  rw [c8]; linarith

/-- A shortest path has a continuous derivative `p`, here extended to all times. -/
theorem exists_deriv [CompleteSpace E] (hc : IsShortest D x₀ R c ℓ) :
    ∃ γ p : ℝ → E, Continuous p ∧ (∀ t, HasDerivAt γ (p t) t) ∧ EqOn γ c (Icc 0 ℓ) :=
  exists_extension_of_second_difference hc.pos (by have := H.one_le; positivity) (H.continuousOn_of_isShortest hc)
    fun _ _ hs hh hsh => H.second_difference hc hs hh hsh

end LocalMetric

omit [NormedSpace ℝ E] in
theorem IsShortest.congr {D : E → E → ℝ} {x₀ : E} {R ℓ : ℝ} {c γ : ℝ → E} (hc : IsShortest D x₀ R c ℓ)
    (h : EqOn γ c (Icc 0 ℓ)) : IsShortest D x₀ R γ ℓ :=
  ⟨hc.pos, fun t ht => by rw [h ht]; exact hc.mem t ht, fun s hs t ht hst => by
    rw [h hs, h ht]; exact hc.dist s hs t ht hst⟩

namespace LocalMetric

variable {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {x₀ : E} {R K ℓ : ℝ}
  {γ p : ℝ → E} (H : LocalMetric D g g' x₀ R K)

include H

theorem continuousOn : ContinuousOn g (ball x₀ R) := fun x hx => (H.hasFDerivAt x hx).continuousAt.continuousWithinAt

theorem continuousOn' : ContinuousOn g' (ball x₀ R) :=
  LipschitzOnWith.continuousOn (K := ⟨K, zero_le_one.trans H.one_le⟩) (.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]; exact H.lipschitz x hx y hy)

/-- A shortest path has unit speed. -/
theorem speed (hγ : IsShortest D x₀ R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) {t : ℝ}
    (ht : t ∈ Icc 0 ℓ) : g (γ t) (p t) (p t) = 1 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hK0 : 0 ≤ K := zero_le_one.trans H.one_le
  -- it is enough to consider the times before `ℓ`
  have hcont : ContinuousOn (fun t => g (γ t) (p t) (p t)) (Icc 0 ℓ) :=
    ((H.continuousOn.comp hγc.continuousOn hγ.mem).clm_apply hp.continuousOn).clm_apply hp.continuousOn
  suffices h : ∀ t ∈ Ico 0 ℓ, g (γ t) (p t) (p t) = 1 by
    have h1 : closure (Ico 0 ℓ) = Icc 0 ℓ := closure_Ico hγ.pos.ne
    exact (EqOn.of_subset_closure (f := fun t => g (γ t) (p t) (p t)) (g := fun _ => (1 : ℝ)) h hcont
      continuousOn_const Ico_subset_Icc_self h1.ge) ht
  intro t ht
  have ht' : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.le⟩
  have h1 : Tendsto (fun h : ℝ => h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 (p t)) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 (hd t)).mono_left (nhdsWithin_mono _ fun h hh => (ne_of_gt hh))
  have h2 : Tendsto (fun h : ℝ => g (γ t) (h⁻¹ • (γ (t + h) - γ t)) (h⁻¹ • (γ (t + h) - γ t))) (𝓝[>] 0)
      (𝓝 (g (γ t) (p t) (p t))) :=
    ((by fun_prop : Continuous fun v => g (γ t) v v).tendsto (p t)).comp h1
  refine tendsto_nhds_unique h2 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun h : ℝ => 8 * K ^ 4 * h) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => 8 * K ^ 4 * h) (𝓝 0) (𝓝 (8 * K ^ 4 * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 ht.2))] with h hh hh'
  have hh : 0 < h := hh
  have hh' : h < ℓ - t := hh'
  have mt : t + h ∈ Icc 0 ℓ := ⟨by linarith [ht.1], by linarith⟩
  have h4 := H.near _ (hγ.mem t ht') _ (hγ.mem _ mt)
  have h5 := H.norm_sub_le_of_isShortest hγ ht' mt (by linarith)
  rw [hγ.dist t ht' _ mt (by linarith), add_sub_cancel_left] at h4
  rw [add_sub_cancel_left] at h5
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [Real.norm_eq_abs, abs_sub_comm, show 1 - h⁻¹ * (h⁻¹ * g (γ t) (γ (t + h) - γ t) (γ (t + h) - γ t)) =
    (h ^ 2)⁻¹ * (h ^ 2 - g (γ t) (γ (t + h) - γ t) (γ (t + h) - γ t)) by field_simp, abs_mul,
    abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ K * ‖γ (t + h) - γ t‖ ^ 3 := h4
    _ ≤ K * (2 * K * h) ^ 3 := by gcongr
    _ = h ^ 2 * (8 * K ^ 4 * h) := by ring

theorem norm_speed_le (hγ : IsShortest D x₀ R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) {t : ℝ}
    (ht : t ∈ Icc 0 ℓ) : ‖p t‖ ≤ K := by
  have h1 := H.lower _ (hγ.mem t ht) (p t)
  rw [H.speed hγ hp hd ht] at h1
  refine abs_le_of_sq_le_sq' ?_ (zero_le_one.trans H.one_le) |>.2
  nlinarith [H.one_le]

/-- The change of the energy density up to second order. -/
theorem apply_le {x y u w : E} {ε M : ℝ} (hx : x ∈ ball x₀ R) (hy : x + ε • y ∈ ball x₀ R) (hε : |ε| ≤ 1) (hM : 1 ≤ M)
    (h1 : ‖y‖ ≤ M) (h2 : ‖u‖ ≤ M) (h3 : ‖w‖ ≤ M) :
    g (x + ε • y) (u + ε • w) (u + ε • w) ≤ g x u u + ε * (2 * g x u w + g' x y u u) + 8 * K * M ^ 4 * ε ^ 2 := by
  have hK := H.one_le
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by linarith
  have a1 : ‖u + ε • w‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg w, abs_nonneg ε]
  have a2 : ‖g (x + ε • y) - g x - g' x (ε • y)‖ ≤ K * (ε ^ 2 * M ^ 2) := by
    refine (H.norm_taylor_le hx hy).trans ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    gcongr
  have a3 := (abs_le.1 (abs_apply_le_of_le a2 a1 a1)).2
  have hy' : ‖g' x y‖ ≤ K * M := ((g' x).le_opNorm y).trans (by gcongr; exact H.bound' x hx)
  have b1 := (abs_le.1 (abs_apply_le_of_le (H.bound x hx) h3 h3)).2
  have b2 := (abs_le.1 (abs_apply_le_of_le hy' h2 h3)).2
  have b3 := (abs_le.1 (abs_apply_le_of_le hy' h3 h2)).2
  have b4 := abs_apply_le_of_le hy' h3 h3
  have b5 : ε * g' x y w w ≤ K * M * M * M := by
    calc ε * g' x y w w ≤ |ε * g' x y w w| := le_abs_self _
      _ = |ε| * |g' x y w w| := abs_mul _ _
      _ ≤ 1 * (K * M * M * M) := by gcongr
      _ = _ := one_mul _
  simp only [map_add, map_smul, add_apply, smul_apply,
    sub_apply, smul_eq_mul] at a3 ⊢
  have hsym := H.symm x hx w u
  have hMM : K * M ^ 2 ≤ K * M ^ 4 := by gcongr; norm_num
  have hM3 : K * M ^ 3 ≤ K * M ^ 4 := by gcongr; norm_num
  have e : g x w w + g' x y u w + g' x y w u + ε * g' x y w w ≤ 4 * K * M ^ 4 := by linarith
  have e' := mul_le_mul_of_nonneg_left e (sq_nonneg ε)
  linear_combination a3 + e' + ε * hsym

/-- The square of the distance of the ends, up to second order, if the path is moved by `ε ψ` in the direction `v`. -/
theorem sq_dist_le (hγ : IsShortest D x₀ R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) (v : E)
    {ψ ψ' : ℝ → ℝ} (hψ' : Continuous ψ') (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) :
    ∃ C, 0 ≤ C ∧ ∃ η > 0, ∀ ε : ℝ, |ε| ≤ η → D (γ 0 + ε • ψ 0 • v) (γ ℓ + ε • ψ ℓ • v) ^ 2 ≤ ℓ ^ 2 +
      ℓ * (ε * (∫ t in (0)..ℓ, (2 * g (γ t) (p t) v * ψ' t + g' (γ t) v (p t) (p t) * ψ t)) + C * ε ^ 2) := by
  have hℓ := hγ.pos
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have hgc : ContinuousOn (fun t => g (γ t)) (Icc 0 ℓ) := H.continuousOn.comp hγc.continuousOn hγ.mem
  have hgc' : ContinuousOn (fun t => g' (γ t)) (Icc 0 ℓ) := H.continuousOn'.comp hγc.continuousOn hγ.mem
  have hK := H.one_le
  let F (t : ℝ) : ℝ := 2 * g (γ t) (p t) v * ψ' t + g' (γ t) v (p t) (p t) * ψ t
  have hF : ContinuousOn F (Icc 0 ℓ) :=
    ((continuousOn_const.mul ((hgc.clm_apply hp.continuousOn).clm_apply continuousOn_const)).mul hψ'.continuousOn).add
      ((((hgc'.clm_apply continuousOn_const).clm_apply hp.continuousOn).clm_apply hp.continuousOn).mul hψc.continuousOn)
  -- bounds along the path
  obtain ⟨M, hM, hM'⟩ : ∃ M, 1 ≤ M ∧ ∀ t ∈ Icc 0 ℓ, ‖p t‖ ≤ M ∧ ‖ψ t • v‖ ≤ M ∧ ‖ψ' t • v‖ ≤ M := by
    obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 ℓ) hp.continuousOn
    obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 ℓ)
      (f := fun t => ψ t • v) (by fun_prop)
    obtain ⟨d, hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 ℓ)
      (f := fun t => ψ' t • v) (by fun_prop)
    exact ⟨max 1 (max a (max b d)), le_max_left _ _, fun t ht =>
      ⟨(ha t ht).trans (by simp), (hb t ht).trans (by simp), (hd t ht).trans (by simp)⟩⟩
  obtain ⟨δ, hδ, hball⟩ := (isCompact_Icc.image hγc).exists_thickening_subset_open isOpen_ball
    (image_subset_iff.2 hγ.mem)
  let C : ℝ := ℓ * (8 * K * M ^ 4)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, min 1 (δ / (2 * M)), by positivity, fun ε hε' => ?_⟩
  have hε : |ε| ≤ 1 := hε'.trans (min_le_left _ _)
  have hεδ : |ε| * M < δ := by
    have := hε'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  · change _ ≤ ℓ ^ 2 + ℓ * (ε * (∫ t in (0)..ℓ, F t) + C * ε ^ 2)
    have hin : ∀ t ∈ Icc 0 ℓ, γ t + ε • ψ t • v ∈ ball x₀ R := fun t ht => hball (by
      refine mem_thickening_iff.2 ⟨γ t, mem_image_of_mem _ ht, ?_⟩
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hM' t ht).2.1 (abs_nonneg _)).trans_lt hεδ)
    have hc' : Continuous fun t => p t + ε • ψ' t • v := by fun_prop
    have hcd : ∀ t, HasDerivAt (fun t => γ t + ε • ψ t • v) (p t + ε • ψ' t • v) t := fun t =>
      (hd t).add (((hψ t).smul_const v).const_smul ε)
    have h2 := H.energy _ _ ℓ hℓ hc' hcd hin
    have hcc : Continuous fun t => γ t + ε • ψ t • v := by fun_prop
    have h3 : ∫ t in (0)..ℓ, g (γ t + ε • ψ t • v) (p t + ε • ψ' t • v) (p t + ε • ψ' t • v) ≤
        ∫ t in (0)..ℓ, (1 + 8 * K * M ^ 4 * ε ^ 2 + ε * F t) := by
      refine integral_mono_on hℓ.le ?_ ?_ fun t ht => ?_
      · exact (((H.continuousOn.comp hcc.continuousOn hin).clm_apply hc'.continuousOn).clm_apply
          hc'.continuousOn).intervalIntegrable_of_Icc hℓ.le
      · exact (continuousOn_const.add (continuousOn_const.mul hF)).intervalIntegrable_of_Icc hℓ.le
      · obtain ⟨b1, b2, b3⟩ := hM' t ht
        have := H.apply_le (hγ.mem t ht) (hin t ht) hε hM b2 b1 b3
        rw [H.speed hγ hp hd ht] at this
        simp only [map_smul, smul_apply, smul_eq_mul] at this
        simp only [F]
        linarith
    have hF' : IntervalIntegrable (fun t => ε * F t) volume 0 ℓ :=
      (continuousOn_const.mul hF).intervalIntegrable_of_Icc hℓ.le
    rw [integral_add (continuous_const.intervalIntegrable _ _) hF', intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul] at h3
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hℓ.le)
    refine h4.trans_eq ?_
    simp only [C]; ring

/-- The first variation of the energy vanishes. -/
theorem variation (hγ : IsShortest D x₀ R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) (v : E)
    {ψ ψ' : ℝ → ℝ} (hψ' : Continuous ψ') (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (h0 : ψ 0 = 0) (h1 : ψ ℓ = 0) :
    ∫ t in (0)..ℓ, (2 * g (γ t) (p t) v * ψ' t + g' (γ t) v (p t) (p t) * ψ t) = 0 := by
  have hℓ := hγ.pos
  obtain ⟨C, hC, η, hη, key⟩ := H.sq_dist_le hγ hp hd v hψ' hψ
  simp only [h0, h1, zero_smul, smul_zero, add_zero] at key
  rw [hγ.dist 0 ⟨le_rfl, hℓ.le⟩ ℓ ⟨hℓ.le, le_rfl⟩ hℓ.le, sub_zero] at key
  set A := ∫ t in (0)..ℓ, (2 * g (γ t) (p t) v * ψ' t + g' (γ t) v (p t) (p t) * ψ t)
  have key : ∀ ε : ℝ, |ε| ≤ η → 0 ≤ ε * A + C * ε ^ 2 := fun ε hε =>
    nonneg_of_mul_nonneg_right (by linarith [key ε hε]) hℓ
  -- the linear term dominates for small `ε` of both signs
  by_contra hne
  have hA : 0 < |A| := abs_pos.2 hne
  let e : ℝ := min η (|A| / (2 * (C + 1)))
  have he : 0 < e := lt_min hη (by positivity)
  have he3 : C * e < |A| := by
    have : e ≤ |A| / (2 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have k1 := key e (by rw [abs_of_pos he]; exact min_le_left _ _)
  have k2 := key (-e) (by rw [abs_neg, abs_of_pos he]; exact min_le_left _ _)
  have k3 : |A| ≤ C * e := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ he <;> linarith
  exact he3.not_ge k3

/-- The equation for the derivative of a shortest path. -/
theorem equation (hγ : IsShortest D x₀ R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) (v : E) {s t : ℝ}
    (hs : s ∈ Icc 0 ℓ) (ht : t ∈ Icc 0 ℓ) :
    2 * g (γ t) (p t) v - 2 * g (γ s) (p s) v = ∫ u in s..t, g' (γ u) v (p u) (p u) := by
  have hℓ := hγ.pos
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  -- extend the coefficients to all times
  let π (t : ℝ) : ℝ := max 0 (min t ℓ)
  have hπ : Continuous π := by fun_prop
  have hπm : ∀ t, π t ∈ Icc 0 ℓ := fun t => ⟨le_max_left _ _, max_le hℓ.le (min_le_right _ _)⟩
  have hπe : ∀ t ∈ Icc 0 ℓ, π t = t := fun t ht => by simp only [π]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have h1 : Continuous fun t => g (γ (π t)) :=
    H.continuousOn.comp_continuous (hγc.comp hπ) fun t => hγ.mem _ (hπm t)
  have h2 : Continuous fun t => g' (γ (π t)) :=
    H.continuousOn'.comp_continuous (hγc.comp hπ) fun t => hγ.mem _ (hπm t)
  have hpπ : Continuous fun t => p (π t) := hp.comp hπ
  let A (t : ℝ) : ℝ := 2 * g (γ (π t)) (p (π t)) v
  let B (t : ℝ) : ℝ := g' (γ (π t)) v (p (π t)) (p (π t))
  have hA : Continuous A := continuous_const.mul ((h1.clm_apply hpπ).clm_apply continuous_const)
  have hB : Continuous B := ((h2.clm_apply continuous_const).clm_apply hpπ).clm_apply hpπ
  have h3 : A t - A s = ∫ u in s..t, B u := by
    refine sub_eq_integral_of_variation hA hB hℓ (fun ψ ψ' hψ' hψ h0 h1 => ?_) hs ht
    refine Eq.trans ?_ (H.variation hγ hp hd v hψ' hψ h0 h1)
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le hℓ.le] at hu
    simp only [A, B, hπe u hu]
  simp only [A, hπe s hs, hπe t ht] at h3
  rw [h3]
  refine integral_congr fun u hu => ?_
  have hu' : u ∈ Icc 0 ℓ := ordConnected_Icc.uIcc_subset hs ht hu
  simp only [B, hπe u hu']

/-- Two short shortest paths with the same start, and with the same end or a common beginning, are equal. -/
theorem eqOn [CompleteSpace E] {c c₁ : ℝ → E} (hc : IsShortest D x₀ R c ℓ) (hc₁ : IsShortest D x₀ R c₁ ℓ)
    (hℓ1 : 10 * K ^ 4 * ℓ ≤ 1) (h0 : c 0 = c₁ 0) (h : c ℓ = c₁ ℓ ∨ ∃ a > 0, EqOn c c₁ (Icc 0 a)) :
    EqOn c c₁ (Icc 0 ℓ) := by
  have hℓ := hc.pos
  have hK := H.one_le
  have hK0 : 0 ≤ K := by linarith
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hℓ2 : ℓ ≤ 1 := by nlinarith
  obtain ⟨γ, p, hp, hd, he⟩ := H.exists_deriv hc
  obtain ⟨γ₁, p₁, hp₁, hd₁, he₁⟩ := H.exists_deriv hc₁
  have hγ := hc.congr he
  have hγ₁ := hc₁.congr he₁
  have m0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  have m1 : ℓ ∈ Icc 0 ℓ := ⟨hℓ.le, le_rfl⟩
  -- the difference and its derivative
  let w (t : ℝ) : E := γ t - γ₁ t
  let w' (t : ℝ) : E := p t - p₁ t
  have hw' : Continuous w' := hp.sub hp₁
  have hw : ∀ t, HasDerivAt w (w' t) t := fun t => (hd t).sub (hd₁ t)
  have hw0 : w 0 = 0 := by simp only [w]; rw [he m0, he₁ m0, h0, sub_self]
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hℓ.le) hw'.norm.continuousOn
  set M := ‖w' t₀‖
  have hM : ∀ t ∈ Icc 0 ℓ, ‖w' t‖ ≤ M := fun t ht => hmax ht
  have hM0 : 0 ≤ M := norm_nonneg _
  have hwM : ∀ t ∈ Icc 0 ℓ, ‖w t‖ ≤ ℓ * M := fun t ht => by
    have h1 : ∫ u in (0)..t, w' u = w t - w 0 := integral_eq_sub_of_hasDerivAt (fun u _ => hw u)
      (hw'.intervalIntegrable _ _)
    rw [hw0, sub_zero] at h1
    rw [← h1]
    refine (norm_integral_le_of_norm_le_const (C := M) fun u hu => ?_).trans ?_
    · rw [uIoc_of_le ht.1] at hu; exact hM u ⟨hu.1.le, hu.2.trans ht.2⟩
    · rw [sub_zero, abs_of_nonneg ht.1, mul_comm]; gcongr; exact ht.2
  have hγs : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, ‖γ t - γ s‖ ≤ K * ℓ := fun s hs t ht => by
    have h1 : ∫ u in s..t, p u = γ t - γ s := integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (hp.intervalIntegrable _ _)
    rw [← h1]
    refine (norm_integral_le_of_norm_le_const (C := K) fun u hu => ?_).trans ?_
    · exact H.norm_speed_le hγ hp hd (ordConnected_Icc.uIcc_subset hs ht (uIoc_subset_uIcc hu))
    · gcongr; exact abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  -- the difference of the derivatives changes little
  have key : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, ‖w' t - w' s‖ ≤ 1 / 2 * M := by
    intro s hs t ht
    set v := w' t - w' s with hv
    have q := fun u hu => H.norm_speed_le hγ hp hd (t := u) hu
    have q₁ := fun u hu => H.norm_speed_le hγ₁ hp₁ hd₁ (t := u) hu
    have e1 := H.equation hγ hp hd v hs ht
    have e2 := H.equation hγ₁ hp₁ hd₁ v hs ht
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    have hγc₁ : Continuous γ₁ := continuous_iff_continuousAt.2 fun t => (hd₁ t).continuousAt
    have hsub : uIcc s t ⊆ Icc 0 ℓ := ordConnected_Icc.uIcc_subset hs ht
    have i1 : IntervalIntegrable (fun u => g' (γ u) v (p u) (p u)) volume s t :=
      ((((H.continuousOn'.comp hγc.continuousOn fun u hu => hγ.mem u (hsub hu)).clm_apply
        continuousOn_const).clm_apply hp.continuousOn).clm_apply hp.continuousOn).intervalIntegrable
    have i2 : IntervalIntegrable (fun u => g' (γ₁ u) v (p₁ u) (p₁ u)) volume s t :=
      ((((H.continuousOn'.comp hγc₁.continuousOn fun u hu => hγ₁.mem u (hsub hu)).clm_apply
        continuousOn_const).clm_apply hp₁.continuousOn).clm_apply hp₁.continuousOn).intervalIntegrable
    have e3 : |(∫ u in s..t, g' (γ u) v (p u) (p u)) - ∫ u in s..t, g' (γ₁ u) v (p₁ u) (p₁ u)| ≤
        3 * K ^ 3 * M * ‖v‖ * ℓ := by
      rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 3 * K ^ 3 * M * ‖v‖) fun u hu => ?_).trans ?_
      · have hu := hsub (uIoc_subset_uIcc hu)
        have f1 : ‖(g' (γ u) - g' (γ₁ u)) v‖ ≤ K * (ℓ * M) * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            gcongr
            exact (H.lipschitz _ (hγ.mem u hu) _ (hγ₁.mem u hu)).trans (by gcongr; exact hwM u hu))
        have f2 : ‖g' (γ₁ u) v‖ ≤ K * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact H.bound' _ (hγ₁.mem u hu))
        have f3 := abs_apply_le_of_le f1 (q u hu) (q u hu)
        have f4 := abs_apply_le_of_le f2 (hM u hu) (q u hu)
        have f5 := abs_apply_le_of_le f2 (q₁ u hu) (hM u hu)
        have f6 : g' (γ u) v (p u) (p u) - g' (γ₁ u) v (p₁ u) (p₁ u) =
            (g' (γ u) - g' (γ₁ u)) v (p u) (p u) + g' (γ₁ u) v (w' u) (p u) + g' (γ₁ u) v (p₁ u) (w' u) := by
          simp only [w', sub_apply, map_sub]; ring
        rw [Real.norm_eq_abs, f6]
        refine (abs_add_three _ _ _).trans ?_
        have f7 : K ^ 3 * M * ‖v‖ * ℓ ≤ K ^ 3 * M * ‖v‖ * 1 := by gcongr
        have f8 : K ^ 2 * (M * ‖v‖) ≤ K ^ 3 * (M * ‖v‖) := by gcongr; norm_num
        linarith
      · gcongr; exact abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    have g1 : |(g (γ₁ t) - g (γ t)) (p₁ t) v| ≤ K * (ℓ * M) * K * ‖v‖ := by
      refine abs_apply_le_of_le ((H.norm_sub_le (hγ₁.mem t ht) (hγ.mem t ht)).trans ?_) (q₁ t ht) le_rfl
      rw [norm_sub_rev]; gcongr; exact hwM t ht
    have g2 : |(g (γ t) - g (γ s)) (w' s) v| ≤ K * (K * ℓ) * M * ‖v‖ :=
      abs_apply_le_of_le ((H.norm_sub_le (hγ.mem t ht) (hγ.mem s hs)).trans (by gcongr; exact hγs s hs t ht))
        (hM s hs) le_rfl
    have g3 : |(g (γ s) - g (γ₁ s)) (p₁ s) v| ≤ K * (ℓ * M) * K * ‖v‖ :=
      abs_apply_le_of_le ((H.norm_sub_le (hγ.mem s hs) (hγ₁.mem s hs)).trans (by gcongr; exact hwM s hs))
        (q₁ s hs) le_rfl
    have g4 := H.lower _ (hγ.mem t ht) v
    have g5 : 2 * g (γ t) v v = (∫ u in s..t, g' (γ u) v (p u) (p u)) - (∫ u in s..t, g' (γ₁ u) v (p₁ u) (p₁ u)) +
        2 * (g (γ₁ t) - g (γ t)) (p₁ t) v - 2 * (g (γ t) - g (γ s)) (w' s) v + 2 * (g (γ s) - g (γ₁ s)) (p₁ s) v := by
      rw [← e1, ← e2]
      have : g (γ t) v v = g (γ t) (w' t) v - g (γ t) (w' s) v := by
        conv_lhs => rw [show g (γ t) v = g (γ t) (w' t) - g (γ t) (w' s) by rw [hv, map_sub]]
        rfl
      rw [this]
      simp only [w', sub_apply, map_sub]; ring
    have g6 : 2 * g (γ t) v v ≤ 9 * K ^ 3 * M * ‖v‖ * ℓ := by
      rw [g5]
      have f8 : K ^ 2 * (M * ‖v‖ * ℓ) ≤ K ^ 3 * (M * ‖v‖ * ℓ) := by gcongr; norm_num
      linarith [(abs_le.1 e3).2, (abs_le.1 g1).2, (abs_le.1 g2).1, (abs_le.1 g3).2]
    have g7 : ‖v‖ * ‖v‖ ≤ ‖v‖ * (1 / 2 * M) := by
      have h1 := mul_le_mul_of_nonneg_left g6 hK0
      have h2 := mul_le_mul_of_nonneg_right hℓ1 (show 0 ≤ M * ‖v‖ by positivity)
      have h3 : 0 ≤ K ^ 4 * ℓ * (M * ‖v‖) := by positivity
      linarith
    rcases (norm_nonneg v).eq_or_lt with h1 | h1
    · rw [← h1]; positivity
    · exact le_of_mul_le_mul_left g7 h1
  have hMle : M ≤ 1 / 2 * M := by
    rcases h with h | ⟨a, ha, h⟩
    · -- the mean of the derivative is zero
      have h1 : ∫ u in (0)..ℓ, w' u = 0 := by
        rw [integral_eq_sub_of_hasDerivAt (fun u _ => hw u) (hw'.intervalIntegrable _ _), hw0, sub_zero]
        simp only [w]; rw [he m1, he₁ m1, h, sub_self]
      have h2 : ℓ • w' t₀ = ∫ u in (0)..ℓ, (w' t₀ - w' u) := by
        rw [integral_sub (continuous_const.intervalIntegrable _ _) (hw'.intervalIntegrable _ _), h1,
          intervalIntegral.integral_const, sub_zero, sub_zero]
      have h3 : ‖ℓ • w' t₀‖ ≤ 1 / 2 * M * |ℓ - 0| := by
        rw [h2]
        refine norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [uIoc_of_le hℓ.le] at hu
        exact key u ⟨hu.1.le, hu.2⟩ t₀ ht₀
      rw [norm_smul, Real.norm_of_nonneg hℓ.le, sub_zero, abs_of_pos hℓ, mul_comm] at h3
      exact le_of_mul_le_mul_right h3 hℓ
    · -- the derivative at the start is zero
      have h1 : w' 0 = 0 := by
        have h2 : HasDerivWithinAt w 0 (Icc 0 (min a ℓ)) 0 :=
          (hasDerivWithinAt_const 0 _ (0 : E)).congr (fun t ht => by
            have m : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
            simp only [w]; rw [he m, he₁ m, h ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, sub_self]) hw0
        exact (uniqueDiffOn_Icc (lt_min ha hℓ) 0 ⟨le_rfl, (lt_min ha hℓ).le⟩).eq_deriv _
          (hw 0).hasDerivWithinAt h2
      have h2 := key 0 m0 t₀ ht₀
      rwa [h1, sub_zero] at h2
  have hM00 : M = 0 := by linarith
  intro t ht
  have h1 := hwM t ht
  rw [hM00, mul_zero] at h1
  have h2 : γ t = γ₁ t := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  rwa [he ht, he₁ ht] at h2

end LocalMetric

end PhysicalMemory
