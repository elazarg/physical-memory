module

public import PhysicalMemory.LocalCBB
public import PhysicalMemory.LoopSeventeenComplete
public import PhysicalMemory.Geometry.Rays

/-!
# Comparing radial distances in a single tangent space

Sample every segment from p at a common fraction t. The metric frozen
at p approximates squared distances with an error of order t³. After
rescaling and taking a limit, comparison from below makes all the
Euclidean distances at least as large as the original ones. Comparison
from above gives the other inequality, for the same map.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Bundle Manifold
open scoped ContDiff

variable {X : Type} [MetricSpace X]

/-- The point in CAT(0) comparison must equal any prescribed divider.
Take the divider itself as the third vertex. -/
theorem CATZeroComparison.at_divides (h : CATZeroComparison X) {a b m : X}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : Divides a b t m) (u : X) :
    dist m u ^ 2 ≤ (1-t) * dist a u ^ 2 + t * dist b u ^ 2 - t*(1-t) * dist a b ^ 2 := by
  obtain ⟨z,hz⟩ := h a b t ht.1 ht.2
  have he := hz m
  rw [hm.1, dist_comm b m, hm.2] at he
  have hzm : z = m := dist_eq_zero.mp (by nlinarith only [he])
  exact hzm ▸ hz u

theorem CATZeroComparison.radial (h : CATZeroComparison X) {p a b x y : X}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : Divides p a t x) (hy : Divides p b t y) :
    dist x y ^ 2 ≤ t^2 * dist a b ^ 2 := by
  have h₁ := h.at_divides ht hy a
  have h₂ := h.at_divides ht hx y
  rw [dist_comm b a, dist_comm y a] at h₁
  rw [hy.1] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.1, h₂]

/-- Compare two segments after shortening them in the same proportion. -/
theorem CBBZeroComparison.radial (hc : CBBZeroComparison X) {o A B a b : X}
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : Divides o A t a) (hb : Divides o B t b) :
    t^2 * dist A B ^ 2 ≤ dist a b ^ 2 := by
  have h₁ := hc o B t ht ht' b hb A
  have h₂ := hc o A t ht ht' a ha b
  rw [dist_comm B A, dist_comm b A] at h₁
  rw [hb.1] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ ht, h₂]

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  {o : X} (C : RayChart E o)

/-- Use the form frozen at the centre throughout the ball. The size of
the error is uniform in both endpoints. -/
theorem RayChart.chart_error {s : ℝ} (hs : 0 < s) (hr : s < C.r)
    {x y : X} (hx : dist o x ≤ s) (hy : dist o y ≤ s) :
    |dist x y ^ 2 - C.g (C.coord o) (C.coord y - C.coord x) (C.coord y - C.coord x)| ≤
      128 * C.K^4 * s^3 := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.metric.one_le
  have close (z : X) (hz : dist o z ≤ s) : z ∈ ball o C.r := mem_ball'.mpr (hz.trans_lt hr)
  have bound (u v : X) (hu : dist o u ≤ s) (hv : dist o v ≤ s) :
      ‖C.coord v - C.coord u‖ ≤ 4 * C.K * s := by
    have hd := C.metric.norm_le (C.near u (close u hu)).2 (C.near v (close v hv)).2 dist_nonneg
    change ‖C.coord v - C.coord u‖ ≤ 2 * C.K * dist
      ((extChartAt 𝓘(ℝ, E) o).symm (C.coord u)) ((extChartAt 𝓘(ℝ, E) o).symm (C.coord v)) at hd
    rw [C.symm_coord (close u hu), C.symm_coord (close v hv)] at hd
    refine hd.trans ?_
    have h₁ := (dist_triangle_left u v o).trans (add_le_add hu hv)
    linarith only [mul_le_mul_of_nonneg_left h₁ hK]
  have hxy := bound x y hx hy
  have h₁ := C.metric.near (C.coord x) (C.near _ (close x hx)).2 (C.coord y) (C.near _ (close y hy)).2
  rw [C.symm_coord (close x hx), C.symm_coord (close y hy)] at h₁
  have h₂ := C.metric.norm_sub_le (x := C.coord x) (y := C.coord o)
    (C.near _ (close x hx)).2 (C.near _ C.center_mem).2
  have h₃ := abs_apply_le_of_le
    (h₂.trans (mul_le_mul_of_nonneg_left (bound o x (by simpa using hs.le) hx) hK)) hxy hxy
  simp only [sub_apply] at h₃
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 3) hK)
  exact (abs_sub_le _ (C.g (C.coord x) (C.coord y - C.coord x) (C.coord y - C.coord x)) _).trans
    ((add_le_add h₄ h₃).trans_eq (by ring))

end Chart

/-- Rescale the chart vectors and take a common limit. Each radius is
known exactly, so the rescaled vectors for each point stay bounded.
A single ultrafilter preserves the comparisons for all pairs at once. -/
private theorem model_of_scaled_distances {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (p : X) (F : ℝ → X → V) (D : ℝ → X → X → ℝ)
    (hD : ∀ a, ∀ᶠ t in 𝓝[>] (0 : ℝ), D t a p = t^2 * dist a p ^ 2)
    (hF : ∀ a b, ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |D t a b - dist (F t a) (F t b) ^ 2| ≤ K * t^3) :
    ∃ f : X → V, (∀ a, ‖f a‖ = dist a p) ∧
      ∀ a b, Tendsto (fun t => D t a b / t^2) (Ultrafilter.of (𝓝[>] (0 : ℝ))) (𝓝 (dist (f a) (f b)^2)) := by
  let Z (t : ℝ) (a : X) := t⁻¹ • (F t a - F t p)
  have hd (a b : X) : Tendsto (fun t => D t a b / t^2 - dist (Z t a) (Z t b)^2) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨K, hK⟩ := hF a b
    have h₁ : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul K
    refine squeeze_zero_norm' ?_ h₁
    filter_upwards [self_mem_nhdsWithin, hK] with t ht hk
    change 0 < t at ht
    simp only [Z, dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    rw [Real.norm_eq_abs, show D t a b / t^2 - (t⁻¹ * dist (F t a) (F t b)) ^ 2 =
      (D t a b - dist (F t a) (F t b) ^ 2) / t^2 by field_simp,
      abs_div, abs_of_pos (sq_pos_of_pos ht), div_le_iff₀ (sq_pos_of_pos ht)]
    exact hk.trans_eq (by ring)
  have radius (a : X) : Tendsto (fun t => ‖Z t a‖) (𝓝[>] 0) (𝓝 (dist a p)) := by
    have h : Tendsto (fun t => ‖Z t a‖^2) (𝓝[>] 0) (𝓝 (dist a p ^ 2)) := by
      have h := (hd a p).const_sub (dist a p^2)
      rw [sub_zero] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin,hD a] with t ht he
      change 0 < t at ht
      rw [he, mul_div_cancel_left₀ _ (sq_pos_of_pos ht).ne', sub_sub_cancel,
        show Z t p = 0 by simp [Z], dist_zero_right]
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hu : (u : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have limit (a : X) : ∃ z, Tendsto (fun t => Z t a) u (𝓝 z) := by
    have hb : ∀ᶠ t in (u : Filter ℝ), Z t a ∈ closedBall (0 : V) (dist a p + 1) := by
      filter_upwards [((radius a).mono_left hu).eventually (gt_mem_nhds (lt_add_one (dist a p)))] with t ht
      exact mem_closedBall_zero_iff.mpr ht.le
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : V) (dist a p + 1)).ultrafilter_le_nhds
      (u.map fun t => Z t a) (le_principal_iff.mpr hb)
    exact ⟨z, hz⟩
  choose f hf using limit
  refine ⟨f, fun a => tendsto_nhds_unique (hf a).norm ((radius a).mono_left hu), fun a b => ?_⟩
  simpa only [sub_add_cancel, zero_add] using
    (((hd a b).mono_left hu).add (((hf a).dist (hf b)).pow 2))

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- Along all segments from `p`, rescaled squared distances tend to the
squared distances between tangent vectors along a single ultrafilter. -/
theorem IsCompleteRiemannian.tangent_limits (hX : IsCompleteRiemannian d X) (p : X) :
    ∃ (c : ℝ → X → X) (f : X → EuclideanSpace ℝ (Fin d)),
      (∀ t a, t ∈ Icc (0 : ℝ) 1 → Divides p a t (c t a)) ∧ (∀ a, ‖f a‖ = dist a p) ∧
      ∀ a b, Tendsto (fun t => dist (c t a) (c t b)^2 / t^2) (Ultrafilter.of (𝓝[>] (0 : ℝ)))
        (𝓝 (dist (f a) (f b)^2)) := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  obtain ⟨C, hg⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  let T := TangentSpace (𝓡 d) ((extChartAt (𝓡 d) p).symm (C.coord p))
  have : FiniteDimensional ℝ T := inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d)))
  have hd : Module.finrank ℝ T = d := finrank_euclideanSpace_fin
  let A : T ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := ((stdOrthonormalBasis ℝ T).reindex (finCongr hd)).repr
  have : Nonempty X := ⟨p⟩
  choose! c hc using fun (t : ℝ) (a : X) (ht : t ∈ Icc (0 : ℝ) 1) =>
    hX.shortestPaths.exists_divides p a ht
  let F (x : X) := A (chartDeriv p (C.coord p) (C.coord x))
  let D (t : ℝ) (a b : X) := dist (c t a) (c t b)^2
  have rad (a : X) : ∀ᶠ t in 𝓝[>] (0:ℝ), D t a p = t^2 * dist a p ^ 2 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have hp : c t p = p := (dist_eq_zero.mp (by simpa using (hc t p ht').1 : dist p (c t p) = 0)).symm
    unfold D
    rw [hp, dist_comm, (hc t a ht').1, mul_pow, dist_comm a p]
  have err (a b : X) : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |D t a b - dist (F (c t a)) (F (c t b)) ^ 2| ≤ K * t^3 := by
    let M := dist p a + dist p b + 1
    have hM : 0 < M := by unfold M; positivity
    have ha : dist p a ≤ M := by unfold M; linarith [dist_nonneg (x := p) (y := b)]
    have hb : dist p b ≤ M := by unfold M; linarith [dist_nonneg (x := p) (y := a)]
    refine ⟨128 * C.K^4 * M^3, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos C.r_pos hM))] with t ht
    obtain ⟨ht, ht'⟩ := ht
    obtain ⟨ht₁, hr⟩ := lt_min_iff.mp ht'
    have hm : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, ht₁.le⟩
    have h₁ := hc t a hm
    have h₂ := hc t b hm
    have he := C.chart_error (mul_pos ht hM) ((lt_div_iff₀ hM).mp hr)
      (h₁.1.trans_le (mul_le_mul_of_nonneg_left ha ht.le))
      (h₂.1.trans_le (mul_le_mul_of_nonneg_left hb ht.le))
    have hsub : chartDeriv p (C.coord p) (C.coord (c t b) - C.coord (c t a)) =
        chartDeriv p (C.coord p) (C.coord (c t b)) - chartDeriv p (C.coord p) (C.coord (c t a)) :=
      (chartDeriv p (C.coord p)).map_sub _ _
    rw [hg.eq_inner, real_inner_self_eq_norm_sq, hsub] at he
    unfold D
    rw [dist_comm (F _)]
    unfold F
    rw [A.dist_map, dist_eq_norm]
    exact he.trans_eq (by ring)
  obtain ⟨f, hf, hlim⟩ := model_of_scaled_distances p (fun t a => F (c t a)) D rad err
  exact ⟨c, f, hc, hf, hlim⟩

/-- A single choice of vectors compares every pair of points. -/
theorem IsCompleteRiemannian.tangent_model (hX : IsCompleteRiemannian d X) (p : X) :
    ∃ f : X → EuclideanSpace ℝ (Fin d), (∀ a, ‖f a‖ = dist a p) ∧
      (CBBZeroComparison X → ∀ a b, dist a b ≤ dist (f a) (f b)) ∧
      (CATZeroComparison X → ∀ a b, dist (f a) (f b) ≤ dist a b) := by
  obtain ⟨c, f, hc, hf, hlim⟩ := hX.tangent_limits p
  have hu : (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  refine ⟨f,hf,?_,?_⟩
  · intro h a b
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    apply ge_of_tendsto (hlim a b)
    filter_upwards [hu (Ioc_mem_nhdsGT zero_lt_one)] with t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [le_div_iff₀ (sq_pos_of_pos ht.1), mul_comm]
    exact h.radial ht'.1 ht'.2 (hc t a ht') (hc t b ht')
  · intro h a b
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    apply le_of_tendsto (hlim a b)
    filter_upwards [hu (Ioc_mem_nhdsGT zero_lt_one)] with t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [div_le_iff₀ (sq_pos_of_pos ht.1), mul_comm]
    exact h.radial ht' (hc t a ht') (hc t b ht')

end PhysicalMemory
