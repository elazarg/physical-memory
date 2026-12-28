module

public import PhysicalMemory.Geometry.ChartMetric
public import PhysicalMemory.Geometry.Dimension
public import PhysicalMemory.Geometry.Length
public import PhysicalMemory.Geometry.Paths

/-!
# Riemannian manifolds

A complete Riemannian manifold has shortest paths. On a closed one they do not branch, points close to each other are
joined by only one of them, and close to a point the distances are almost those of a Euclidean space. Riemannian
manifolds are those of Mathlib: the distance is the infimum of the lengths of continuously differentiable paths.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set MeasureTheory Manifold Bundle Metric Filter
open scoped ContDiff Topology ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [MetricSpace X] [ChartedSpace E X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]

theorem exists_path (x y : X) {ε : ℝ} (hε : 0 < ε) : ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) ∧ pathELength 𝓘(ℝ, E) γ 0 1 ≤ ENNReal.ofReal (dist x y + ε) := by
  have h : riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨γ, h0, h1, h2, h3⟩ := exists_lt_of_riemannianEDist_lt h
  exact ⟨γ, h0, h1, h2, h3.le⟩

theorem edist_le_length {γ : ℝ → X} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b)) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ pathELength 𝓘(ℝ, E) γ a b := by
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ a) (γ b)]
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

theorem almostShortestPaths (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X] :
    AlmostShortestPaths X := by
  intro x y ε hε
  obtain ⟨γ, h0, h1, hγ, hL⟩ := exists_path (E := E) x y hε
  have hfin : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → pathELength 𝓘(ℝ, E) γ a b ≠ ⊤ := fun ha hb =>
    ((pathELength_mono ha hb).trans hL).trans_lt ENNReal.ofReal_lt_top |>.ne
  refine ⟨γ, fun t => (pathELength 𝓘(ℝ, E) γ 0 t).toReal, h0, h1, hγ.continuousOn, fun a ha b hb hab => ?_, ?_⟩
  · beta_reduce
    rw [← pathELength_add ha.1 hab, ENNReal.toReal_add (hfin le_rfl ha.2) (hfin ha.1 hb.2), add_sub_cancel_left,
      dist_edist]
    exact ENNReal.toReal_mono (hfin ha.1 hb.2) (edist_le_length (hγ.mono (Icc_subset_Icc ha.1 hb.2)) hab)
  · beta_reduce
    rw [pathELength_self, ENNReal.toReal_zero, sub_zero]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hL

/-- A closed Riemannian manifold has shortest paths. -/
theorem shortestPaths_of_riemannian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
    [CompactSpace X] : ShortestPaths X :=
  (almostShortestPaths E).shortestPaths

/-- The theorem of Hopf and Rinow, without geodesics: in a complete Riemannian manifold of finite dimension closed
balls are compact, and any two points are joined by a shortest path. The manifold is connected, since distances are
finite. -/
theorem properSpace_of_complete (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
    [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [CompleteSpace X] : ProperSpace X := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  exact (almostShortestPaths E).properSpace

theorem shortestPaths_of_complete (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [CompleteSpace X] : ShortestPaths X :=
  have := properSpace_of_complete E (X := X)
  (almostShortestPaths E).shortestPaths

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The distance is at most the length of a curve in the chart. -/
theorem IsForm.dist_le {q : X} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsForm q g) {c : ℝ → E} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hc : ContDiffOn ℝ 1 c (Icc 0 ℓ)) (hT : ∀ t ∈ Icc 0 ℓ, c t ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    dist ((extChartAt 𝓘(ℝ, E) q).symm (c 0)) ((extChartAt 𝓘(ℝ, E) q).symm (c ℓ)) ≤
      ∫ t in (0)..ℓ, √(g (c t) (derivWithin c (Icc 0 ℓ) t) (derivWithin c (Icc 0 ℓ) t)) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 ((extChartAt 𝓘(ℝ, E) q).symm ∘ c) (Icc 0 ℓ) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) q).of_le (by simp)).comp (contMDiffOn_iff_contDiffOn.2 hc) hT
  have h2 := edist_le_length h1 hℓ.le
  rw [hg.length c ℓ hℓ hc hT, edist_dist] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg hℓ.le fun _ _ => Real.sqrt_nonneg _)).1 h2

/-- Close points are joined by a curve in the chart that is not much longer than their distance. -/
theorem IsForm.exists_curve {q p : X} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsForm q g) {x y : X} {ε r : ℝ} {U : Set E}
    (hε : 0 < ε) (hU : U ⊆ (extChartAt 𝓘(ℝ, E) q).target)
    (hr : ∀ z ∈ ball p r, z ∈ (extChartAt 𝓘(ℝ, E) q).source ∧ extChartAt 𝓘(ℝ, E) q z ∈ U)
    (h : dist p x + dist x y + ε < r) :
    ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) ∧ c 0 = extChartAt 𝓘(ℝ, E) q x ∧
      c 1 = extChartAt 𝓘(ℝ, E) q y ∧
      ∫ t in (0)..1, √(g (c t) (derivWithin c (Icc 0 1) t) (derivWithin c (Icc 0 1) t)) ≤ dist x y + ε := by
  obtain ⟨γ, h0, h1, hγ, hL⟩ := exists_path (E := E) x y hε
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p r := fun t ht => by
    have h2 := (edist_le_length (hγ.mono (Icc_subset_Icc_right ht.2)) ht.1).trans (
      (pathELength_mono le_rfl ht.2).trans hL)
    rw [h0, edist_dist] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have := dist_triangle p x (γ t)
    rw [mem_ball']; linarith
  let c : ℝ → E := extChartAt 𝓘(ℝ, E) q ∘ γ
  have hc : ContDiffOn ℝ 1 c (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := q)).of_le (by simp)).comp hγ fun t ht => ?_
    have := (hr _ (hin t ht)).1
    rwa [extChartAt_source] at this
  have hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U := fun t ht => (hr _ (hin t ht)).2
  have h2 := hg.length c 1 one_pos hc fun t ht => hU (hcU t ht)
  have h3 : EqOn ((extChartAt 𝓘(ℝ, E) q).symm ∘ c) γ (Icc 0 1) := fun t ht =>
    (extChartAt 𝓘(ℝ, E) q).left_inv (hr _ (hin t ht)).1
  rw [pathELength_congr h3] at h2
  refine ⟨c, hc, hcU, congrArg _ h0, congrArg _ h1, ?_⟩
  rw [h2] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hL

variable [FiniteDimensional ℝ E]

/-- The distance close to a point `p` in the chart at `q` comes from the forms in the chart, as in `LocalMetric`. -/
theorem IsForm.exists_localMetric_at {q p : X} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsForm q g)
    (hp : p ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    ∃ g' R K, 0 < R ∧ ball (extChartAt 𝓘(ℝ, E) q p) R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧
      LocalMetric (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) g g'
        (extChartAt 𝓘(ℝ, E) q p) R K := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set φ := extChartAt 𝓘(ℝ, E) q
  set x₀ := φ p
  have hTo : IsOpen φ.target := isOpen_extChartAt_target q
  obtain ⟨R₁, hR₁, K₀, hK, hT, b1, b2, b3, b4, b5⟩ := exists_bounds hTo (φ.map_source hp)
    (hg.contDiffOn.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) hg.pos
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hK
  have B : FormBounds g x₀ R₁ K₀ := ⟨hK, hg.contDiffOn.continuousOn.mono hT, b1, fun x hx y hy =>
    (convex_ball x₀ R₁).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (b2 z hz).hasFDerivWithinAt) b3 hy hx,
    b5, hg.nonneg, hg.le_sqrt⟩
  -- a ball of the manifold inside the chart
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem (extChartAt_source_mem_nhds' (I := 𝓘(ℝ, E)) hp)
    ((continuousAt_extChartAt' (I := 𝓘(ℝ, E)) hp).preimage_mem_nhds (ball_mem_nhds x₀ hR₁)))
  let ρ := min (r / 4) (1 / 2)
  have hρ : 0 < ρ := by positivity
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  -- a ball of the chart that is mapped to a smaller ball
  have hψ : ContinuousAt φ.symm x₀ := continuousAt_extChartAt_symm' hp
  have hψ0 : φ.symm x₀ = p := φ.left_inv hp
  obtain ⟨R₂, hR₂, hR₂'⟩ := Metric.mem_nhds_iff.1 (hψ.preimage_mem_nhds (by rw [hψ0]; exact ball_mem_nhds p hρ))
  let K := 24 * K₀ ^ 9
  have hKK : K₀ ≤ K := by
    have : K₀ ^ 1 ≤ K₀ ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    simp only [K]; linarith [pow_nonneg hK0 9]
  have hK1 : 1 ≤ K := hK.trans hKK
  let R := min R₁ (min R₂ (1 / (8 * K ^ 2)))
  have hR : 0 < R := by positivity
  have hRR₁ : ball x₀ R ⊆ ball x₀ R₁ := ball_subset_ball (min_le_left _ _)
  have hRR₂ : ball x₀ R ⊆ ball x₀ R₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hRK : 8 * K ^ 2 * R ≤ 1 := by
    have : R ≤ 1 / (8 * K ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hR1 : 2 * R ≤ 1 := by nlinarith [one_le_pow₀ hK1 (n := 2)]
  have energy : ∀ (c c' : ℝ → E) (ℓ : ℝ), 0 < ℓ → Continuous c' → (∀ t, HasDerivAt c (c' t) t) →
      (∀ t ∈ Icc 0 ℓ, c t ∈ ball x₀ R) →
      dist (φ.symm (c 0)) (φ.symm (c ℓ)) ^ 2 ≤ ℓ * ∫ t in (0)..ℓ, g (c t) (c' t) (c' t) := by
    intro c c' ℓ hℓ hc' hd hm
    have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    have hc1 : ContDiff ℝ 1 c := contDiff_one_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by
      rw [funext fun t => (hd t).deriv]; exact hc'⟩
    have h1 := hg.dist_le hℓ hc1.contDiffOn fun t ht => hT (hRR₁ (hm t ht))
    have h2 : ∫ t in (0)..ℓ, √(g (c t) (derivWithin c (Icc 0 ℓ) t) (derivWithin c (Icc 0 ℓ) t)) =
        ∫ t in (0)..ℓ, √(g (c t) (c' t) (c' t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hℓ.le] at ht
      simp only [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ t ht)]
    rw [h2] at h1
    have h3 : ContinuousOn (fun t => √(g (c t) (c' t) (c' t))) (Icc 0 ℓ) :=
      (((B.continuousOn.comp hcc.continuousOn fun t ht => hRR₁ (hm t ht)).clm_apply hc'.continuousOn).clm_apply
        hc'.continuousOn).sqrt
    refine (pow_le_pow_left₀ dist_nonneg h1 2).trans ((sq_integral_le hℓ h3).trans_eq ?_)
    simp_rw [Real.sq_sqrt (hg.nonneg _ _)]
  refine ⟨fderiv ℝ g, R, K, hR, hRR₁.trans hT, hK1, hRK, fun x _ => hg.symm x, fun x hx v => ?_,
    fun x hx => (b1 x (hRR₁ hx)).trans hKK, fun x hx => b2 x (hRR₁ hx), fun x hx => (b3 x (hRR₁ hx)).trans hKK,
    fun x hx y hy => (b4 x (hRR₁ hx) y (hRR₁ hy)).trans (by gcongr), fun a ha b hb => ?_, energy⟩
  · exact (b5 x (hRR₁ hx) v).trans (mul_le_mul_of_nonneg_right hKK (hg.nonneg x v))
  set D := dist (φ.symm a) (φ.symm b)
  set u := b - a with hu
  set n := ‖u‖
  have hD0 : 0 ≤ D := dist_nonneg
  have hn0 : 0 ≤ n := norm_nonneg _
  have hn1 : n ≤ 1 := by
    have h := dist_triangle_right b a x₀
    rw [dist_eq_norm] at h
    linarith [mem_ball.1 ha, mem_ball.1 hb]
  have qa : dist p (φ.symm a) < ρ := mem_ball'.1 (hR₂' (hRR₂ ha))
  have qb : dist p (φ.symm b) < ρ := mem_ball'.1 (hR₂' (hRR₂ hb))
  have hD2 : D < 2 * ρ := by
    have := dist_triangle_left (φ.symm a) (φ.symm b) p
    linarith
  have hD1 : D ≤ 1 := by linarith
  have ha0 := hg.nonneg a u
  -- along the segment
  have up : D ^ 2 ≤ g a u u + K₀ * n ^ 3 := by
    have hcd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + t • u) u t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const u).const_add a
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, a + t • u ∈ ball x₀ R := fun t ht => by
      have h1 := (convex_ball x₀ R) ha hb (sub_nonneg.2 ht.2) ht.1 (by ring)
      convert h1 using 1; rw [hu]; module
    have h1 := energy _ _ 1 one_pos continuous_const hcd hin
    simp only [zero_smul, add_zero, one_smul, one_mul, show a + u = b by rw [hu]; abel] at h1
    refine h1.trans ?_
    have h2 : ∫ t in (0 : ℝ)..1, g (a + t • u) u u ≤ ∫ _ in (0 : ℝ)..1, (g a u u + K₀ * n ^ 3) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ (by simp) fun t ht => ?_
      · exact (((B.continuousOn.comp (by fun_prop) fun t ht => hRR₁ (hin t ht)).clm_apply
          continuousOn_const).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
      · have h3 : ‖g (a + t • u) - g a‖ ≤ K₀ * n := (B.lipschitz _ (hRR₁ (hin t ht)) _ (hRR₁ ha)).trans (by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          gcongr
          exact mul_le_of_le_one_left hn0 ht.2)
        have h4 := (abs_le.1 (abs_apply_le_of_le h3 (le_refl ‖u‖) (le_refl ‖u‖))).2
        simp only [sub_apply] at h4
        linarith
    simpa using h2
  have hDn : D ≤ 2 * K₀ * n := by
    have h1 := (abs_le.1 (abs_apply_le_of_le (b1 a (hRR₁ ha)) (le_refl ‖u‖) (le_refl ‖u‖))).2
    have h2 : K₀ * n ^ 3 ≤ K₀ * n ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hn0 hn1 (by norm_num)) hK0
    have h3 : K₀ * n ^ 2 ≤ K₀ ^ 2 * n ^ 2 := by gcongr; nlinarith
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    linarith [mul_nonneg (sq_nonneg K₀) (sq_nonneg n)]
  -- along any other curve
  have low : √(g a u u) ≤ (1 + K₀ ^ 3 * D) * D := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), √(g a u u) ≤ (1 + K₀ ^ 3 * (D + η)) * (D + η) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with η hη hη'
      have hη : 0 < η := hη
      have hη' : η < ρ := hη'
      obtain ⟨c, hc, hcU, h0, h1, hL⟩ := hg.exists_curve (x := φ.symm a) (y := φ.symm b) (r := r) hη hT
        (fun z hz => hr' hz) (by change dist p (φ.symm a) + D + η < r; linarith)
      have h2 := B.sqrt_le_length hc hcU hL
      rwa [h0, h1, φ.right_inv (hT (hRR₁ ha)), φ.right_inv (hT (hRR₁ hb))] at h2
    have h2 : Tendsto (fun η : ℝ => (1 + K₀ ^ 3 * (D + η)) * (D + η)) (𝓝[>] 0)
        (𝓝 ((1 + K₀ ^ 3 * (D + 0)) * (D + 0))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    simpa using ge_of_tendsto h2 h1
  have low' : g a u u ≤ D ^ 2 + 3 * K₀ ^ 6 * D ^ 3 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) low 2
    rw [Real.sq_sqrt ha0] at h1
    have h2 : K₀ ^ 6 * D ^ 4 ≤ K₀ ^ 6 * D ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hD0 hD1 (by norm_num)) (by positivity)
    have h3 : K₀ ^ 3 * D ^ 3 ≤ K₀ ^ 6 * D ^ 3 := by gcongr; norm_num
    linarith
  have h1 : K₀ ^ 6 * D ^ 3 ≤ K₀ ^ 6 * (2 * K₀ * n) ^ 3 := by gcongr
  have h2 : K₀ * n ^ 3 ≤ K * n ^ 3 := by gcongr
  refine abs_le.2 ⟨?_, by linarith⟩
  simp only [K]; linarith

/-- The distance close to `q` comes from the forms in the chart, as in `LocalMetric`. -/
theorem IsForm.exists_localMetric {q : X} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsForm q g) :
    ∃ g' R K, 0 < R ∧ ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧
      LocalMetric (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) g g'
        (extChartAt 𝓘(ℝ, E) q q) R K :=
  hg.exists_localMetric_at (mem_extChartAt_source q)

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace E X] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A shortest path from `x` to a point `y` between `x` and `z` can be continued to `z`. -/
theorem ShortestPaths.exists_extension (hS : ShortestPaths X) {x y z : X} (h : dist x z = dist x y + dist y z)
    {σ₁ : ℝ → X} (h0 : σ₁ 0 = x) (h1 : σ₁ (dist x y) = y)
    (hσ₁ : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (σ₁ s) (σ₁ t) = |t - s|) :
    ∃ σ : ℝ → X, σ 0 = x ∧ σ (dist x z) = z ∧ EqOn σ σ₁ (Icc 0 (dist x y)) ∧
      ∀ s ∈ Icc 0 (dist x z), ∀ t ∈ Icc 0 (dist x z), dist (σ s) (σ t) = |t - s| := by
  obtain ⟨σ₂, k0, k1, hσ₂⟩ := hS y z
  set a := dist x y
  set b := dist y z
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  let σ (t : ℝ) : X := if t ≤ a then σ₁ t else σ₂ (t - a)
  have e1 : ∀ t, t ≤ a → σ t = σ₁ t := fun t ht => ite_eq_left ht
  have e2 : ∀ t, a ≤ t → σ t = σ₂ (t - a) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [e1 _ le_rfl, h1, sub_self, k0]
    · exact ite_eq_right ht.not_ge
  have hz : σ (dist x z) = z := by rw [e2 _ (by linarith), h, add_sub_cancel_left, k1]
  have key : ∀ s ∈ Icc 0 (dist x z), ∀ t ∈ Icc 0 (dist x z), s ≤ t → dist (σ s) (σ t) = t - s := by
    intro s hs t ht hst
    rcases le_total t a with h2 | h2
    · rw [e1 s (hst.trans h2), e1 t h2, hσ₁ s ⟨hs.1, hst.trans h2⟩ t ⟨ht.1, h2⟩, abs_of_nonneg (sub_nonneg.2 hst)]
    rcases le_total a s with h3 | h3
    · rw [e2 s h3, e2 t h2, hσ₂ _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩,
        sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.2 hst)]
    · have d1 : dist x (σ s) = s := by
        rw [e1 s h3, ← h0, hσ₁ 0 ⟨le_rfl, ha⟩ s ⟨hs.1, h3⟩, sub_zero, abs_of_nonneg hs.1]
      have d2 : dist (σ s) y = a - s := by
        rw [e1 s h3]; conv_lhs => rw [← h1]
        rw [hσ₁ s ⟨hs.1, h3⟩ a ⟨ha, le_rfl⟩, abs_of_nonneg (sub_nonneg.2 h3)]
      have mt : t - a ∈ Icc 0 b := ⟨by linarith, by linarith [ht.2]⟩
      have d3 : dist y (σ t) = t - a := by
        rw [e2 t h2, ← k0, hσ₂ 0 ⟨le_rfl, hb⟩ _ mt, sub_zero, abs_of_nonneg mt.1]
      have d4 : dist (σ t) z = b - (t - a) := by
        rw [e2 t h2]; conv_lhs => rw [← k1]
        rw [hσ₂ _ mt b ⟨hb, le_rfl⟩, abs_of_nonneg (sub_nonneg.2 mt.2)]
      have t1 := dist_triangle (σ s) y (σ t)
      have t2 := dist_triangle4 x (σ s) (σ t) z
      linarith
  refine ⟨σ, (e1 0 ha).trans h0, hz, fun t ht => e1 t ht.2, fun s hs t ht => ?_⟩
  rcases le_total s t with h2 | h2
  · rw [key s hs t ht h2, abs_of_nonneg (sub_nonneg.2 h2)]
  · rw [dist_comm, key t ht s hs h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- Two short shortest paths close to `q` with the same start, and with the same end or a common beginning, are
equal. -/
theorem exists_eqOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
    [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] (q : X) : ∃ r > 0, ∀ (σ σ₁ : ℝ → X) (ℓ : ℝ), 0 < ℓ → ℓ < 2 * r → σ 0 ∈ ball q r →
      (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, dist (σ s) (σ t) = |t - s|) →
      (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, dist (σ₁ s) (σ₁ t) = |t - s|) → σ 0 = σ₁ 0 →
      (σ ℓ = σ₁ ℓ ∨ ∃ a > 0, EqOn σ σ₁ (Icc 0 a)) → EqOn σ σ₁ (Icc 0 ℓ) := by
  obtain ⟨g, hg⟩ := exists_isForm (E := E) q
  obtain ⟨g', R, K, hR, hT, H⟩ := hg.exists_localMetric
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set φ := extChartAt 𝓘(ℝ, E) q
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q)
    ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) q).preimage_mem_nhds (ball_mem_nhds (φ q) hR)))
  have hK : 0 < 10 * K ^ 4 := by have := H.one_le; positivity
  refine ⟨min (r / 3) (1 / (10 * K ^ 4) / 2), by positivity, fun σ σ₁ ℓ hℓ hℓr hσ0 hσ hσ₁ h0 h => ?_⟩
  set r₀ := min (r / 3) (1 / (10 * K ^ 4) / 2)
  have hr1 : r₀ ≤ r / 3 := min_le_left _ _
  have hr2 : r₀ ≤ 1 / (10 * K ^ 4) / 2 := min_le_right _ _
  have hℓK : 10 * K ^ 4 * ℓ ≤ 1 := by
    have : ℓ ≤ 1 / (10 * K ^ 4) := by linarith
    rwa [le_div_iff₀ hK, mul_comm] at this
  -- the paths stay in the chart
  have key : ∀ {σ : ℝ → X}, σ 0 ∈ ball q r₀ → (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, dist (σ s) (σ t) = |t - s|) →
      (∀ t ∈ Icc 0 ℓ, σ t ∈ φ.source) ∧
      IsShortest (fun a b => dist (φ.symm a) (φ.symm b)) (φ q) R (φ ∘ σ) ℓ := by
    intro σ hσ0 hσ
    have hin : ∀ t ∈ Icc 0 ℓ, σ t ∈ ball q r := fun t ht => by
      have h1 := dist_triangle q (σ 0) (σ t)
      rw [hσ 0 ⟨le_rfl, hℓ.le⟩ t ht, sub_zero, abs_of_nonneg ht.1] at h1
      rw [mem_ball']; linarith [mem_ball'.1 hσ0, ht.2]
    refine ⟨fun t ht => (hr' (hin t ht)).1, hℓ, fun t ht => (hr' (hin t ht)).2, fun s hs t ht hst => ?_⟩
    simp only [Function.comp_apply]
    rw [φ.left_inv (hr' (hin s hs)).1, φ.left_inv (hr' (hin t ht)).1, hσ s hs t ht, abs_of_nonneg (sub_nonneg.2 hst)]
  obtain ⟨m1, s1⟩ := key hσ0 hσ
  obtain ⟨m2, s2⟩ := key (h0 ▸ hσ0) hσ₁
  have h1 := H.eqOn s1 s2 hℓK (congrArg φ h0) (h.imp (congrArg φ) fun ⟨a, ha, h⟩ => ⟨a, ha, fun t ht =>
    congrArg φ (h ht)⟩)
  exact fun t ht => φ.injOn (m1 t ht) (m2 t ht) (h1 ht)

theorem locallyNonBranching_of_riemannian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] (hS : ShortestPaths X) : LocallyNonBranching X := by
  intro q
  obtain ⟨r, hr, h⟩ := exists_eqOn E q
  refine ⟨r, hr, fun x hx y _ z hz z' _ hxy h1 h2 h3 => ?_⟩
  obtain ⟨σ₁, k0, k1, hσ₁⟩ := hS x y
  obtain ⟨σ, a0, a1, a2, a3⟩ := hS.exists_extension h1 k0 k1 hσ₁
  obtain ⟨σ', b0, b1, b2, b3⟩ := hS.exists_extension h2 k0 k1 hσ₁
  have e : dist x z' = dist x z := by rw [h1, h2, h3]
  rw [e] at b1 b3
  have hpos : 0 < dist x y := dist_pos.2 hxy
  have hℓ : 0 < dist x z := by linarith [dist_nonneg (x := y) (y := z)]
  have h4 := h σ σ' _ hℓ (by linarith [dist_triangle_right x z q, mem_ball.1 hx, mem_ball.1 hz]) (a0 ▸ hx) a3 b3
    (a0.trans b0.symm) (.inr ⟨_, hpos, fun t ht => (a2 ht).trans (b2 ht).symm⟩) ⟨hℓ.le, le_rfl⟩
  rwa [a1, b1] at h4

theorem locallyUniquePaths_of_riemannian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] (hS : ShortestPaths X) : LocallyUniquePaths X := by
  intro q
  obtain ⟨r, hr, h⟩ := exists_eqOn E q
  refine ⟨r, hr, fun x hx y hy z z' h1 h2 h3 => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [dist_self] at h1 h2
    have e1 : dist x z = 0 := by linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := x)]
    have e2 : dist x z' = 0 := h3.symm.trans e1
    exact (dist_eq_zero.1 e1).symm.trans (dist_eq_zero.1 e2)
  obtain ⟨σ₁, k0, k1, hσ₁⟩ := hS x z
  obtain ⟨σ₂, l0, l1, hσ₂⟩ := hS x z'
  obtain ⟨σ, a0, a1, a2, a3⟩ := hS.exists_extension h1.symm k0 k1 hσ₁
  obtain ⟨σ', b0, b1, b2, b3⟩ := hS.exists_extension h2.symm l0 l1 hσ₂
  have hz : dist x z ∈ Icc 0 (dist x y) := ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := y)]⟩
  have h4 := h σ σ' _ (dist_pos.2 hxy) (by linarith [dist_triangle_right x y q, mem_ball.1 hx, mem_ball.1 hy])
    (a0 ▸ hx) a3 b3 (a0.trans b0.symm) (.inl (a1.trans b1.symm)) hz
  rw [a2 ⟨dist_nonneg, le_rfl⟩, k1, h3, b2 ⟨dist_nonneg, le_rfl⟩, l1] at h4
  exact h4

theorem flatAt_of_riemannian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] {d : ℕ} (hd : Module.finrank ℝ E = d) (q : X) : FlatAt d q := by
  intro S hS δ hδ ρ hρ
  obtain ⟨g, hg⟩ := exists_isForm (E := E) q
  obtain ⟨g', R, K, hR, hT, H⟩ := hg.exists_localMetric
  set φ := extChartAt 𝓘(ℝ, E) q
  set x₀ := φ q
  have hK0 : 0 ≤ K := zero_le_one.trans H.one_le
  obtain ⟨A, hA⟩ := hg.frame x₀ (mem_extChartAt_target q) d hd
  obtain ⟨R₂, hR₂, hR₂'⟩ := Metric.mem_nhds_iff.1 ((continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) q).preimage_mem_nhds
    (by rw [extChartAt_to_inv]; exact ball_mem_nhds q hρ))
  obtain ⟨M, hM1, hM⟩ : ∃ M, 1 ≤ M ∧ ∀ u ∈ S, ‖A u‖ ≤ M := by
    obtain ⟨C, hC⟩ := (hS.image fun u => ‖A u‖).bddAbove
    exact ⟨max 1 C, le_max_left _ _, fun u hu => (hC (mem_image_of_mem _ hu)).trans (le_max_right _ _)⟩
  let C := 12 * K * M ^ 3 + 1
  have hC : 0 < C := by positivity
  let ε := min (ρ / 2) (min (R / (2 * M)) (min (R₂ / (2 * M)) (δ ^ 2 / C)))
  have hε : 0 < ε := by positivity
  have e1 : ε ≤ ρ / 2 := min_le_left _ _
  have e2 : ε ≤ R / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ R₂ / (2 * M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ δ ^ 2 / C := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at e2 e3 e4
  have hn : ∀ u ∈ S, ‖ε • A u‖ ≤ ε * M := fun u hu => by
    rw [norm_smul, Real.norm_of_nonneg hε.le]; gcongr; exact hM u hu
  have m1 : ∀ u ∈ S, x₀ + ε • A u ∈ ball x₀ R := fun u hu => by
    rw [mem_ball, dist_self_add_left]; linarith [hn u hu]
  have m2 : ∀ u ∈ S, x₀ + ε • A u ∈ ball x₀ R₂ := fun u hu => by
    rw [mem_ball, dist_self_add_left]; linarith [hn u hu]
  refine ⟨ε, hε, by linarith, fun u => φ.symm (x₀ + ε • A u), fun u hu => mem_ball'.1 (hR₂' (m2 u hu)),
    fun u hu v hv => ?_⟩
  have h1 := H.near _ (m1 u hu) _ (m1 v hv)
  set D := dist (φ.symm (x₀ + ε • A u)) (φ.symm (x₀ + ε • A v))
  set w := x₀ + ε • A v - (x₀ + ε • A u) with hw
  have hw' : w = ε • A (v - u) := by rw [hw, map_sub]; module
  have hwn : ‖w‖ ≤ 2 * (ε * M) := by
    rw [hw, add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans (by linarith [hn u hu, hn v hv])
  have h2 : g x₀ w w = (ε * dist u v) ^ 2 := by
    rw [hw', dist_comm, dist_eq_norm]
    simp only [map_smul, smul_apply, smul_eq_mul, hA]; ring
  have h3 : ‖g (x₀ + ε • A u) - g x₀‖ ≤ K * (ε * M) :=
    (H.norm_sub_le (m1 u hu) (mem_ball_self hR)).trans (by rw [add_sub_cancel_left]; gcongr; exact hn u hu)
  have h4 := abs_apply_le_of_le h3 hwn hwn
  simp only [sub_apply, h2] at h4
  have h5 : K * ‖w‖ ^ 3 ≤ K * (2 * (ε * M)) ^ 3 := by gcongr
  have h6 : |D ^ 2 - (ε * dist u v) ^ 2| ≤ C * ε * ε ^ 2 := by
    have : 0 ≤ ε ^ 3 := by positivity
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h4
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [C] <;> linarith
  have h7 : |D - ε * dist u v| ^ 2 ≤ |D ^ 2 - (ε * dist u v) ^ 2| := by
    have hD : 0 ≤ D := dist_nonneg
    have hE : 0 ≤ ε * dist u v := by positivity
    rw [sq_sub_sq, abs_mul, pow_two, mul_comm (|D + _|)]
    gcongr ?_ * ?_
    rw [abs_of_nonneg (add_nonneg hD hE)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  calc |D - ε * dist u v| ^ 2 ≤ C * ε * ε ^ 2 := h7.trans h6
    _ ≤ δ ^ 2 * ε ^ 2 := by gcongr; linarith
    _ = (δ * ε) ^ 2 := by ring

/-- `X` is a connected closed Riemannian manifold of dimension `d`. It is a smooth manifold without boundary, the inner
products of the tangent spaces depend smoothly on the point, and the distance is the infimum of the lengths of paths. -/
structure IsClosedRiemannian (d : ℕ) (X : Type) [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] : Prop where
  manifold : IsManifold (𝓡 d) ∞ X
  smooth : IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)
  distance : IsRiemannianManifold (𝓡 d) X
  compact : CompactSpace X
  connected : ConnectedSpace X

namespace IsClosedRiemannian

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (hX : IsClosedRiemannian d X)

include hX

theorem shortestPaths : ShortestPaths X :=
  have := hX.distance
  have := hX.compact
  shortestPaths_of_riemannian (EuclideanSpace ℝ (Fin d))

theorem locallyNonBranching : LocallyNonBranching X :=
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  locallyNonBranching_of_riemannian (EuclideanSpace ℝ (Fin d)) hX.shortestPaths

theorem locallyUniquePaths : LocallyUniquePaths X :=
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  locallyUniquePaths_of_riemannian (EuclideanSpace ℝ (Fin d)) hX.shortestPaths

theorem flatAt (p : X) : FlatAt d p :=
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  flatAt_of_riemannian (EuclideanSpace ℝ (Fin d)) finrank_euclideanSpace_fin p

theorem wide (hd : 2 ≤ d) : Wide X :=
  wide_of_chartedSpace hd hX.shortestPaths hX.locallyNonBranching

omit hX [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] in
theorem _root_.PhysicalMemory.nontrivial_of_chartedSpace (hd : 0 < d) [Nonempty X] : Nontrivial X := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let x : X := Classical.arbitrary X
  let c := chartAt (EuclideanSpace ℝ (Fin d)) x
  have h0 : c.target ∩ {c x}ᶜ ∈ 𝓝[≠] (c x) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds (mem_chart_target _ x))) self_mem_nhdsWithin
  obtain ⟨y, hy, hne⟩ := Filter.nonempty_of_mem h0
  refine ⟨x, c.symm y, fun h => hne ?_⟩
  have h1 := congrArg c h
  rw [c.right_inv hy] at h1
  exact h1.symm

end IsClosedRiemannian

end PhysicalMemory
