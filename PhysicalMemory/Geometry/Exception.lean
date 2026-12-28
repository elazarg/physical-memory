module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PhysicalMemory.Geometry.CapCurvature
public import PhysicalMemory.Geometry.RoundMetric

/-!
# The round sphere is an exception

Every closed manifold of dimension at least two has a metric of variable curvature for which all finite orders over the
round sphere occur, and other ones. This is the first part of Theorem 1.3 of the geometry paper. The metrics close to
the round one are in `PhysicalMemory/Geometry/ThickMetric.lean`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Bundle ContDiff

section Factor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square of the conformal factor of the metric. -/
noncomputable def factor (s : ℝ) (y : E) : ℝ :=
  rho y ^ 2 + s ^ 2 * Real.smoothTransition ((‖y‖ ^ 2 - 9 / 4) / (7 / 4))

theorem contDiff_factor (s : ℝ) : ContDiff ℝ ∞ (factor s : E → ℝ) := by
  have h1 : ContDiff ℝ ∞ (rho : E → ℝ) := by
    unfold rho
    exact contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun y => by positivity
  exact (h1.pow 2).add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))

omit [InnerProductSpace ℝ E] in
theorem rho_sq_le_factor (s : ℝ) (y : E) : rho y ^ 2 ≤ factor s y :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg s) (Real.smoothTransition.nonneg _))

omit [InnerProductSpace ℝ E] in
theorem factor_pos (s : ℝ) (y : E) : 0 < factor s y := (pow_pos (rho_pos y) 2).trans_le (rho_sq_le_factor s y)

omit [InnerProductSpace ℝ E] in
theorem factor_of_lt (s : ℝ) {y : E} (hy : ‖y‖ < 3 / 2) : factor s y = rho y ^ 2 := by
  rw [factor, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
  have := pow_le_pow_left₀ (norm_nonneg y) hy.le 2
  linarith

omit [InnerProductSpace ℝ E] in
theorem le_factor (s : ℝ) {y : E} (hy : 2 ≤ ‖y‖) : s ^ 2 ≤ factor s y := by
  rw [factor, Real.smoothTransition.one_of_one_le, mul_one]
  · exact le_add_of_nonneg_left (sq_nonneg _)
  have := pow_le_pow_left₀ zero_le_two hy 2
  rw [le_div_iff₀ (by norm_num)]; linarith

end Factor

section Manifold

variable {d : ℕ}

theorem coord_chartDeriv {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
    (q : X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (extChartAt (𝓡 d) q).target) (v : EuclideanSpace ℝ (Fin d)) :
    coord q ((extChartAt (𝓡 d) q).symm x) (chartDeriv q x v) = v := by
  let F := EuclideanSpace ℝ (Fin d)
  have hp : (extChartAt (𝓡 d) q).symm x ∈ (chartAt F q).source := by
    have := (extChartAt (𝓡 d) q).map_target hx
    rwa [extChartAt_source] at this
  let f (z : F) : F →L[ℝ] F := mfderivWithin (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) q).symm (range (𝓡 d)) z
  have h1 : (chartDeriv q x : F →L[ℝ] F) = f x := by
    change mfderivWithin (𝓡 d) (𝓡 d) _ _ _ = mfderivWithin (𝓡 d) (𝓡 d) _ _ _
    rw [mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target q).mem_nhds hx), mfderivWithin_of_mem_nhds (by simp)]
  have h2 : f ((extChartAt (𝓡 d) q) ((extChartAt (𝓡 d) q).symm x)) = f x :=
    congrArg f ((extChartAt (𝓡 d) q).right_inv hx)
  have h3 := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := 𝓡 d) hp
  have h4 := (trivializationAt F (fun x : X => TangentSpace (𝓡 d) x) q).continuousLinearMapAt_symmL (R := ℝ)
    (b := (extChartAt (𝓡 d) q).symm x) (by simpa using hp) v
  refine Eq.trans ?_ h4
  exact congrArg (coord q _) (congrArg (fun T : F →L[ℝ] F => T v) ((h1.trans h2.symm).trans h3.symm))

/-- A metric with the factor above in the chart at `q` has a round cap. -/
theorem roundCap_of_factor {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (hX : IsClosedRiemannian d X) (q : X)
    {l s : ℝ} (hl : 0 < l) (hball : ball (extChartAt (𝓡 d) q q) (4 / l) ⊆ (extChartAt (𝓡 d) q).target)
    (hform : ∀ x ∈ (extChartAt (𝓡 d) q).source, ‖l • (extChartAt (𝓡 d) q x - extChartAt (𝓡 d) q q)‖ ≤ 3 →
      ∀ v w : TangentSpace (𝓡 d) x, inner ℝ v w =
        l ^ 2 * factor s (l • (extChartAt (𝓡 d) q x - extChartAt (𝓡 d) q q)) * inner ℝ (coord q x v) (coord q x w)) :
    RoundCap X s (fun x => l • (extChartAt (𝓡 d) q x - extChartAt (𝓡 d) q q))
      (fun y => (extChartAt (𝓡 d) q).symm (extChartAt (𝓡 d) q q + l⁻¹ • y)) (fun y => √(factor s y)) := by
  have := hX.smooth
  have := hX.distance
  have := hX.compact
  let F := EuclideanSpace ℝ (Fin d)
  set φ := extChartAt (𝓡 d) q
  set x₀ := φ q
  let T (y : F) : F := x₀ + l⁻¹ • y
  have hT : ∀ y ∈ ball (0 : F) 4, T y ∈ φ.target := fun y hy => hball (by
    rw [mem_ball_zero_iff] at hy
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_eq_div]
    gcongr)
  have hT' : ∀ y, l • (T y - x₀) = y := fun y => by
    simp only [T]; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  have h34 : ball (0 : F) 3 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have hTc : Continuous T := by fun_prop
  have left : ∀ y ∈ ball (0 : F) 4, l • (φ (φ.symm (T y)) - x₀) = y := fun y hy => by
    rw [φ.right_inv (hT y hy), hT']
  have hsrc : ∀ y ∈ ball (0 : F) 4, φ.symm (T y) ∈ φ.source := fun y hy => φ.map_target (hT y hy)
  refine ⟨hX.shortestPaths, fun y hy => left y (h34 hy), fun y hy => ?_, fun y hy => ?_, ?_, fun y hy κ hκ => ?_,
    fun y hy => ?_, fun y => ?_, fun y hy => ?_⟩
  · filter_upwards [extChartAt_source_mem_nhds' (I := 𝓡 d) (hsrc y (h34 hy))] with x hx
    rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_sub_cancel, φ.left_inv hx]
  · exact ((continuousAt_extChartAt' (hsrc y (h34 hy))).sub continuousAt_const).const_smul l
  · refine ((isCompact_closedBall (0 : F) (5 / 2)).image_of_continuousOn ?_).isClosed
    exact (continuousOn_extChartAt_symm q).comp hTc.continuousOn fun y hy =>
      hT y (closedBall_subset_ball (by norm_num) hy)
  · obtain ⟨G, hG⟩ := exists_isForm (E := F) q
    obtain ⟨g', R, K, hR, -, H⟩ := hG.exists_localMetric_at (hsrc y (h34 hy))
    rw [φ.right_inv (hT y (h34 hy))] at H
    have hval : ∀ v, G (T y) v v = l ^ 2 * factor s y * ‖v‖ ^ 2 := fun v => by
      have h1 := hform (φ.symm (T y)) (hsrc y (h34 hy))
        (by rw [left y (h34 hy)]; exact (mem_ball_zero_iff.1 hy).le) (chartDeriv q (T y) v) (chartDeriv q (T y) v)
      rw [left y (h34 hy), coord_chartDeriv q (hT y (h34 hy))] at h1
      exact (hG.eq_inner _ _ _).trans (h1.trans (by rw [real_inner_self_eq_norm_sq]))
    refine eventually_near (n := fun a => ‖a - y‖) (D := fun a => dist (φ.symm (T y)) (φ.symm (T a)))
      (C := K * l⁻¹ ^ 3) ?_ (fun _ => norm_nonneg _) (fun _ => dist_nonneg) (Real.sqrt_pos.2 (factor_pos s y)) ?_ hκ
    · exact (by fun_prop : Continuous fun a : F => ‖a - y‖).tendsto' y 0 (by simp)
    · filter_upwards [hTc.continuousAt.eventually_mem (ball_mem_nhds (T y) hR)] with a ha
      have h1 := H.near (T y) (mem_ball_self hR) (T a) ha
      have h2 : T a - T y = l⁻¹ • (a - y) := by simp only [T]; module
      rw [hval, h2, norm_smul, norm_inv, Real.norm_of_nonneg hl.le] at h1
      convert h1 using 1
      · rw [mul_pow, Real.sq_sqrt (factor_pos s y).le]
        congr 2; field_simp
      · ring
  · rw [factor_of_lt s hy, Real.sqrt_sq (rho_pos y).le]
  · exact Real.le_sqrt_of_sq_le (rho_sq_le_factor s y)
  · exact Real.le_sqrt_of_sq_le (le_factor s hy)

/-- Every closed manifold has a metric with a round cap behind a collar of any given length. -/
theorem exists_roundCap {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] [CompactSpace X] [T3Space X] [ConnectedSpace X] (s : ℝ) :
    ∃ g : SmoothMetric d X,
      letI : MetricSpace X := metricSpaceOf g
      ∃ Y Z m, RoundCap (E := EuclideanSpace ℝ (Fin d)) X s Y Z m := by
  let F := EuclideanSpace ℝ (Fin d)
  obtain ⟨q⟩ : Nonempty X := inferInstance
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 ((isOpen_extChartAt_target (I := 𝓡 d) q).mem_nhds
    (mem_extChartAt_target q))
  let l := 4 / R
  have hl : 0 < l := by positivity
  have hlR : 4 / l = R := by simp only [l]; field_simp
  let Y (x : X) : F := l • (extChartAt (𝓡 d) q x - extChartAt (𝓡 d) q q)
  let K : Set X := (fun y : F => (extChartAt (𝓡 d) q).symm (extChartAt (𝓡 d) q q + l⁻¹ • y)) '' closedBall 0 3
  have hin : ∀ y ∈ closedBall (0 : F) 3, extChartAt (𝓡 d) q q + l⁻¹ • y ∈ (extChartAt (𝓡 d) q).target :=
    fun y hy => hball (by
      rw [mem_closedBall_zero_iff] at hy
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_eq_div,
        ← hlR]
      gcongr; linarith)
  have hK : IsClosed K := ((isCompact_closedBall (0 : F) 3).image_of_continuousOn
    ((continuousOn_extChartAt_symm q).comp (by fun_prop) hin)).isClosed
  have hKq : K ⊆ (chartAt F q).source := by
    rintro _ ⟨y, hy, rfl⟩
    have := (extChartAt (𝓡 d) q).map_target (hin y hy)
    rwa [extChartAt_source] at this
  have hc : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => l ^ 2 * factor s (Y x)) (chartAt F q).source := by
    have h1 : ContDiff ℝ ∞ fun z : F => l ^ 2 * factor s (l • (z - extChartAt (𝓡 d) q q)) :=
      contDiff_const.mul ((contDiff_factor s).comp ((contDiff_id.sub contDiff_const).const_smul l))
    exact h1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := 𝓡 d) (n := ∞) (x := q))
  obtain ⟨g, hg⟩ := exists_metric_of_factor (d := d) q hc (fun x => mul_pos (pow_pos hl 2) (factor_pos s _)) hK hKq
  refine ⟨g, ?_⟩
  let : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
  let : MetricSpace X := metricSpaceOf g
  refine ⟨_, _, _, roundCap_of_factor (isClosedRiemannian_of_metric g) q hl (by rw [hlR]; exact hball)
    fun x hx h3 v w => hg x ⟨Y x, mem_closedBall_zero_iff.2 h3, ?_⟩ v w⟩
  simp only [Y]
  rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul, add_sub_cancel, (extChartAt (𝓡 d) q).left_inv hx]

end Manifold

theorem RoundCap.not_hasConstantCurvature {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 2))) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x)]
    (hX : IsClosedRiemannian (d + 2) X) {s : ℝ} {Y : X → EuclideanSpace ℝ (Fin (d + 2))}
    {Z : EuclideanSpace ℝ (Fin (d + 2)) → X} {m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (H : RoundCap X s Y Z m)
    (hs : 2 * Real.pi < s) (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2))) (k : ℝ) :
    ¬ HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2))) X k := fun h => by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  obtain ⟨r, hr, hlaw⟩ := exists_lawOfCosines (EuclideanSpace ℝ (Fin (d + 2))) (X := X) (k := k) fun q => by
    obtain ⟨C, hC⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 2))) q
    exact ⟨C, hC, h q (mem_univ q) C.g hC.eq_inner⟩
  obtain ⟨r', e, C⟩ := hlaw.exists_constantSpace (d := d + 1) (by omega) hX hr
  exact H.not_constantSpace hs j (by omega) C

theorem exists_plane {d : ℕ} : Nonempty (ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2))) := by
  let a : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
  let b : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 1 1
  refine ⟨⟨{ toFun := fun z => z.re • a + z.im • b, map_add' := fun z w => ?_, map_smul' := fun c z => ?_ },
    fun z => ?_⟩⟩
  · simp only [Complex.add_re, Complex.add_im]; module
  · simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]; module
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖z.re • a + z.im • b‖ ^ 2 = _
    have h1 : inner ℝ a b = 0 := by simp [a, b, EuclideanSpace.inner_single_left]
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h1, norm_smul, norm_smul, Complex.sq_norm,
      Complex.normSq_apply]
    simp [a, b]; ring

/-- The first part of Theorem 1.3 of the geometry paper: every closed manifold of dimension at least two has a metric of
variable curvature for which all finite orders over the round sphere occur, and other ones. -/
theorem exists_ordersSubset_unitSphere {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 2))) X] [IsManifold (𝓡 (d + 2)) ∞ X] [CompactSpace X] [T3Space X]
    [ConnectedSpace X] :
    ∃ g : SmoothMetric (d + 2) X,
      letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x) := ⟨g.toRiemannianMetric⟩
      letI : MetricSpace X := metricSpaceOf g
      (¬ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2))) X k) ∧
        OrdersSubset (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) X ∧
        ¬ OrdersSubset X (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) := by
  obtain ⟨j⟩ := exists_plane (d := d)
  let F := EuclideanSpace ℝ (Fin (d + 2))
  let V := EuclideanSpace ℝ (Fin (d + 3))
  have hS : Similar (UnitSphere V) (UnitSphere (WithLp 2 (F × ℝ))) :=
    UnitSphere.similar (by
      rw [(WithLp.linearEquiv 2 ℝ (F × ℝ)).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, Module.finrank_self])
  have hs : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  obtain ⟨g, Y, Z, m, H⟩ := exists_roundCap (d := d + 2) (X := X) 7
  let : RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x) := ⟨g.toRiemannianMetric⟩
  let : MetricSpace X := metricSpaceOf g
  have hX : IsClosedRiemannian (d + 2) X := isClosedRiemannian_of_metric g
  have i : OrdersSubset (UnitSphere V) X := fun E _ r _ h => H.ordersSubset hs.le j E r (hS.ordersSubset E r h)
  refine ⟨g, fun ⟨k, hk⟩ => H.not_hasConstantCurvature hX hs j k hk, i, fun i' => ?_⟩
  -- the collar is longer than the distance of two points of the cap with two shortest paths
  obtain ⟨p, w, h, hpw⟩ := H.exists_twoPaths hs.le j
  obtain ⟨u, v, huv⟩ := H.exists_far (by norm_num)
  exact h.not_similar_of_far (by linarith : dist p w < dist u v) V (hX.similar_unitSphere i i')

end PhysicalMemory
