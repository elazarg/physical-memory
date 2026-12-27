module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PhysicalMemory.Geometry.CapCurvature
public import PhysicalMemory.Geometry.Existence
public import PhysicalMemory.Geometry.Main

/-!
# The round sphere is an exception

Every closed manifold of dimension at least two has a metric of variable curvature for which all finite orders over the
round sphere occur, and other ones. This is the first part of Theorem 1.3 of the geometry paper. The metrics close to
the round one are not treated.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Bundle ContDiff

/-- Two quantities are almost equal if their squares differ by a term of third order. -/
theorem eventually_near {A : Type} {l : Filter A} {n D : A → ℝ} (hn : Tendsto n l (𝓝 0)) (hn0 : ∀ a, 0 ≤ n a)
    (hD : ∀ a, 0 ≤ D a) {m C : ℝ} (hm : 0 < m) (h : ∀ᶠ a in l, |D a ^ 2 - (m * n a) ^ 2| ≤ C * n a ^ 3) {κ : ℝ}
    (hκ : 1 < κ) : ∀ᶠ a in l, m * n a ≤ κ * D a ∧ D a ≤ κ * (m * n a) := by
  have hκ0 : 0 < κ := by linarith
  have k1 : 1 < κ ^ 2 := one_lt_pow₀ hκ two_ne_zero
  have t : Tendsto (fun a => C * n a) l (𝓝 0) := by simpa using hn.const_mul C
  have h1 : ∀ᶠ a in l, C * n a < (1 - 1 / κ ^ 2) * m ^ 2 := t.eventually (gt_mem_nhds (by
    have : 1 / κ ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact k1
    have : 0 < 1 - 1 / κ ^ 2 := by linarith
    positivity))
  have h2 : ∀ᶠ a in l, C * n a < (κ ^ 2 - 1) * m ^ 2 := t.eventually (gt_mem_nhds (by
    have : 0 < κ ^ 2 - 1 := by linarith
    positivity))
  filter_upwards [h, h1, h2] with a h h1 h2
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have s0 := sq_nonneg (n a)
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hκ0.le (hD a)) |>.2
    have h5 : C * n a ^ 3 ≤ (1 - 1 / κ ^ 2) * m ^ 2 * n a ^ 2 := by
      calc _ = C * n a * n a ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h6 : (m * n a) ^ 2 / κ ^ 2 ≤ D a ^ 2 := by
      have : (m * n a) ^ 2 / κ ^ 2 = (m * n a) ^ 2 - (1 - 1 / κ ^ 2) * m ^ 2 * n a ^ 2 := by ring
      linarith
    rw [div_le_iff₀ (by positivity)] at h6
    linarith [mul_pow κ (D a) 2]
  · refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hκ0.le (mul_nonneg hm.le (hn0 a))) |>.2
    have h5 : C * n a ^ 3 ≤ (κ ^ 2 - 1) * m ^ 2 * n a ^ 2 := by
      calc _ = C * n a * n a ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc D a ^ 2 ≤ (m * n a) ^ 2 + (κ ^ 2 - 1) * m ^ 2 * n a ^ 2 := by linarith
      _ = _ := by ring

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

/-- All sectional curvatures are equal to `k`: in every chart, and at every point of it, the curvature tensor is that of
the constant curvature `k`. -/
def IsConstantCurvature (d : ℕ) (X : Type) [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (k : ℝ) : Prop :=
  ∀ (q : X) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
    (∀ x v w, g x v w = inner ℝ (chartDeriv q x v) (chartDeriv q x w)) →
      ∀ x ∈ (extChartAt (𝓡 d) q).target, CurvatureAt g x k

theorem RoundCap.not_isConstantCurvature {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 2))) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x)]
    (hX : IsClosedRiemannian (d + 2) X) {s : ℝ} {Y : X → EuclideanSpace ℝ (Fin (d + 2))}
    {Z : EuclideanSpace ℝ (Fin (d + 2)) → X} {m : EuclideanSpace ℝ (Fin (d + 2)) → ℝ} (H : RoundCap X s Y Z m)
    (hs : 2 * Real.pi < s) (j : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2))) (k : ℝ) :
    ¬ IsConstantCurvature (d + 2) X k := fun h => by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  obtain ⟨r, hr, hlaw⟩ := exists_lawOfCosines (EuclideanSpace ℝ (Fin (d + 2))) (X := X) (k := k) fun q => by
    obtain ⟨C, hC⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 2))) q
    exact ⟨C, hC, Filter.eventually_of_mem ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
      fun x hx => h q C.g hC.eq_inner x hx⟩
  obtain ⟨r', e, C⟩ := hlaw.exists_constantSpace (d := d + 1) (by omega) hX hr
  exact H.not_constantSpace hs j (by omega) C

/-- In a compact space with locally unique shortest paths, points joined by two of them are not close. -/
theorem LocallyUniquePaths.exists_le {X : Type} [MetricSpace X] [CompactSpace X] (h : LocallyUniquePaths X) :
    ∃ r > 0, ∀ x w : X, TwoPaths x w → r ≤ dist x w := by
  choose r hr hu using h
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) isCompact_univ
    (c := fun q => ball q (r q)) (fun q => isOpen_ball) fun q _ => mem_iUnion.2 ⟨q, mem_ball_self (hr q)⟩
  refine ⟨δ, hδ, fun x w ⟨z, z', hne, h1, h2, h3⟩ => ?_⟩
  by_contra! hlt
  obtain ⟨q, hq⟩ := hL x (mem_univ x)
  exact hne (hu q x (hq (mem_ball_self hδ)) w (hq (mem_ball'.2 hlt)) z z' h2 h3 h1)

/-- A similarity between two of the spaces bounds the length of the collar. -/
theorem RoundCap.le_of_similar {E X₀ X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [MetricSpace X₀] [MetricSpace X] {s : ℝ} {Y : X → E} {Z : E → X} {m : E → ℝ} (H : RoundCap X s Y Z m)
    (hs : 2 * Real.pi ≤ s) (j : ℂ →ₗᵢ[ℝ] E) (h : Similar X₀ X) {r D : ℝ} (hr : 0 < r)
    (h1 : ∀ x w : X₀, TwoPaths x w → r ≤ dist x w) (h2 : ∀ x w : X₀, dist x w ≤ D) :
    s ≤ 2 * (Real.pi / r * D) := by
  obtain ⟨k, hk, f, hf⟩ := h
  have hf' : ∀ x y, dist x y = k * dist (f.symm x) (f.symm y) := fun x y => by rw [← hf]; simp
  obtain ⟨x, w, ⟨z, z', hne, e1, e2, e3⟩, hd⟩ := H.exists_twoPaths hs j
  have h3 : TwoPaths (f.symm x) (f.symm w) := by
    refine ⟨f.symm z, f.symm z', fun h => hne (f.symm.injective h), ?_, ?_, ?_⟩ <;>
      refine mul_left_cancel₀ hk.ne' ?_
    · rw [← hf', ← hf', e1]
    · rw [mul_add, ← hf', ← hf', ← hf', e2]
    · rw [mul_add, ← hf', ← hf', ← hf', e3]
  have h4 := h1 _ _ h3
  rw [hf'] at hd
  have h5 : k ≤ Real.pi / r := by
    rw [le_div_iff₀ hr, ← hd]; gcongr
  obtain ⟨a, b, hab⟩ := H.exists_far (by linarith [Real.pi_pos])
  rw [hf'] at hab
  have h6 : k * dist (f.symm a) (f.symm b) ≤ Real.pi / r * D :=
    mul_le_mul h5 (h2 _ _) dist_nonneg (by positivity)
  linarith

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
      (∀ k, ¬ IsConstantCurvature (d + 2) X k) ∧ OrdersSubset (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) X ∧
        ¬ OrdersSubset X (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) := by
  obtain ⟨j⟩ := exists_plane (d := d)
  let F := EuclideanSpace ℝ (Fin (d + 2))
  let V := EuclideanSpace ℝ (Fin (d + 3))
  have hS : Similar (UnitSphere V) (UnitSphere (WithLp 2 (F × ℝ))) :=
    UnitSphere.similar (by
      rw [(WithLp.linearEquiv 2 ℝ (F × ℝ)).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, Module.finrank_self])
  have hpi := Real.pi_pos
  by_contra hcon
  -- otherwise all the metrics with a round cap have the orders of the sphere
  have key : ∀ s, 2 * Real.pi < s → ∃ g : SmoothMetric (d + 2) X,
      (@OrdersSubset (UnitSphere V) X _ (metricSpaceOf g) ∧ @OrdersSubset X (UnitSphere V) (metricSpaceOf g) _) ∧
      ∃ Y Z m, @RoundCap F _ X (metricSpaceOf g) s Y Z m := fun s hs => by
    obtain ⟨g, Y, Z, m, H⟩ := exists_roundCap (d := d + 2) (X := X) s
    have i : @OrdersSubset (UnitSphere V) X _ (metricSpaceOf g) := fun E _ r _ h =>
      @RoundCap.ordersSubset _ _ _ X (metricSpaceOf g) _ _ _ _ H hs.le j E _ r _ (hS.ordersSubset E r h)
    refine ⟨g, ⟨i, ?_⟩, Y, Z, m, H⟩
    by_contra h
    exact hcon ⟨g, fun k => @RoundCap.not_isConstantCurvature d X (metricSpaceOf g) _ ⟨g.toRiemannianMetric⟩
      (isClosedRiemannian_of_metric g) _ _ _ _ H hs j k, i, h⟩
  obtain ⟨g₀, ⟨i₀, i₀'⟩, -⟩ := key (2 * Real.pi + 1) (by linarith)
  have c₀ := isClosedRiemannian_of_metric g₀
  obtain ⟨r, hr, h1⟩ := @LocallyUniquePaths.exists_le X (metricSpaceOf g₀) inferInstance
    (@IsClosedRiemannian.locallyUniquePaths _ X (metricSpaceOf g₀) _ ⟨g₀.toRiemannianMetric⟩ c₀)
  obtain ⟨D, hD⟩ : ∃ D, ∀ x w : X, @dist X (metricSpaceOf g₀).toDist x w ≤ D := by
    let := metricSpaceOf g₀
    exact ⟨_, fun x w => dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ w)⟩
  let s := max (2 * Real.pi) (2 * (Real.pi / r * D)) + 1
  have hs : 2 * Real.pi < s := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨g, ⟨i, i'⟩, Y, Z, m, H⟩ := key s hs
  have sim := @IsClosedRiemannian.similar (d + 1) (d + 1) X X (metricSpaceOf g₀) (metricSpaceOf g) _ _
    ⟨g₀.toRiemannianMetric⟩ ⟨g.toRiemannianMetric⟩ c₀ (isClosedRiemannian_of_metric g)
    fun E _ r _ => ⟨fun h => i E r (i₀' E r h), fun h => i₀ E r (i' E r h)⟩
  have h2 := @RoundCap.le_of_similar F X X _ _ _ (metricSpaceOf g₀) (metricSpaceOf g) _ _ _ _ H hs.le j sim r D hr h1 hD
  linarith [le_max_right (2 * Real.pi) (2 * (Real.pi / r * D))]

end PhysicalMemory
