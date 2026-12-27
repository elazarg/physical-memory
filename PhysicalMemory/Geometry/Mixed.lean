module

public import PhysicalMemory.Geometry.Minimize
public import PhysicalMemory.Geometry.Adapted

/-!
# The mixed second derivative of the square of the distance

It is not degenerate for two points that are close to each other.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The square of the length of the difference, for a constant metric. -/
def gapForm (B : E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) : ℝ := B (z.2 - z.1) (z.2 - z.1)

theorem contDiff_gapForm (B : E →L[ℝ] E →L[ℝ] ℝ) : ContDiff ℝ 2 (gapForm B) := by unfold gapForm; fun_prop

theorem second_gapForm {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v w, B v w = B w v) (z v w : E × E) :
    fderiv ℝ (fderiv ℝ (gapForm B)) z v w = 2 * B (v.2 - v.1) (w.2 - w.1) := by
  let δ : E × E →L[ℝ] E := .snd ℝ E E - .fst ℝ E E
  let T : E × E →L[ℝ] E × E →L[ℝ] ℝ := (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip δ).comp (B.comp δ)
  have h1 : ∀ z, HasFDerivAt (gapForm B) (T z) z := fun z => by
    have := (B.hasFDerivAt.comp z δ.hasFDerivAt).clm_apply δ.hasFDerivAt
    refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change B (δ z) (δ w) + B (δ w) (δ z) = 2 * B (δ z) (δ w)
    rw [hB (δ w)]; ring
  have h2 : fderiv ℝ (gapForm B) = T := funext fun z => (h1 z).fderiv
  rw [h2, T.fderiv]
  rfl

variable [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q)

namespace RayChart

/-- The mixed second derivative of the square of the distance. -/
noncomputable def mixed (z : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (.inl ℝ E E)).comp
    ((fderiv ℝ (fderiv ℝ C.sqDist) z).comp (.inr ℝ E E))

omit [FiniteDimensional ℝ E] in
theorem mixed_apply (z : E × E) (v w : E) : C.mixed z v w = fderiv ℝ (fderiv ℝ C.sqDist) z (0, v) (w, 0) := rfl

theorem isInvertible_mixed : (C.mixed (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q q)).IsInvertible := by
  set c := extChartAt 𝓘(ℝ, E) q q
  have hc : c ∈ ball c C.R := C.center_mem_ball
  have hsymm := C.metric.symm c hc
  have hK : 0 < C.K := one_pos.trans_le C.metric.one_le
  have hC2 : ContDiffAt ℝ 2 C.sqDist (c, c) := C.contDiffAt_sqDist.of_le (by norm_num)
  have h0 : C.sqDist (c, c) = 0 := by
    change dist _ _ ^ 2 = 0
    rw [dist_self, zero_pow two_ne_zero]
  -- the metric at the center is a good approximation
  have hnear : ∀ᶠ z : E × E in 𝓝 (c, c), |C.sqDist z - gapForm (C.g c) z| ≤ gapForm (C.g c) z / 2 := by
    set ε := 1 / (4 * C.K ^ 2)
    have hε : 0 < ε := by positivity
    have h1 : ∀ᶠ z : E × E in 𝓝 (c, c), ‖C.g z.1 - C.g c‖ < C.K * ε := by
      have h2 : ContinuousAt (fun z : E × E => C.g z.1) (c, c) :=
        ContinuousAt.comp (g := C.g) (f := Prod.fst) (C.metric.hasFDerivAt c hc).continuousAt continuousAt_fst
      have h3 := h2.eventually (ball_mem_nhds (C.g c) (mul_pos hK hε))
      exact h3.mono fun z hz => mem_ball_iff_norm.1 hz
    have h4 : ∀ᶠ z : E × E in 𝓝 (c, c), ‖z.2 - z.1‖ < ε := by
      have h2 : ContinuousAt (fun z : E × E => ‖z.2 - z.1‖) (c, c) := by fun_prop
      exact h2.eventually_lt_const (by simpa using hε)
    filter_upwards [h1, h4, continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds hc),
      continuousAt_snd.eventually_mem (isOpen_ball.mem_nhds hc)] with z a1 a2 a3 a4
    set v := z.2 - z.1
    have b1 := C.metric.near z.1 a3 z.2 a4
    change |C.sqDist z - C.g z.1 v v| ≤ C.K * ‖v‖ ^ 3 at b1
    have b2 : |C.g z.1 v v - C.g c v v| ≤ C.K * ε * ‖v‖ ^ 2 := by
      have := abs_apply_le (C.g z.1 - C.g c) v v
      calc |C.g z.1 v v - C.g c v v| = |(C.g z.1 - C.g c) v v| := by simp
        _ ≤ ‖C.g z.1 - C.g c‖ * ‖v‖ * ‖v‖ := this
        _ = ‖C.g z.1 - C.g c‖ * ‖v‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    have b3 : C.K * ‖v‖ ^ 3 ≤ C.K * ε * ‖v‖ ^ 2 := by
      have : C.K * ‖v‖ ^ 3 = C.K * ‖v‖ * ‖v‖ ^ 2 := by ring
      rw [this]; gcongr
    have b4 := C.metric.lower c hc v
    have b5 : C.K * ε * ‖v‖ ^ 2 ≤ C.g c v v / 4 := by
      calc C.K * ε * ‖v‖ ^ 2 ≤ C.K * ε * (C.K * C.g c v v) := by gcongr
        _ = _ := by simp only [ε]; field_simp
    change |C.sqDist z - C.g c v v| ≤ C.g c v v / 2
    have b6 := abs_sub_le (C.sqDist z) (C.g z.1 v v) (C.g c v v)
    linarith
  have hgap : gapForm (C.g c) (c, c) = 0 := by simp [gapForm]
  have hgC := (contDiff_gapForm (C.g c)).contDiffAt (x := (c, c))
  have hF := (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hG := (hgC.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  -- the second derivative of a combination
  have hsecond : ∀ (α β : ℝ) (w : E × E),
      fderiv ℝ (fderiv ℝ fun z => α * C.sqDist z + β * gapForm (C.g c) z) (c, c) w w =
      α * fderiv ℝ (fderiv ℝ C.sqDist) (c, c) w w + β * (2 * C.g c (w.2 - w.1) (w.2 - w.1)) := fun α β w => by
    have k1 : fderiv ℝ (fun z => α * C.sqDist z + β * gapForm (C.g c) z) =ᶠ[𝓝 (c, c)]
        fun z => α • fderiv ℝ C.sqDist z + β • fderiv ℝ (gapForm (C.g c)) z := by
      filter_upwards [hC2.eventually (by norm_num)] with z hz
      exact (((hz.differentiableAt two_ne_zero).hasFDerivAt.const_mul α).add
        (((contDiff_gapForm (C.g c)).differentiable two_ne_zero z).hasFDerivAt.const_mul β)).fderiv
    have k2 : HasFDerivAt (fun z => α • fderiv ℝ C.sqDist z + β • fderiv ℝ (gapForm (C.g c)) z)
        (α • fderiv ℝ (fderiv ℝ C.sqDist) (c, c) + β • fderiv ℝ (fderiv ℝ (gapForm (C.g c))) (c, c)) (c, c) :=
      (hF.hasFDerivAt.const_smul α).add (hG.hasFDerivAt.const_smul β)
    rw [k1.fderiv_eq, k2.fderiv, ← second_gapForm hsymm (c, c) w w]
    rfl
  have hcomb : ∀ α β : ℝ, ContDiffAt ℝ 2 (fun z => α * C.sqDist z + β * gapForm (C.g c) z) (c, c) := fun α β =>
    (contDiffAt_const.mul hC2).add (contDiffAt_const.mul hgC)
  have hlow : ∀ w : E × E, C.g c (w.2 - w.1) (w.2 - w.1) ≤ fderiv ℝ (fderiv ℝ C.sqDist) (c, c) w w := fun w => by
    have := second_nonneg (hcomb 1 (-(1 / 2))) (by
      filter_upwards [hnear] with z hz
      rw [h0, hgap]; linarith [(abs_le.1 hz).1]) w
    rw [hsecond] at this; linarith
  have hup : ∀ w : E × E, fderiv ℝ (fderiv ℝ C.sqDist) (c, c) w w ≤ 3 * C.g c (w.2 - w.1) (w.2 - w.1) := fun w => by
    have := second_nonneg (hcomb (-1) (3 / 2)) (by
      filter_upwards [hnear] with z hz
      rw [h0, hgap]; linarith [(abs_le.1 hz).2]) w
    rw [hsecond] at this; linarith
  have hmin : IsLocalMin C.sqDist (c, c) := .of_forall fun z => by rw [h0]; exact sq_nonneg _
  refine isInvertible_of_injective fun v hv => ?_
  have e1 : fderiv ℝ (fderiv ℝ C.sqDist) (c, c) (v, v) (v, v) = 0 :=
    le_antisymm (by simpa using hup (v, v)) (second_nonneg hC2 hmin _)
  have e2 := second_eq_zero hC2 hmin e1 (0, v)
  have e3 : fderiv ℝ (fderiv ℝ C.sqDist) (c, c) (0, v) (v, 0) = 0 := congrArg (fun T : E →L[ℝ] ℝ => T v) hv
  have e4 : fderiv ℝ (fderiv ℝ C.sqDist) (c, c) (v, 0) (0, v) = 0 := by
    rw [← e3]; exact (hC2.isSymmSndFDerivAt (by simp)).eq _ _
  have e5 : ((v, v) : E × E) = (v, 0) + (0, v) := by simp
  rw [e5, map_add, add_apply, e4, zero_add] at e2
  have e6 := hlow (0, v)
  rw [e2] at e6
  have e7 := C.metric.lower c hc v
  simp only [sub_zero] at e6
  have : ‖v‖ ^ 2 ≤ 0 := e7.trans (mul_nonpos_of_nonneg_of_nonpos hK.le e6)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))

/-- Close to the center the square of the distance is twice continuously differentiable, and its mixed second derivative
is not degenerate. -/
theorem exists_mixed : ∃ r > 0, r ≤ C.r ∧ ∀ x ∈ ball q r, ∀ y ∈ ball q r,
    ContDiffAt ℝ 2 C.sqDist (C.coord x, C.coord y) ∧ (C.mixed (C.coord x, C.coord y)).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set c := extChartAt 𝓘(ℝ, E) q q
  have hC2 : ContDiffAt ℝ 2 C.sqDist (c, c) := C.contDiffAt_sqDist.of_le (by norm_num)
  have h1 : ContinuousAt C.mixed (c, c) := by
    have k := (hC2.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
    unfold mixed
    fun_prop
  have h2 : ∀ᶠ z in 𝓝 (c, c), (C.mixed z).IsInvertible :=
    h1.eventually (by obtain ⟨e, he⟩ := C.isInvertible_mixed; rw [← he]; exact e.nhds)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 ((hC2.eventually (by norm_num)).and h2)
  have hcq : ContinuousAt C.coord q := continuousAt_extChartAt q
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem (hcq.preimage_mem_nhds hU) (hcq.preimage_mem_nhds hV))
  exact ⟨min r C.r, lt_min hr C.r_pos, min_le_right _ _, fun x hx y hy =>
    hUV (mk_mem_prod (hr' (ball_subset_ball (min_le_left _ _) hx)).1 (hr' (ball_subset_ball (min_le_left _ _) hy)).2)⟩

end RayChart

end PhysicalMemory
