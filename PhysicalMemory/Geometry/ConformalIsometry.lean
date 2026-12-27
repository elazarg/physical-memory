module

public import PhysicalMemory.Geometry.Pullback

/-!
# Conformal isometries preserve or reverse the order

The metric of the events over a Riemannian manifold is `-dt² + g`. A continuously differentiable map with a continuously
differentiable inverse that preserves this metric up to a positive factor maps timelike curves to timelike curves, and
it preserves the order of the events or reverses it. This is Lemma 2.3 of the geometry paper.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module Bundle
open scoped ContDiff

section Speed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The norm of a tangent vector at `x`. -/
noncomputable def speed (x : X) (v : E) : ℝ := ‖(show TangentSpace 𝓘(ℝ, E) x from v)‖

theorem speed_nonneg (x : X) (v : E) : 0 ≤ speed x v := norm_nonneg (show TangentSpace 𝓘(ℝ, E) x from v)

theorem speed_smul (x : X) (c : ℝ) (v : E) : speed x (c • v) = |c| * speed x v :=
  norm_smul c (show TangentSpace 𝓘(ℝ, E) x from v)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The form in the chart at `q` is the inner product at `q`. -/
theorem IsForm.center {q : X} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsForm q g) (v : E) :
    g (extChartAt 𝓘(ℝ, E) q q) v v = speed q v ^ 2 := by
  let A : E →L[ℝ] E := chartDeriv q (extChartAt 𝓘(ℝ, E) q q)
  have hA : A v = v := by
    have hq : q ∈ (chartAt E q).source := mem_chart_source E q
    let f (z : E) : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (range 𝓘(ℝ, E)) z
    have h1 : A = f (extChartAt 𝓘(ℝ, E) q q) := by
      change mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) _ _ _ = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) _ _ _
      rw [mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)),
        mfderivWithin_of_mem_nhds (by simp)]
    have h2 := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := 𝓘(ℝ, E)) hq
    have h3 := TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := 𝓘(ℝ, E)) hq
    have h4 := (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E q) q (mem_achart_source E q) v
    rw [h1]
    exact (congrArg (fun T : E →L[ℝ] E => T v) (h2.symm.trans h3)).trans h4
  have h5 : g (extChartAt 𝓘(ℝ, E) q q) v v =
      speed ((extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q q)) (A v) ^ 2 :=
    (hg.eq_inner _ _ _).trans (real_inner_self_eq_norm_sq _)
  rw [h5, hA, extChartAt_to_inv]

variable [FiniteDimensional ℝ E] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The norm of the velocity of a curve is the limit of the quotients of distances and times. -/
theorem tendsto_dist_div {c : ℝ → X} {w : E} {S : Set ℝ} {s₀ : ℝ} (hc : ContinuousWithinAt c S s₀)
    (hd : HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, E) (c s₀) (c s)) w S s₀) :
    Tendsto (fun s => dist (c s₀) (c s) / |s - s₀|) (𝓝[S \ {s₀}] s₀) (𝓝 (speed (c s₀) w)) := by
  obtain ⟨g, hg⟩ := exists_isForm (E := E) (c s₀)
  obtain ⟨g', R, K, hR, -, H⟩ := hg.exists_localMetric
  set φ := extChartAt 𝓘(ℝ, E) (c s₀) with hφ
  let b (s : ℝ) : E := φ (c s)
  let u (s : ℝ) : E := slope b s₀ s
  have hu : Tendsto u (𝓝[S \ {s₀}] s₀) (𝓝 w) := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hle : 𝓝[S \ {s₀}] s₀ ≤ 𝓝[S] s₀ := nhdsWithin_mono _ sdiff_subset
  have hb : Tendsto b (𝓝[S \ {s₀}] s₀) (𝓝 (b s₀)) := hd.continuousWithinAt.tendsto.mono_left hle
  have h1 : ∀ᶠ s in 𝓝[S \ {s₀}] s₀, |(dist (c s₀) (c s) / |s - s₀|) ^ 2 - g (b s₀) (u s) (u s)| ≤
      K * ‖u s‖ ^ 2 * ‖b s - b s₀‖ := by
    filter_upwards [hb.eventually (ball_mem_nhds _ hR), (hc.tendsto.mono_left hle).eventually
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (c s₀)), self_mem_nhdsWithin] with s k1 k2 k3
    have hs : s - s₀ ≠ 0 := sub_ne_zero.2 k3.2
    have k4 := H.near (b s₀) (mem_ball_self hR) (b s) k1
    have e1 : φ.symm (b s₀) = c s₀ := φ.left_inv (mem_extChartAt_source _)
    have e2 : φ.symm (b s) = c s := φ.left_inv k2
    have e3 : b s - b s₀ = (s - s₀) • u s := by
      simp only [u, slope_def_module]; rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
    simp only [e1, e2] at k4
    have hs2 : 0 < (s - s₀) ^ 2 := by positivity
    have e4 : g (b s₀) (b s - b s₀) (b s - b s₀) = (s - s₀) ^ 2 * g (b s₀) (u s) (u s) := by
      rw [e3]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
    have e5 : ‖b s - b s₀‖ ^ 3 = (s - s₀) ^ 2 * (‖u s‖ ^ 2 * ‖b s - b s₀‖) := by
      rw [pow_succ]
      nth_rewrite 1 [e3]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    rw [e4, e5] at k4
    rw [div_pow, sq_abs]
    refine le_of_mul_le_mul_left ?_ hs2
    calc (s - s₀) ^ 2 * |dist (c s₀) (c s) ^ 2 / (s - s₀) ^ 2 - g (b s₀) (u s) (u s)|
        = |dist (c s₀) (c s) ^ 2 - (s - s₀) ^ 2 * g (b s₀) (u s) (u s)| := by
          rw [← abs_of_pos hs2, ← abs_mul, abs_of_pos hs2]
          congr 1; field_simp
      _ ≤ _ := k4.trans_eq (by ring)
  have h2 : Tendsto (fun s => g (b s₀) (u s) (u s)) (𝓝[S \ {s₀}] s₀) (𝓝 (speed (c s₀) w ^ 2)) := by
    rw [← hg.center w]
    exact ((by fun_prop : Continuous fun v : E => g (b s₀) v v).tendsto w).comp hu
  have h3 : Tendsto (fun s => K * ‖u s‖ ^ 2 * ‖b s - b s₀‖) (𝓝[S \ {s₀}] s₀) (𝓝 0) := by
    have := ((hu.norm.pow 2).const_mul K).mul (hb.sub_const (b s₀)).norm
    simpa using this
  have h4 : Tendsto (fun s => (dist (c s₀) (c s) / |s - s₀|) ^ 2) (𝓝[S \ {s₀}] s₀) (𝓝 (speed (c s₀) w ^ 2)) := by
    have := (squeeze_zero_norm' (h1.mono fun s hs => by rwa [Real.norm_eq_abs]) h3).add h2
    simpa using this
  have h5 := h4.sqrt
  rw [Real.sqrt_sq (speed_nonneg _ _)] at h5
  exact h5.congr fun s => Real.sqrt_sq (by positivity)

/-- A shortest path has a velocity of norm one at each time, also at the ends. -/
theorem IsRay.exists_velocity [CompactSpace X] {σ : ℝ → X} {a b s₀ : ℝ} (hσ : IsRay σ a b) (hab : a < b)
    (hs : s₀ ∈ Icc a b) : ∃ w : E,
      HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, E) (σ s₀) (σ s)) w (Icc a b) s₀ ∧ speed (σ s₀) w = 1 := by
  obtain ⟨C, -⟩ := exists_rayChart (E := E) (σ s₀)
  have hr := C.r_pos
  let a' := max a (s₀ - C.r / 2)
  let b' := min b (s₀ + C.r / 2)
  have h1 : a' < b' := by
    rcases hs.1.eq_or_lt with h | h
    · exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith [hs.2]) (by linarith))
    · refine max_lt (lt_min hab (by linarith)) (lt_min (by linarith [hs.2]) (by linarith))
  have h2 : ∀ s ∈ Icc a' b', σ s ∈ ball (σ s₀) C.r := fun s h => by
    have k1 := le_max_left a (s₀ - C.r / 2)
    have k2 := le_max_right a (s₀ - C.r / 2)
    have k3 := min_le_left b (s₀ + C.r / 2)
    have k4 := min_le_right b (s₀ + C.r / 2)
    rw [mem_ball, hσ s ⟨k1.trans h.1, h.2.trans k3⟩ s₀ hs]
    exact abs_lt.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨γ, p, -, -, h3, h4⟩ := C.exists_path (hσ.mono (le_max_left _ _) (min_le_left _ _)) h1 h2
  have m0 : s₀ ∈ Icc a' b' := ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have h5 : HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, E) (σ s₀) (σ s)) (p (s₀ - a')) (Icc a' b') s₀ :=
    ((h3 (s₀ - a')).comp_sub_const s₀ a').hasDerivWithinAt.congr h4 (h4 s₀ m0)
  have h6 : Icc a' b' ∈ 𝓝[Icc a b] s₀ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
      (show s₀ - C.r / 2 < s₀ by linarith) (show s₀ < s₀ + C.r / 2 by linarith))] with s k1 k2
    exact ⟨max_le k1.1 k2.1, le_min k1.2 k2.2⟩
  have h7 := h5.mono_of_mem_nhdsWithin h6
  refine ⟨_, h7, ?_⟩
  have hcont : ContinuousWithinAt σ (Icc a b) s₀ := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have : Tendsto (fun s : ℝ => |s₀ - s|) (𝓝[Icc a b] s₀) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => |s₀ - s|).tendsto' s₀ 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with s h using (hσ s h s₀ hs).symm)
  have : (𝓝[Icc a b \ {s₀}] s₀).NeBot :=
    accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc hab s₀ hs))
  refine tendsto_nhds_unique (tendsto_dist_div hcont h7) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s h
  rw [hσ s₀ hs s h.1, div_self (abs_ne_zero.2 (sub_ne_zero.2 h.2))]

end Speed

/-- Small steps to later events give a later event at the end. -/
theorem before_of_steps {Y : Type} [MetricSpace Y] {P : ℝ → ℝ × Y} (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ s' in 𝓝[Icc 0 1] s,
    (s < s' → Before (P s) (P s')) ∧ (s' < s → Before (P s') (P s))) : Before (P 0) (P 1) := by
  have trans : ∀ {p q r : ℝ × Y}, Before p q → Before q r → Before p r := fun {p q r} h1 h2 => by
    have := dist_triangle p.2 q.2 r.2
    unfold Before at *; linarith
  let S : Set ℝ := {s | ∀ r ∈ Ioc 0 s, r ≤ 1 → Before (P 0) (P r)}
  have key : (1 : ℝ) ∈ S := by
    refine IsClosed.mem_of_ge_of_forall_exists_gt (a := 0) ?_ (fun r hr => absurd hr.1 (not_lt.2 hr.2)) zero_le_one ?_
    · refine isClosed_iff_frequently.2 fun s hs => ?_
      have hsI : s ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_frequently_of_tendsto (hs.mono fun _ h => h.2) tendsto_id
      refine ⟨fun r hr hr1 => ?_, hsI⟩
      by_cases hlt : ∃ s' ∈ S, r ≤ s'
      · obtain ⟨s', h1, h2⟩ := hlt
        exact h1 r ⟨hr.1, h2⟩ hr1
      · push Not at hlt
        have hrs : r = s := le_antisymm hr.2 (by
          by_contra! h1
          obtain ⟨s', h2, h3⟩ := (hs.and_eventually (lt_mem_nhds h1)).exists
          exact absurd (hlt s' h2.1) (not_lt.2 h3.le))
        subst hrs
        have h1 := eventually_nhdsWithin_iff.1 (h r hsI)
        obtain ⟨s', h2, h3, h4⟩ := (hs.and_eventually (h1.and (lt_mem_nhds hr.1))).exists
        exact trans (h2.1 s' ⟨h4, le_rfl⟩ h2.2.2) ((h3 h2.2).2 (hlt s' h2.1))
    · rintro s ⟨hs, hs1⟩
      have h1 := (h s ⟨hs1.1, hs1.2.le⟩).filter_mono (nhdsWithin_mono s (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_left hs1.1) : Ioc s 1 ⊆ Icc 0 1))
      rw [nhdsWithin_Ioc_eq_nhdsGT hs1.2] at h1
      obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hs1.2).1 h1
      have hu : s < u := hu
      obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hu hs1.2)
      simp only [lt_min_iff] at hx2
      refine ⟨x, fun r hr hr1 => ?_, hx1, hx2.2.le⟩
      rcases le_or_gt r s with h2 | h2
      · exact hs r ⟨hr.1, h2⟩ hr1
      · have h3 := (hu' ⟨h2, hr.2.trans_lt hx2.1⟩).1 h2
        rcases hs1.1.eq_or_lt with h4 | h4
        · rwa [← h4] at h3
        · exact trans (hs s ⟨h4, le_rfl⟩ hs1.2.le) h3
  exact key 1 ⟨one_pos, le_rfl⟩ le_rfl

section Map

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y] [ChartedSpace E' Y]

/-- The derivative of a map of the events. A tangent vector of `ℝ × X` is a pair of a number and a tangent vector. -/
noncomputable def differential (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y] [ChartedSpace E' Y]
    (Φ : ℝ × X → ℝ × Y) (p : ℝ × X) : ℝ × E →L[ℝ] ℝ × E' := mfderiv (𝓔 E) (𝓔 E') Φ p

/-- The derivative in the charts at an event and its image. -/
theorem hasFDerivAt_inCharts {Φ : ℝ × X → ℝ × Y} {p : ℝ × X} (h : MDifferentiableAt (𝓔 E) (𝓔 E') Φ p) :
    HasFDerivAt (inCharts E E' Φ p.2 (Φ p).2) (differential E E' Φ p) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) := by
  have h1 := h.hasMFDerivAt.2
  rw [show range (𝓔 E) = univ by simp, hasFDerivWithinAt_univ] at h1
  exact h1

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E') y)]

/-- The quadratic form of the metric `-dt² + g` of the events. -/
noncomputable def lorentzForm (p : ℝ × X) (v : ℝ × E) : ℝ := speed p.2 v.2 ^ 2 - v.1 ^ 2

/-- A conformal isometry of class `C^n`: a diffeomorphism that preserves the metric `-dt² + g` up to a positive
factor. -/
structure IsConformalIsometry (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y] [ChartedSpace E' Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E') y)]
    (n : ℕ∞ω) (Φ : ℝ × X ≃ ℝ × Y) : Prop where
  contMDiff : ContMDiff (𝓔 E) (𝓔 E') n Φ
  contMDiff_symm : ContMDiff (𝓔 E') (𝓔 E) n Φ.symm
  conformal : ∃ Ω : ℝ × X → ℝ, (∀ p, 0 < Ω p) ∧
    ∀ p v, lorentzForm (Φ p) (differential E E' Φ p v) = Ω p * lorentzForm p v

namespace IsConformalIsometry

variable {Φ : ℝ × X ≃ ℝ × Y} {n : ℕ∞ω}

theorem of_le {m : ℕ∞ω} (h : IsConformalIsometry E E' n Φ) (hm : m ≤ n) : IsConformalIsometry E E' m Φ :=
  ⟨h.contMDiff.of_le hm, h.contMDiff_symm.of_le hm, h.conformal⟩

theorem symm (h : IsConformalIsometry E E' 1 Φ) : IsConformalIsometry E' E 1 Φ.symm := by
  obtain ⟨Ω, hΩ, hc⟩ := h.conformal
  refine ⟨h.contMDiff_symm, h.contMDiff, fun p => (Ω (Φ.symm p))⁻¹, fun p => inv_pos.2 (hΩ _), fun p v => ?_⟩
  have d1 : MDifferentiableAt (𝓔 E) (𝓔 E') Φ (Φ.symm p) := h.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero
  have d2 : MDifferentiableAt (𝓔 E') (𝓔 E) Φ.symm p := h.contMDiff_symm.contMDiffAt.mdifferentiableAt one_ne_zero
  have h1 : differential E E' Φ (Φ.symm p) (differential E' E Φ.symm p v) = v := by
    have k := mfderiv_comp p d1 d2
    have k2 : (Φ ∘ Φ.symm : ℝ × Y → ℝ × Y) = id := funext fun p => Φ.apply_symm_apply p
    rw [k2, mfderiv_id] at k
    exact (congrArg (fun T : ℝ × E' →L[ℝ] ℝ × E' => T v) k).symm
  have h2 := hc (Φ.symm p) (differential E' E Φ.symm p v)
  rw [h1, Φ.apply_symm_apply] at h2
  rw [h2, inv_mul_cancel_left₀ (hΩ _).ne']

/-- The image of a timelike vector is timelike. -/
theorem speed_lt (h : IsConformalIsometry E E' n Φ) {p : ℝ × X} {v : ℝ × E} (hv : speed p.2 v.2 < |v.1|) :
    speed (Φ p).2 (differential E E' Φ p v).2 < |(differential E E' Φ p v).1| := by
  obtain ⟨Ω, hΩ, hc⟩ := h.conformal
  refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
  have h1 := hc p v
  have h2 : lorentzForm p v < 0 := by
    have := pow_lt_pow_left₀ hv (speed_nonneg _ _) two_ne_zero
    rw [sq_abs] at this
    exact sub_neg.2 this
  have h3 := mul_neg_of_pos_of_neg (hΩ p) h2
  rw [← h1, lorentzForm] at h3
  rw [sq_abs]; linarith

theorem fst_ne_zero (h : IsConformalIsometry E E' n Φ) {p : ℝ × X} {v : ℝ × E} (hv : speed p.2 v.2 < |v.1|) :
    (differential E E' Φ p v).1 ≠ 0 := fun h0 => by
  have := h.speed_lt hv
  rw [h0, abs_zero] at this
  exact absurd this (not_lt.2 (speed_nonneg _ _))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [RiemannianBundle fun x : X => TangentSpace 𝓘(ℝ, E) x]
  [RiemannianBundle fun y : Y => TangentSpace 𝓘(ℝ, E') y] in
/-- The derivative of the time in the direction of the time is continuous. -/
theorem continuous_fst (hΦ : ContMDiff (𝓔 E) (𝓔 E') 1 Φ) :
    Continuous fun p => (differential E E' Φ p (1, 0)).1 := by
  -- in a fixed chart
  let f (q : X) (z : ℝ × E) : ℝ := (Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).1
  have hf : ∀ (q : X) (z : ℝ × E), z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target → ContDiffAt ℝ 1 (f q) z := fun q z hz => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓔 E) 1 (fun w : ℝ × E => (w.1, (extChartAt 𝓘(ℝ, E) q).symm w.2)) z := by
      refine contDiffAt_fst.contMDiffAt.prodMk ?_
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := (extChartAt 𝓘(ℝ, E) q).symm)
        (f := fun w : ℝ × E => w.2) z ?_ contDiffAt_snd.contMDiffAt
      exact ((contMDiffOn_extChartAt_symm (n := ∞) q).of_le (by simp)).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hz)
    exact (contMDiffAt_fst.comp z (ContMDiffAt.comp (I' := 𝓔 E) (g := Φ) z hΦ.contMDiffAt h1)).contDiffAt
  have e : ∀ (q : X) (p : ℝ × X), p.2 ∈ (extChartAt 𝓘(ℝ, E) q).source →
      (differential E E' Φ p (1, 0)).1 = fderiv ℝ (f q) (p.1, extChartAt 𝓘(ℝ, E) q p.2) (1, 0) := fun q p hp => by
    have line : ∀ y : E, HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) p.1 := fun y =>
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 y)
    have k1 := ((hasFDerivAt_inCharts (hΦ.contMDiffAt.mdifferentiableAt one_ne_zero)).comp_hasDerivAt p.1
      (line (extChartAt 𝓘(ℝ, E) p.2 p.2)))
    have k2 := hasDerivAt_fst' k1
    have k3 := (((hf q (p.1, extChartAt 𝓘(ℝ, E) q p.2) ((extChartAt 𝓘(ℝ, E) q).map_source hp)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 (line _))
    refine k2.unique (k3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp only [Function.comp_apply, inCharts, f, extChartAt_to_inv, (extChartAt 𝓘(ℝ, E) q).left_inv hp]
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hs := mem_extChartAt_source (I := 𝓘(ℝ, E)) p.2
  have h1 : ContinuousAt (fun p' : ℝ × X => fderiv ℝ (f p.2) (p'.1, extChartAt 𝓘(ℝ, E) p.2 p'.2) (1, 0)) p := by
    have k1 : ContinuousAt (fderiv ℝ (f p.2)) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) :=
      (hf p.2 _ (mem_extChartAt_target p.2)).continuousAt_fderiv one_ne_zero
    have k2 : ContinuousAt (fun p' : ℝ × X => (p'.1, extChartAt 𝓘(ℝ, E) p.2 p'.2)) p :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt p.2).comp continuousAt_snd)
    have k3 : ContinuousAt (fun p' : ℝ × X => fderiv ℝ (f p.2) (p'.1, extChartAt 𝓘(ℝ, E) p.2 p'.2)) p :=
      ContinuousAt.comp (f := fun p' : ℝ × X => (p'.1, extChartAt 𝓘(ℝ, E) p.2 p'.2)) k1 k2
    exact k3.clm_apply continuousAt_const
  refine h1.congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) p.2)] with p' hp'
  exact (e p.2 p' hp').symm

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The time grows in the same direction along all timelike vectors that point to the future. -/
theorem mul_pos_of_timelike (h : IsConformalIsometry E E' n Φ) {p : ℝ × X} {v : ℝ × E} (hv : speed p.2 v.2 < v.1) :
    0 < (differential E E' Φ p (1, 0)).1 * (differential E E' Φ p v).1 := by
  set A := (differential E E' Φ p (1, 0)).1
  set B := (differential E E' Φ p v).1
  have hs := speed_nonneg p.2 v.2
  have h0 : speed p.2 (0 : E) = 0 := norm_zero (E := TangentSpace 𝓘(ℝ, E) p.2)
  by_contra! hAB
  have hA : A ≠ 0 := h.fst_ne_zero (by simp only [h0]; norm_num)
  have hB : B ≠ 0 := h.fst_ne_zero (hv.trans_le (le_abs_self _))
  -- a combination with positive coefficients whose image has no time component
  have key : ∀ a b : ℝ, 0 ≤ a → 0 < b → a * A + b * B ≠ 0 := fun a b ha hb h1 => by
    have h2 : speed p.2 (a • ((1 : ℝ), (0 : E)) + b • v).2 < |(a • ((1 : ℝ), (0 : E)) + b • v).1| := by
      have e1 : (a • ((1 : ℝ), (0 : E)) + b • v).2 = b • v.2 := by simp
      have e2 : (a • ((1 : ℝ), (0 : E)) + b • v).1 = a + b * v.1 := by simp
      rw [e1, e2, speed_smul, abs_of_pos hb]
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      have := mul_lt_mul_of_pos_left hv hb
      linarith
    refine h.fst_ne_zero h2 ?_
    rw [map_add, map_smul, map_smul]
    exact h1
  rcases hB.lt_or_gt with hB | hB
  · have hA : 0 < A := by
      rcases hA.lt_or_gt with h1 | h1
      · exact absurd (mul_pos_of_neg_of_neg h1 hB) (not_lt.2 hAB)
      · exact h1
    exact key (-B) A (by linarith) hA (by ring)
  · have hA : A < 0 := by
      rcases hA.lt_or_gt with h1 | h1
      · exact h1
      · exact absurd (mul_pos h1 hB) (not_lt.2 hAB)
    exact key B (-A) hB.le (by linarith) (by ring)

/-- The time direction is the same everywhere. -/
theorem exists_sign [ConnectedSpace X] (h : IsConformalIsometry E E' 1 Φ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ p, 0 < ε * (differential E E' Φ p (1, 0)).1 := by
  have h0 : ∀ p, (differential E E' Φ p (1, 0)).1 ≠ 0 := fun p => h.fst_ne_zero (by
    have : speed p.2 (0 : E) = 0 := norm_zero (E := TangentSpace 𝓘(ℝ, E) p.2)
    simp only [this]; norm_num)
  have hc := continuous_fst (E := E) (E' := E') h.contMDiff
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  by_cases h1 : 0 < (differential E E' Φ (0, x) (1, 0)).1
  · refine ⟨1, .inl rfl, fun p => ?_⟩
    rw [one_mul]
    by_contra! h2
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, h2⟩ ⟨(0, x), h1.le⟩
    exact h0 r hr
  · refine ⟨-1, .inr rfl, fun p => ?_⟩
    rw [neg_one_mul, neg_pos]
    by_contra! h2
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨(0, x), not_lt.1 h1⟩ ⟨p, h2⟩
    exact h0 r hr

variable [FiniteDimensional ℝ E] [IsRiemannianManifold 𝓘(ℝ, E) X] [CompactSpace X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ Y] [IsRiemannianManifold 𝓘(ℝ, E') Y]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : Y => TangentSpace 𝓘(ℝ, E') y)]

/-- The images of the events of a timelike curve are ordered, with the time multiplied by `ε = ±1`. -/
theorem before_image (h : IsConformalIsometry E E' 1 Φ) {ε : ℝ} (hε : |ε| = 1)
    (hpos : ∀ p, 0 < ε * (differential E E' Φ p (1, 0)).1) {p q : ℝ × X} (hpq : Before p q) :
    Before (ε * (Φ p).1, (Φ p).2) (ε * (Φ q).1, (Φ q).2) := by
  set D := dist p.2 q.2 with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hlt : D < q.1 - p.1 := hpq
  obtain ⟨σ, σ0, σ1, hσ⟩ := shortestPaths_of_riemannian E p.2 q.2
  have hσ : IsRay σ 0 D := hσ
  let P (s : ℝ) : ℝ × X := (p.1 + s * (q.1 - p.1), σ (s * D))
  have hP0 : P 0 = p := by simp [P, σ0]
  have hP1 : P 1 = q := by simp [P, D, σ1]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s * D ∈ Icc 0 D := fun s hs =>
    ⟨mul_nonneg hs.1 hD0, mul_le_of_le_one_left hD0 hs.2⟩
  have hcσ : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousWithinAt (fun s => σ (s * D)) (Icc 0 1) s := fun s hs => by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have : Tendsto (fun t : ℝ => |s * D - t * D|) (𝓝[Icc 0 1] s) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ => |s * D - t * D|).tendsto' s 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hσ _ (hmem t ht) _ (hmem s hs)).symm)
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, ∃ w : E, HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, E) (σ (s * D)) (σ (t * D))) w
      (Icc 0 1) s ∧ speed (σ (s * D)) w = D := fun s hs => by
    rcases hD0.eq_or_lt with h0 | h0
    · refine ⟨0, ?_, ?_⟩
      · simp only [← h0, mul_zero]; exact hasDerivWithinAt_const _ _ _
      · rw [← h0]; exact norm_zero (E := TangentSpace 𝓘(ℝ, E) (σ (s * 0)))
    · obtain ⟨w, h1, h2⟩ := hσ.exists_velocity (E := E) h0 (hmem s hs)
      refine ⟨D • w, ?_, by rw [speed_smul, h2, mul_one, abs_of_pos h0]⟩
      exact h1.scomp s (((hasDerivAt_id s).mul_const D).hasDerivWithinAt.congr_deriv (one_mul D)) hmem
  have key := before_of_steps (P := fun s => (ε * (Φ (P s)).1, (Φ (P s)).2)) fun s hs => ?_
  · simpa only [hP0, hP1] using key
  obtain ⟨w, hw, hws⟩ := hvel s hs
  -- the velocity of the curve and of its image
  let v : ℝ × E := (q.1 - p.1, w)
  have hv : speed (P s).2 v.2 < v.1 := by change speed (σ (s * D)) w < _; rw [hws]; exact hlt
  have hcP : ContinuousWithinAt P (Icc 0 1) s := (by fun_prop : Continuous fun s : ℝ =>
    p.1 + s * (q.1 - p.1)).continuousWithinAt.prodMk (hcσ s hs)
  have hcΦ : ContinuousWithinAt (fun s => Φ (P s)) (Icc 0 1) s :=
    h.contMDiff.continuous.continuousAt.comp_continuousWithinAt hcP
  have d1 : HasDerivWithinAt (fun t => ((P t).1, extChartAt 𝓘(ℝ, E) (P s).2 (P t).2)) v (Icc 0 1) s := by
    have k : HasDerivAt (fun s : ℝ => p.1 + s * (q.1 - p.1)) (q.1 - p.1) s := by
      simpa using ((hasDerivAt_id s).mul_const (q.1 - p.1)).const_add p.1
    exact (k.hasDerivWithinAt.hasFDerivWithinAt.prodMk hw.hasFDerivWithinAt).hasDerivWithinAt.congr_deriv
      (by simp [v])
  have d2 : HasDerivWithinAt (fun t => ((Φ (P t)).1, extChartAt 𝓘(ℝ, E') (Φ (P s)).2 (Φ (P t)).2))
      (differential E E' Φ (P s) v) (Icc 0 1) s := by
    refine ((hasFDerivAt_inCharts (h.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)).comp_hasDerivWithinAt s
      d1).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcP.snd.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (P s).2)] with t ht
      have ht : (P t).2 ∈ (extChartAt 𝓘(ℝ, E) (P s).2).source := ht
      simp only [Function.comp_apply, inCharts, (extChartAt 𝓘(ℝ, E) (P s).2).left_inv ht]
    · simp only [Function.comp_apply, inCharts, extChartAt_to_inv]
  set v' := differential E E' Φ (P s) v
  have hlim := tendsto_dist_div (E := E') (c := fun t => (Φ (P t)).2) hcΦ.snd
    ((ContinuousLinearMap.snd ℝ ℝ E').hasFDerivAt.comp_hasDerivWithinAt s d2)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1
    (((ContinuousLinearMap.fst ℝ ℝ E').hasFDerivAt.comp_hasDerivWithinAt s d2).const_mul ε)
  have hv' : speed (Φ (P s)).2 v'.2 < ε * v'.1 := by
    have k1 := h.speed_lt (hv.trans_le (le_abs_self _))
    have k2 : 0 < ε * v'.1 := by
      have k3 := mul_pos (hpos (P s)) (h.mul_pos_of_timelike hv)
      have k4 := hpos (P s)
      have k5 : 0 < (differential E E' Φ (P s) (1, 0)).1 ^ 2 * (ε * v'.1) := by linarith
      by_contra! k6
      exact absurd k5 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) k6))
    rwa [← abs_of_pos k2, abs_mul, hε, one_mul]
  have hev := hlim.eventually_lt hslope hv'
  have hev' := eventually_nhdsWithin_iff.1 hev
  refine eventually_nhdsWithin_iff.2 (hev'.mono fun t ht htI => ?_)
  have step : t ≠ s → dist (Φ (P s)).2 (Φ (P t)).2 / |t - s| < (t - s)⁻¹ * (ε * (Φ (P t)).1 - ε * (Φ (P s)).1) :=
    fun hne => by simpa [slope_def_module] using ht ⟨htI, hne⟩
  refine ⟨fun hst => ?_, fun hst => ?_⟩
  · have k := step hst.ne'
    rw [abs_of_pos (sub_pos.2 hst), inv_mul_eq_div, div_lt_div_iff_of_pos_right (sub_pos.2 hst)] at k
    exact k
  · have k := step hst.ne
    have e : (t - s)⁻¹ * (ε * (Φ (P t)).1 - ε * (Φ (P s)).1) = (ε * (Φ (P s)).1 - ε * (Φ (P t)).1) / (s - t) := by
      rw [← neg_sub s t, inv_neg, div_eq_inv_mul]; ring
    rw [abs_of_neg (sub_neg.2 hst), neg_sub, e, div_lt_div_iff_of_pos_right (sub_pos.2 hst), dist_comm] at k
    exact k

/-- Lemma 2.3. A conformal isometry preserves the order of the events, if it does not reverse the time. If it does, the
order is preserved after a reflection of the time. -/
theorem exists_orderMap [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y] (h : IsConformalIsometry E E' 1 Φ) :
    ∃ (ε : ℝ) (Ψ : OrderMap X Y), (ε = 1 ∨ ε = -1) ∧ ∀ p, Ψ p = (ε * (Φ p).1, (Φ p).2) := by
  obtain ⟨ε, hε, h1⟩ := h.exists_sign
  obtain ⟨δ, hδ, h2⟩ := h.symm.exists_sign
  have ha : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → |ε| = 1 := fun h => by rcases h with rfl | rfl <;> simp
  have k1 : ∀ {p q}, Before p q → Before (ε * (Φ p).1, (Φ p).2) (ε * (Φ q).1, (Φ q).2) := h.before_image (ha hε) h1
  have k2 : ∀ {a b}, Before a b → Before (δ * (Φ.symm a).1, (Φ.symm a).2) (δ * (Φ.symm b).1, (Φ.symm b).2) :=
    h.symm.before_image (ha hδ) h2
  have neg : ∀ {Z : Type} [MetricSpace Z] {a b : ℝ × Z}, Before (-1 * a.1, a.2) (-1 * b.1, b.2) ↔ Before b a :=
    fun {Z _ a b} => by simp only [Before, dist_comm a.2]; constructor <;> intro h <;> linarith
  have one : ∀ {Z : Type} [MetricSpace Z] {a b : ℝ × Z}, Before (1 * a.1, a.2) (1 * b.1, b.2) ↔ Before a b :=
    fun {Z _ a b} => by simp only [one_mul]
  have asymm : ∀ {p q : ℝ × X}, Before p q → ¬ Before q p := fun {p q} h h' => by
    have := dist_nonneg (x := p.2) (y := q.2)
    have := dist_nonneg (x := q.2) (y := p.2)
    unfold Before at h h'; linarith
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h01 : Before ((0 : ℝ), x) (1, x) := by simp [Before]
  have key : ∀ p q, Before (ε * (Φ p).1, (Φ p).2) (ε * (Φ q).1, (Φ q).2) ↔ Before p q := by
    refine fun p q => ⟨fun h3 => ?_, k1⟩
    have h4 := k1 h01
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
    · simpa only [one, Φ.symm_apply_apply] using k2 (one.1 h3)
    · have h5 := neg.1 (k2 (one.1 h4))
      rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at h5
      exact absurd h5 (asymm h01)
    · have h5 := one.1 (k2 (neg.1 h4))
      rw [Φ.symm_apply_apply, Φ.symm_apply_apply] at h5
      exact absurd h5 (asymm h01)
    · simpa only [neg, Φ.symm_apply_apply] using k2 (neg.1 h3)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact ⟨ε, ⟨Φ.trans ((Equiv.mulLeft₀ ε hε0).prodCongr (Equiv.refl Y)), key⟩, hε, fun p => rfl⟩

end IsConformalIsometry

end Map

end PhysicalMemory
