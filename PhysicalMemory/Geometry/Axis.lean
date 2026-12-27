module

public import PhysicalMemory.Geometry.Rays

/-!
# The geodesic through a point as an axis

The geodesic with a given position and velocity at the time `0` depends smoothly on them. To first order the square of
the distance between two of its points does not change when the points move orthogonally to it.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace RayChart

variable {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q) {σ : ℝ → X} {s t : ℝ} {θ : E × E}

/-- The square of the distance in the chart. -/
noncomputable def sqDist (_ : RayChart E q) (z : E × E) : ℝ :=
  dist ((extChartAt 𝓘(ℝ, E) q).symm z.1) ((extChartAt 𝓘(ℝ, E) q).symm z.2) ^ 2

theorem sqDist_swap (z : E × E) : C.sqDist z.swap = C.sqDist z := by rw [sqDist, sqDist, dist_comm]; rfl

/-- The point at the time `s` of the geodesic with position `θ.1` and velocity `θ.2` at the time `0`. -/
noncomputable def axis (θ : E × E) (s : ℝ) : E := (C.e (θ.1, s • θ.2)).2

/-- The velocity of this geodesic. -/
noncomputable def axisVelocity (θ : E × E) (s : ℝ) : E := (fderiv ℝ C.e (θ.1, s • θ.2) (0, θ.2)).2

theorem hasDerivAt_axis (h : (θ.1, s • θ.2) ∈ C.e.source) : HasDerivAt (C.axis θ) (C.axisVelocity θ s) s := by
  have h1 : HasFDerivAt C.e (fderiv ℝ C.e (θ.1, s • θ.2)) (θ.1, s • θ.2) :=
    ((C.segments.contDiffOn.contDiffAt (C.e.open_source.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun s : ℝ => (θ.1, s • θ.2)) ((0 : ℝ →L[ℝ] E).prod (.toSpanSingleton ℝ θ.2)) s :=
    (hasFDerivAt_const θ.1 s).prodMk (ContinuousLinearMap.toSpanSingleton ℝ θ.2).hasFDerivAt
  have h3 := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp s (HasFDerivAt.comp s h1 h2)
  exact h3.hasDerivAt.congr_deriv (by simp [axisVelocity])

variable [FiniteDimensional ℝ E]

/-- The axis is the ray with the same position and velocity. -/
theorem coord_eq_axis {r : ℝ} (hσ : IsRay σ (-r) r) (hm : ∀ s ∈ Icc (-r) r, σ s ∈ ball q C.r)
    (h0 : (C.coord (σ 0), (0 : E)) ∈ C.e.source) (hs : s ∈ Ioo (-r) r) :
    C.coord (σ s) = C.axis (C.coord (σ 0), C.velocity σ 0) s := by
  have hr : 0 < r := by linarith [hs.1, hs.2]
  have pos : ∀ {σ : ℝ → X}, IsRay σ (-r) r → (∀ s ∈ Icc (-r) r, σ s ∈ ball q C.r) → ∀ s, 0 < s → s < r →
      C.coord (σ s) = (C.e (C.coord (σ 0), s • C.velocity σ 0)).2 := by
    intro σ hσ hm s h1 h2
    obtain ⟨h3, h4⟩ := C.symm_middle (τ := 0) h1 (hσ.mono (by linarith) (by linarith)) fun t ht =>
      hm t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← h4, C.e.right_inv h3, zero_add]
  rcases lt_trichotomy s 0 with h | rfl | h
  · have h1 : IsRay (fun s => σ (-s)) (-r) r := fun s hs t ht => by
      rw [hσ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_sub_comm]
      congr 1; ring
    have h2 := pos h1 (fun s hs => hm _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (-s) (by linarith)
      (by linarith [hs.1])
    have h3 : C.velocity (fun s => σ (-s)) 0 = -C.velocity σ 0 := by
      have := deriv_comp_neg (fun s => C.coord (σ s)) 0
      rwa [neg_zero] at this
    rw [h3, neg_smul_neg, neg_neg, neg_zero] at h2
    exact h2
  · have h1 : Tendsto (fun s : ℝ => (C.e (C.coord (σ 0), s • C.velocity σ 0)).2) (𝓝[>] 0)
        (𝓝 (C.e (C.coord (σ 0), (0 : ℝ) • C.velocity σ 0)).2) := by
      have k1 : ContinuousAt C.e (C.coord (σ 0), (0 : ℝ) • C.velocity σ 0) :=
        C.e.continuousAt (by rwa [zero_smul])
      have k2 : ContinuousAt (fun s : ℝ => (C.e (C.coord (σ 0), s • C.velocity σ 0)).2) 0 :=
        continuousAt_snd.comp (ContinuousAt.comp (g := C.e) (f := fun s : ℝ => (C.coord (σ 0), s • C.velocity σ 0)) k1
          (by fun_prop))
      exact k2.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => C.coord (σ s)) (𝓝[>] 0) (𝓝 (C.coord (σ 0))) :=
      (C.contDiffAt_ray hσ hm hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h2.congr' ?_) h1
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs using pos hσ hm s hs.1 hs.2
  · exact pos hσ hm s h hs.2

theorem velocity_eq_axis {r : ℝ} (hσ : IsRay σ (-r) r) (hm : ∀ s ∈ Icc (-r) r, σ s ∈ ball q C.r)
    (h0 : (C.coord (σ 0), (0 : E)) ∈ C.e.source) (hs : s ∈ Ioo (-r) r)
    (h : (C.coord (σ 0), s • C.velocity σ 0) ∈ C.e.source) :
    C.velocity σ s = C.axisVelocity (C.coord (σ 0), C.velocity σ 0) s := by
  refine HasDerivAt.unique (C.hasDerivAt_ray hσ hm hs) ((C.hasDerivAt_axis h).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using C.coord_eq_axis hσ hm h0 ht

/-- The first variation of the distance between two points of a ray. -/
theorem fderiv_sqDist_ray {r : ℝ} (hσ : IsRay σ (-r) r) (hm : ∀ s ∈ Icc (-r) r, σ s ∈ ball q C.r)
    (hs : s ∈ Ioo (-r) r) (ht : t ∈ Ioo (-r) r) {w w' : E} (hw : C.g (C.coord (σ s)) (C.velocity σ s) w = 0)
    (hw' : C.g (C.coord (σ t)) (C.velocity σ t) w' = 0) :
    fderiv ℝ C.sqDist (C.coord (σ s), C.coord (σ t)) (w, w') = 0 := by
  have hI : ∀ {s}, s ∈ Ioo (-r) r → σ s ∈ ball q C.r := fun h => hm _ (Ioo_subset_Icc_self h)
  have hd : ∀ {s t}, s ∈ Ioo (-r) r → t ∈ Ioo (-r) r → HasFDerivAt C.sqDist
      (Segments.sqDeriv C.g C.S C.e (C.coord (σ s), C.coord (σ t))) (C.coord (σ s), C.coord (σ t)) := fun hs ht =>
    C.segments.hasFDerivAt_sq_dist C.metric C.contDiffOn (C.near₂ _ (hI hs) _ (hI ht)) (C.near _ (hI hs)).2
  have key : ∀ {s t w w'}, s ∈ Ioo (-r) r → t ∈ Ioo (-r) r → C.g (C.coord (σ s)) (C.velocity σ s) w = 0 →
      C.g (C.coord (σ t)) (C.velocity σ t) w' = 0 → s < t →
      fderiv ℝ C.sqDist (C.coord (σ s), C.coord (σ t)) (w, w') = 0 := by
    intro s t w w' hs ht hw hw' hst
    obtain ⟨h1, h2⟩ := C.velocity_ends hσ hm hs ht hst
    have h3 : dist (σ s) (σ t) = t - s := by
      rw [hσ s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht), abs_of_pos (sub_pos.2 hst)]
    have h4 : (2 / (t - s)) ≠ 0 := (div_pos two_pos (sub_pos.2 hst)).ne'
    rw [Segments.firstVelocity, C.symm_coord (hI hs), C.symm_coord (hI ht), h3] at h1
    rw [Segments.lastVelocity, C.symm_coord (hI hs), C.symm_coord (hI ht), h3] at h2
    rw [← h1, map_smul, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right h4] at hw
    rw [← h2, map_smul, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right h4] at hw'
    rw [(hd hs ht).fderiv]
    simp [Segments.sqDeriv, hw, hw']
  rcases lt_trichotomy s t with h | rfl | h
  · exact key hs ht hw hw' h
  · have h1 := C.near₂ _ (hI hs) _ (hI hs)
    have h2 := (C.segments.rest _ (C.e.map_target h1) (by rw [C.e.right_inv h1])).2
    rw [(hd hs hs).fderiv]
    have h3 : C.S (C.e.symm (C.coord (σ s), C.coord (σ s))) = 0 := h2
    rw [Segments.sqDeriv, h3]; simp
  · have h1 : HasFDerivAt (fun z : E × E => C.sqDist z.swap) ((fderiv ℝ C.sqDist (C.coord (σ t), C.coord (σ s))).comp
        (ContinuousLinearEquiv.prodComm ℝ E E : E × E →L[ℝ] E × E)) (C.coord (σ s), C.coord (σ t)) :=
      HasFDerivAt.comp (g := C.sqDist) (f := Prod.swap) (C.coord (σ s), C.coord (σ t))
        (hd ht hs).differentiableAt.hasFDerivAt (ContinuousLinearEquiv.prodComm ℝ E E).hasFDerivAt
    rw [funext C.sqDist_swap] at h1
    rw [h1.fderiv]
    simpa using key ht hs hw' hw h

/-- What the coordinates close to a geodesic use about it. -/
theorem exists_axis : ∃ r > 0, ∀ x ∈ ball q r, ∀ v, C.g (C.coord x) v v = 1 →
    (C.axis (C.coord x, v) 0 = C.coord x ∧ C.axisVelocity (C.coord x, v) 0 = v) ∧ ∀ s ∈ Ioo (-r) r, ∀ t ∈ Ioo (-r) r,
    C.sqDist (C.axis (C.coord x, v) s, C.axis (C.coord x, v) t) = (s - t) ^ 2 ∧
    C.g (C.axis (C.coord x, v) s) (C.axisVelocity (C.coord x, v) s) (C.axisVelocity (C.coord x, v) s) = 1 ∧
    ∀ w w', C.g (C.axis (C.coord x, v) s) (C.axisVelocity (C.coord x, v) s) w = 0 →
      C.g (C.axis (C.coord x, v) t) (C.axisVelocity (C.coord x, v) t) w' = 0 →
      fderiv ℝ C.sqDist (C.axis (C.coord x, v) s, C.axis (C.coord x, v) t) (w, w') = 0 := by
  obtain ⟨r₀, hr₀, h⟩ := C.exists_rayFrom
  refine ⟨r₀, hr₀, fun x hx v hv => ?_⟩
  obtain ⟨hσ, hm, h0, h1, -⟩ := h x hx r₀ hr₀ le_rfl v hv
  have hsrc : ∀ s ∈ Ioo (-r₀) r₀, s ≠ 0 → (C.coord x, s • v) ∈ C.e.source := fun s hs hs0 => by
    rcases lt_or_gt_of_ne hs0 with h2 | h2
    · have := (h x hx (-s) (by linarith) (by linarith [hs.1]) (-v) (by simpa using hv)).2.2.2.2
      rwa [neg_smul_neg] at this
    · exact (h x hx s h2 hs.2.le v hv).2.2.2.2
  have hsrc0 : (C.coord x, (0 : E)) ∈ C.e.source := by
    have h2 := C.near₂ x (h0 ▸ hm 0 ⟨by linarith, hr₀.le⟩) x (h0 ▸ hm 0 ⟨by linarith, hr₀.le⟩)
    have h3 := C.e.map_target h2
    have h4 := (C.segments.rest _ h3 (by rw [C.e.right_inv h2])).1
    rw [C.e.right_inv h2] at h4
    rwa [h4] at h3
  have hsrc' : ∀ s ∈ Ioo (-r₀) r₀, (C.coord x, s • v) ∈ C.e.source := fun s hs => by
    rcases eq_or_ne s 0 with rfl | h2
    · rwa [zero_smul]
    · exact hsrc s hs h2
  have e1 : ∀ s ∈ Ioo (-r₀) r₀, C.axis (C.coord x, v) s = C.coord (C.rayFrom x r₀ v s) := fun s hs => by
    have := C.coord_eq_axis hσ hm (by rwa [h0]) hs
    rwa [h0, h1, eq_comm] at this
  have e2 : ∀ s ∈ Ioo (-r₀) r₀, C.axisVelocity (C.coord x, v) s = C.velocity (C.rayFrom x r₀ v) s := fun s hs => by
    have := C.velocity_eq_axis hσ hm (by rwa [h0]) hs (by rw [h0, h1]; exact hsrc' s hs)
    rwa [h0, h1, eq_comm] at this
  have hI : ∀ s ∈ Ioo (-r₀) r₀, C.rayFrom x r₀ v s ∈ ball q C.r := fun s hs => hm s (Ioo_subset_Icc_self hs)
  have m0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  refine ⟨⟨by rw [e1 0 m0, h0], by rw [e2 0 m0, h1]⟩, fun s hs t ht => ?_⟩
  rw [e1 s hs, e1 t ht, e2 s hs, e2 t ht]
  refine ⟨?_, C.speed_ray hσ hm hs, fun w w' hw hw' => C.fderiv_sqDist_ray hσ hm hs ht hw hw'⟩
  rw [sqDist, C.symm_coord (hI s hs), C.symm_coord (hI t ht), hσ s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht),
    sq_abs]
  ring

end RayChart

end PhysicalMemory
