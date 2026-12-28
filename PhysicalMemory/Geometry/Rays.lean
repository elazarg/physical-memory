module

public import PhysicalMemory.Geometry.Clock

/-!
# Rays

A ray is a path of unit speed that is a shortest path. We collect what the coordinates of `Segments` say about the
short rays close to a point `q` of a Riemannian manifold. The rays are twice continuously differentiable in the chart.
Two rays with the same position and velocity at one time agree near it. There is a ray through `q` in every direction.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff

/-- `σ` is a shortest path of unit speed on the times between `a` and `b`. -/
def IsRay {X : Type*} [MetricSpace X] (σ : ℝ → X) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (σ s) (σ t) = |t - s|

theorem IsRay.mono {X : Type*} [MetricSpace X] {σ : ℝ → X} {a b a' b' : ℝ} (h : IsRay σ a b) (ha : a ≤ a')
    (hb : b' ≤ b) : IsRay σ a' b' := fun s hs t ht =>
  h s ⟨ha.trans hs.1, hs.2.trans hb⟩ t ⟨ha.trans ht.1, ht.2.trans hb⟩

theorem IsRay.continuousOn {X : Type*} [MetricSpace X] {σ : ℝ → X} {a b : ℝ} (h : IsRay σ a b) :
    ContinuousOn σ (Icc a b) :=
  LipschitzOnWith.continuousOn (K := 1) (.of_dist_le_mul fun s hs t ht => by
    rw [h s hs t ht, dist_comm, Real.dist_eq, NNReal.coe_one, one_mul])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinates for the short paths close to a point `q`. -/
structure RayChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    (q : X) where
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  R : ℝ
  K : ℝ
  S : E × E → C(Times, E)
  e : OpenPartialHomeomorph (E × E) (E × E)
  /-- Points this close to `q` are in the domain of all coordinates. -/
  r : ℝ
  R_pos : 0 < R
  r_pos : 0 < r
  subset : ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target
  /-- The orders of differentiability are what `Adapted.lean` needs for a form that is twice continuously
  differentiable. -/
  contDiffOn_high : ContDiffOn ℝ 6 g (ball (extChartAt 𝓘(ℝ, E) q q) R)
  metric : LocalMetric (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) g g'
    (extChartAt 𝓘(ℝ, E) q q) R K
  segments_high : Segments (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b))
    (extChartAt 𝓘(ℝ, E) q q) R S e 5
  near : ∀ x ∈ ball q r, x ∈ (extChartAt 𝓘(ℝ, E) q).source ∧ extChartAt 𝓘(ℝ, E) q x ∈ ball (extChartAt 𝓘(ℝ, E) q q) R
  near₂ : ∀ x ∈ ball q r, ∀ y ∈ ball q r, (extChartAt 𝓘(ℝ, E) q x, extChartAt 𝓘(ℝ, E) q y) ∈ e.target

theorem exists_rayChart_local [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (q : X) : ∃ C : RayChart E q, IsForm q C.g := by
  obtain ⟨g, g', R, K, S, e, hg, hR, hT, H, P⟩ := exists_chart_segments_local (E := E) q (n := 5) (by norm_num)
  have h0 : (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q q) ∈ e.target := by
    rw [← P.apply_rest]; exact e.map_source P.mem_source
  have hc := continuousAt_extChartAt (I := 𝓘(ℝ, E)) q
  have h1 : (fun z : X × X => (extChartAt 𝓘(ℝ, E) q z.1, extChartAt 𝓘(ℝ, E) q z.2)) ⁻¹' e.target ∈ 𝓝 (q, q) :=
    ((hc.comp (f := Prod.fst) (x := (q, q)) continuousAt_fst).prodMk
      (hc.comp (f := Prod.snd) (x := (q, q)) continuousAt_snd)).preimage_mem_nhds (e.open_target.mem_nhds h0)
  rw [nhds_prod_eq, mem_prod_self_iff] at h1
  obtain ⟨U, hU, hU'⟩ := h1
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q)
    (hc.preimage_mem_nhds (ball_mem_nhds _ hR))))
  exact ⟨⟨g, g', R, K, S, e, r, hR, hr, hT,
    (hg.contDiffOn.mono hT).of_le (WithTop.coe_le_coe.2 (le_top : (6 : ℕ∞) ≤ ⊤)), H, P, fun x hx => (hr' hx).2,
    fun x hx y hy => hU' (mk_mem_prod (hr' hx).1 (hr' hy).1)⟩, hg⟩

theorem exists_rayChart [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [CompactSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (q : X) : ∃ C : RayChart E q, IsForm q C.g :=
  exists_rayChart_local (E := E) q

namespace RayChart

variable [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q)
  {σ σ₁ : ℝ → X} {a b s t τ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem contDiffOn : ContDiffOn ℝ 2 C.g (ball (extChartAt 𝓘(ℝ, E) q q) C.R) :=
  C.contDiffOn_high.of_le (by norm_num)

omit [FiniteDimensional ℝ E] in
theorem segments : Segments (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b))
    (extChartAt 𝓘(ℝ, E) q q) C.R C.S C.e 1 := C.segments_high.of_le le_rfl (by norm_num)

/-- The position in the chart. -/
noncomputable def coord (_ : RayChart E q) (x : X) : E := extChartAt 𝓘(ℝ, E) q x

/-- The velocity in the chart. -/
noncomputable def velocity (C : RayChart E q) (σ : ℝ → X) (t : ℝ) : E := deriv (fun s => C.coord (σ s)) t

omit [FiniteDimensional ℝ E] in
theorem symm_coord {x : X} (hx : x ∈ ball q C.r) : (extChartAt 𝓘(ℝ, E) q).symm (C.coord x) = x :=
  (extChartAt 𝓘(ℝ, E) q).left_inv (C.near x hx).1

omit [FiniteDimensional ℝ E] in
theorem coord_inj {x y : X} (hx : x ∈ ball q C.r) (hy : y ∈ ball q C.r) (h : C.coord x = C.coord y) : x = y := by
  rw [← C.symm_coord hx, h, C.symm_coord hy]

omit [FiniteDimensional ℝ E] in
theorem center_mem : q ∈ ball q C.r := mem_ball_self C.r_pos

/-- A ray as a shortest path in the chart. -/
theorem exists_path (hσ : IsRay σ a b) (hab : a < b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) : ∃ γ p : ℝ → E,
    IsShortest (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b))
      (extChartAt 𝓘(ℝ, E) q q) C.R γ (b - a) ∧ Continuous p ∧ (∀ t, HasDerivAt γ (p t) t) ∧
    ∀ s ∈ Icc a b, C.coord (σ s) = γ (s - a) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h1 : ∀ t ∈ Icc 0 (b - a), a + t ∈ Icc a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : IsShortest (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b))
      (extChartAt 𝓘(ℝ, E) q q) C.R (fun t => C.coord (σ (a + t))) (b - a) := by
    refine ⟨sub_pos.2 hab, fun t ht => (C.near _ (hm _ (h1 t ht))).2, fun s hs t ht hst => ?_⟩
    rw [C.symm_coord (hm _ (h1 s hs)), C.symm_coord (hm _ (h1 t ht)), hσ _ (h1 s hs) _ (h1 t ht),
      abs_of_nonneg (by linarith)]
    ring
  obtain ⟨γ, p, hp, hd, he⟩ := C.metric.exists_deriv hc
  refine ⟨γ, p, hc.congr he, hp, hd, fun s hs => ?_⟩
  rw [he ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  beta_reduce
  rw [add_sub_cancel]

/-- Rays are smooth, and their velocity is that of the path in the chart. -/
theorem contDiffAt_ray (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) (ht : t ∈ Ioo a b) :
    ContDiffAt ℝ 2 (fun s => C.coord (σ s)) t := by
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path hσ (ht.1.trans ht.2) hm
  have h5 := (C.metric.contDiffOn_path C.contDiffOn h1 h2 h3).contDiffAt
    (isOpen_Ioo.mem_nhds (show t - a ∈ Ioo 0 (b - a) from ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  refine (ContDiffAt.comp (g := γ) (f := fun s => s - a) t h5 (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using h4 s hs

theorem hasDerivAt_ray (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => C.coord (σ s)) (C.velocity σ t) t :=
  ((C.contDiffAt_ray hσ hm ht).differentiableAt two_ne_zero).hasDerivAt

omit [FiniteDimensional ℝ E] in
theorem velocity_eq (ha : a < b) {γ p : ℝ → E} (h3 : ∀ t, HasDerivAt γ (p t) t)
    (h4 : ∀ s ∈ Icc a b, C.coord (σ s) = γ (s - a)) (ht : t ∈ Icc a b)
    (hd : HasDerivAt (fun s => C.coord (σ s)) (C.velocity σ t) t) : C.velocity σ t = p (t - a) := by
  have h5 : HasDerivWithinAt (fun s => C.coord (σ s)) (p (t - a)) (Icc a b) t := by
    have h6 : HasDerivAt (fun s => γ (s - a)) (p (t - a)) t := (h3 (t - a)).comp_sub_const t a
    exact h6.hasDerivWithinAt.congr h4 (h4 t ht)
  exact (uniqueDiffOn_Icc ha t ht).eq_deriv _ hd.hasDerivWithinAt h5

theorem speed_ray (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) (ht : t ∈ Ioo a b) :
    C.g (C.coord (σ t)) (C.velocity σ t) (C.velocity σ t) = 1 := by
  have hab := ht.1.trans ht.2
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path hσ hab hm
  have ht' := Ioo_subset_Icc_self ht
  rw [C.velocity_eq hab h3 h4 ht' (C.hasDerivAt_ray hσ hm ht), h4 t ht']
  exact C.metric.speed h1 h2 h3 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The velocities at two times are those of `Segments`. -/
theorem velocity_ends (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hst : s < t) :
    Segments.firstVelocity (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
        (C.coord (σ s), C.coord (σ t)) = C.velocity σ s ∧
      Segments.lastVelocity (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
        (C.coord (σ s), C.coord (σ t)) = C.velocity σ t := by
  have hsub : ∀ r ∈ Icc s t, σ r ∈ ball q C.r := fun r hr => hm r ⟨hs.1.le.trans hr.1, hr.2.trans ht.2.le⟩
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path (hσ.mono hs.1.le ht.2.le) hst hsub
  have m0 : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have m1 : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have e0 := h4 s m0
  have e1 := h4 t m1
  rw [sub_self] at e0
  have hℓ : 0 < t - s := sub_pos.2 hst
  have hd : dist (σ s) (σ t) = t - s := by
    rw [hσ s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht), abs_of_pos hℓ]
  obtain ⟨-, h5⟩ := C.segments.unique h1 h2 h3 (by rw [← e0, ← e1]; exact C.near₂ _ (hsub s m0) _ (hsub t m1))
  rw [← e0, ← e1] at h5
  have v0 := C.velocity_eq hst h3 h4 m0 (C.hasDerivAt_ray hσ hm hs)
  have v1 := C.velocity_eq hst h3 h4 m1 (C.hasDerivAt_ray hσ hm ht)
  rw [sub_self] at v0
  constructor
  · rw [Segments.firstVelocity, h5, v0]
    rw [C.symm_coord (hsub s m0), C.symm_coord (hsub t m1), hd]
    change (2 / (t - s)) • ((t - s) / 2) • p ((t - s) / 2 * (-1) + (t - s) / 2) = _
    rw [smul_smul, show 2 / (t - s) * ((t - s) / 2) = 1 by field_simp, one_smul]
    congr 1; ring
  · rw [Segments.lastVelocity, h5, v1]
    rw [C.symm_coord (hsub s m0), C.symm_coord (hsub t m1), hd]
    change (2 / (t - s)) • ((t - s) / 2) • p ((t - s) / 2 * 1 + (t - s) / 2) = _
    rw [smul_smul, show 2 / (t - s) * ((t - s) / 2) = 1 by field_simp, one_smul]
    congr 1; ring

/-- A short ray has its ends at the values of `C.e` for its position and velocity in the middle. -/
theorem symm_middle {ε : ℝ} (hε : 0 < ε) (hσ : IsRay σ (τ - ε) (τ + ε))
    (hm : ∀ s ∈ Icc (τ - ε) (τ + ε), σ s ∈ ball q C.r) :
    (C.coord (σ (τ - ε)), C.coord (σ (τ + ε))) ∈ C.e.target ∧
      C.e.symm (C.coord (σ (τ - ε)), C.coord (σ (τ + ε))) = (C.coord (σ τ), ε • C.velocity σ τ) := by
  have hlt : τ - ε < τ + ε := by linarith
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path hσ hlt hm
  have e0 := h4 (τ - ε) ⟨le_rfl, hlt.le⟩
  have e1 := h4 (τ + ε) ⟨hlt.le, le_rfl⟩
  have em := h4 τ ⟨by linarith, by linarith⟩
  rw [sub_self] at e0
  have ht : (C.coord (σ (τ - ε)), C.coord (σ (τ + ε))) ∈ C.e.target :=
    C.near₂ _ (hm _ ⟨le_rfl, hlt.le⟩) _ (hm _ ⟨hlt.le, le_rfl⟩)
  refine ⟨ht, ?_⟩
  obtain ⟨h5, -⟩ := C.segments.unique h1 h2 h3 (by rw [← e0, ← e1]; exact ht)
  have hv := C.velocity_eq hlt h3 h4 (t := τ) ⟨by linarith, by linarith⟩
    (C.hasDerivAt_ray hσ hm ⟨by linarith, by linarith⟩)
  rw [e0, e1, h5, em, hv]
  rw [show (τ + ε - (τ - ε)) / 2 = ε by ring, show τ - (τ - ε) = ε by ring]

/-- Rays with the same position and velocity at one time are equal close to it. -/
theorem eq_of_velocity_eq {r : ℝ} (hσ : IsRay σ (τ - r) (τ + r)) (hσ₁ : IsRay σ₁ (τ - r) (τ + r))
    (hm : ∀ s ∈ Icc (τ - r) (τ + r), σ s ∈ ball q C.r) (hm₁ : ∀ s ∈ Icc (τ - r) (τ + r), σ₁ s ∈ ball q C.r)
    (h0 : σ τ = σ₁ τ) (h : C.velocity σ τ = C.velocity σ₁ τ) : EqOn σ σ₁ (Icc (τ - r) (τ + r)) := by
  -- the middle of a short piece
  have key : ∀ {σ : ℝ → X}, IsRay σ (τ - r) (τ + r) → (∀ s ∈ Icc (τ - r) (τ + r), σ s ∈ ball q C.r) →
      ∀ ε, 0 < ε → ε ≤ r → (C.coord (σ (τ - ε)), C.coord (σ (τ + ε))) ∈ C.e.target ∧
        C.e.symm (C.coord (σ (τ - ε)), C.coord (σ (τ + ε))) = (C.coord (σ τ), ε • C.velocity σ τ) :=
    fun hσ hm ε hε hεr => C.symm_middle hε (hσ.mono (by linarith) (by linarith)) fun s hs =>
      hm s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have pair : ∀ ε, 0 < ε → ε ≤ r → σ (τ - ε) = σ₁ (τ - ε) ∧ σ (τ + ε) = σ₁ (τ + ε) := by
    intro ε hε hεr
    obtain ⟨t1, k1⟩ := key hσ hm ε hε hεr
    obtain ⟨t2, k2⟩ := key hσ₁ hm₁ ε hε hεr
    have h1 := C.e.symm.injOn t1 t2 (k1.trans (by rw [k2, h0, h]))
    have a1 : τ - ε ∈ Icc (τ - r) (τ + r) := ⟨by linarith, by linarith⟩
    have a2 : τ + ε ∈ Icc (τ - r) (τ + r) := ⟨by linarith, by linarith⟩
    exact ⟨C.coord_inj (hm _ a1) (hm₁ _ a1) (congrArg Prod.fst h1),
      C.coord_inj (hm _ a2) (hm₁ _ a2) (congrArg Prod.snd h1)⟩
  intro s hs
  rcases lt_trichotomy s τ with hlt | rfl | hlt
  · have := (pair (τ - s) (by linarith) (by linarith [hs.1])).1
    rwa [sub_sub_cancel] at this
  · exact h0
  · have := (pair (s - τ) (by linarith) (by linarith [hs.2])).2
    rwa [add_sub_cancel] at this

/-- The ray through `x` in the direction `v`, for the times from `-r` to `r`. -/
noncomputable def rayFrom (C : RayChart E q) (x : X) (r : ℝ) (v : E) (s : ℝ) : X :=
  (extChartAt 𝓘(ℝ, E) q).symm (position C.S (C.coord x, r • v) (s / r))

/-- The ray through `q` in the direction `v`, for the times from `-r` to `r`. -/
noncomputable abbrev ray (C : RayChart E q) (r : ℝ) (v : E) : ℝ → X := C.rayFrom q r v

/-- The points close to `q` have rays of a common length in all directions. -/
theorem exists_rayFrom : ∃ r₀ > 0, ∀ x ∈ ball q r₀, ∀ r, 0 < r → r ≤ r₀ → ∀ v, C.g (C.coord x) v v = 1 →
    IsRay (C.rayFrom x r v) (-r) r ∧ (∀ s ∈ Icc (-r) r, C.rayFrom x r v s ∈ ball q C.r) ∧ C.rayFrom x r v 0 = x ∧
      C.velocity (C.rayFrom x r v) 0 = v ∧ (C.coord x, r • v) ∈ C.e.source := by
  have hK := C.metric.one_le
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 (C.e.open_source.mem_nhds C.segments.mem_source)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (continuousAt_extChartAt (I := 𝓘(ℝ, E)) q) δ hδ
  refine ⟨min (min (δ / (2 * C.K)) (C.r / 2)) η, lt_min (lt_min (by positivity) (by linarith [C.r_pos])) hη,
    fun x hx r hr hrr' v hv => ?_⟩
  have hrr := hrr'.trans (min_le_left _ _)
  have hxr : dist x q < C.r / 2 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxm : x ∈ ball q C.r := hxr.trans (by linarith [C.r_pos])
  have hq0 : C.coord x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := (C.near x hxm).2
  have hvK : ‖v‖ ≤ C.K := by
    have h1 := C.metric.lower _ hq0 v
    rw [hv, mul_one] at h1
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith
  have hsrc : (C.coord x, r • v) ∈ C.e.source := by
    refine hδ' ?_
    rw [mem_ball, Prod.dist_eq]
    refine max_lt (hη' (hx.trans_le (min_le_right _ _))) ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    have h1 : r ≤ δ / (2 * C.K) := hrr.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : r * ‖v‖ ≤ r * C.K := by gcongr
    linarith
  set w : E × E := (C.coord x, r • v) with hw
  have hv0 : v ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have hne : (C.e w).1 ≠ (C.e w).2 := fun h => by
    have h1 := congrArg Prod.snd (C.segments.rest w hsrc h).1
    exact smul_ne_zero hr.ne' hv0 h1
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.segments.path w hsrc hne
  set ℓ := dist ((extChartAt 𝓘(ℝ, E) q).symm (C.e w).1) ((extChartAt 𝓘(ℝ, E) q).symm (C.e w).2)
  have hℓ : ℓ = 2 * r := by
    have h5 := C.segments.speed C.metric hsrc hne (t := 0) (by norm_num)
    rw [C.segments.middle w hsrc, position, intervalIntegral.integral_same, add_zero] at h5
    simp only [hw, map_smul, smul_apply, smul_eq_mul, hv] at h5
    have h6 : (2 * r) ^ 2 = ℓ ^ 2 := by rw [← h5]; ring
    exact ((pow_left_inj₀ (by positivity) h1.pos.le two_ne_zero).1 h6).symm
  have hpos : ∀ s ∈ Icc (-r) r, C.rayFrom x r v s = (extChartAt 𝓘(ℝ, E) q).symm (γ (s + r)) := fun s hs => by
    have h5 : s / r ∈ Icc (-1 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ hr]; linarith [hs.1], by rw [div_le_iff₀ hr]; linarith [hs.2]⟩
    rw [rayFrom, (h4 _ h5).1, hℓ]
    congr 2; field_simp
  have hray : IsRay (C.rayFrom x r v) (-r) r := by
    have key : ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r, s ≤ t → dist (C.rayFrom x r v s) (C.rayFrom x r v t) = t - s :=
      fun s hs t ht hst => by
        rw [hpos s hs, hpos t ht]
        have := h1.dist (s + r) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t + r)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
        exact this.trans (by ring)
    intro s hs t ht
    rcases le_total s t with h | h
    · rw [key s hs t ht h, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, key t ht s hs h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  have m0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have h0 : C.rayFrom x r v 0 = x := by
    rw [rayFrom, zero_div, position, intervalIntegral.integral_same, add_zero]
    exact C.symm_coord hxm
  have hmem : ∀ s ∈ Icc (-r) r, C.rayFrom x r v s ∈ ball q C.r := fun s hs => by
    have h5 := hray s hs 0 m0
    rw [h0, zero_sub, abs_neg] at h5
    have h6 : r ≤ C.r / 2 := hrr.trans (min_le_right _ _)
    have h7 : |s| ≤ r := abs_le.2 ⟨hs.1, hs.2⟩
    exact (dist_triangle _ x q).trans_lt (by linarith)
  refine ⟨hray, hmem, h0, ?_, hsrc⟩
  have h5 : ∀ s ∈ Icc (-r) r, C.coord (C.rayFrom x r v s) = γ (s - -r) := fun s hs => by
    rw [hpos s hs, sub_neg_eq_add]
    exact (extChartAt 𝓘(ℝ, E) q).right_inv (C.subset (h1.mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  rw [C.velocity_eq (by linarith) h3 h5 m0 (C.hasDerivAt_ray hray hmem ⟨by linarith, hr⟩)]
  have h6 := (h4 0 (by norm_num)).2
  rw [C.segments.middle w hsrc, hℓ] at h6
  rw [show 2 * r / 2 * 0 + 2 * r / 2 = 0 - -r by ring, show 2 * r / 2 = r by ring] at h6
  exact (smul_right_injective E hr.ne' h6).symm

theorem exists_ray : ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ v, C.g (C.coord q) v v = 1 →
    IsRay (C.ray r v) (-r) r ∧ (∀ s ∈ Icc (-r) r, C.ray r v s ∈ ball q C.r) ∧ C.ray r v 0 = q ∧
      C.velocity (C.ray r v) 0 = v ∧ (C.coord q, r • v) ∈ C.e.source := by
  obtain ⟨r₀, h0, h⟩ := C.exists_rayFrom
  exact ⟨r₀, h0, h q (mem_ball_self h0)⟩

omit [FiniteDimensional ℝ E] in
/-- The rays depend continuously on the direction. -/
theorem continuousOn_ray {r : ℝ} {T : Set E} (hT : ∀ v ∈ T, (C.coord q, r • v) ∈ C.e.source ∧
    ∀ s ∈ Icc (-r) r, C.ray r v s ∈ ball q C.r) (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc (-r) r) :
    ContinuousOn (fun v => C.coord (C.ray r v s)) T := by
  have h5 : s / r ∈ Icc (-1 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ hr]; linarith [hs.1], by rw [div_le_iff₀ hr]; linarith [hs.2]⟩
  have h1 : ContinuousOn (fun v => C.S (C.coord q, r • v)) T :=
    C.segments.contDiffOn_velocity.continuousOn.comp (by fun_prop) fun v hv => (hT v hv).1
  have h2 : ContinuousOn (fun v => position C.S (C.coord q, r • v) (s / r)) T :=
    continuousOn_const.add (((ContinuousMap.evalCLM ℝ (⟨s / r, h5⟩ : Times)).comp
      (primitive E)).continuous.comp_continuousOn h1)
  refine h2.congr fun v hv => ?_
  have h3 := (hT v hv).1
  refine (extChartAt 𝓘(ℝ, E) q).right_inv ?_
  by_cases hne : (C.e (C.coord q, r • v)).1 = (C.e (C.coord q, r • v)).2
  · obtain ⟨h6, h7⟩ := C.segments.rest _ h3 hne
    have h8 : position C.S (C.coord q, r • v) (s / r) = C.coord q := by
      rw [position, h7]; simp [extend]
    rw [h8]; exact C.subset (C.near q C.center_mem).2
  · exact C.subset (C.segments.mem_ball h3 hne h5)

end RayChart

end PhysicalMemory
