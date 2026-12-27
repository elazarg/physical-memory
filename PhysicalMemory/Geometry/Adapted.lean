module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import PhysicalMemory.Geometry.Axis
public import PhysicalMemory.Geometry.Taylor

/-!
# Coordinates adapted to a geodesic

The coordinates `(s, z)` of a point close to a geodesic are the time `s` on the geodesic and a vector `z`, which gives
the displacement from the geodesic at this time, orthogonally to it. The square of the distance between the points
`(s, z)` and `(s', z')` is `(s - s') ^ 2` plus a quadratic form in `(z, z')`. All of this depends differentiably on the
geodesic, which is given by its position and velocity at the time `0`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Bundle

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace RayChart

variable {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q) (A : F →L[ℝ] E)
  {v₀ : E} {s : ℝ} {θ : E × E}

/-- The part of `w` that is orthogonal to the geodesic at the time `s`. -/
noncomputable def normalPart (θ : E × E) (s : ℝ) (w : E) : E :=
  w - C.g (C.axis θ s) (C.axisVelocity θ s) w • C.axisVelocity θ s

/-- The point with the coordinates `(s, z)`. -/
noncomputable def point (θ : E × E) (s : ℝ) (z : F) : E := C.axis θ s + C.normalPart θ s (A z)

theorem normalPart_smul (τ : ℝ) (w : E) : C.normalPart θ s (τ • w) = τ • C.normalPart θ s w := by
  simp only [normalPart, map_smul, smul_eq_mul, smul_sub, smul_smul]

theorem point_smul (τ : ℝ) (z : F) : C.point A θ s (τ • z) = C.axis θ s + τ • C.normalPart θ s (A z) := by
  rw [point, map_smul, normalPart_smul]

theorem point_zero : C.point A θ s 0 = C.axis θ s := by simp [point, normalPart]

theorem normalPart_orthogonal (h : C.g (C.axis θ s) (C.axisVelocity θ s) (C.axisVelocity θ s) = 1) (w : E) :
    C.g (C.axis θ s) (C.axisVelocity θ s) (C.normalPart θ s w) = 0 := by
  rw [normalPart, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]

/-- The two points with the coordinates `(s, z)` and `(s', z')`. -/
noncomputable def points (x : ((E × E) × (ℝ × ℝ)) × (F × F)) : E × E :=
  (C.point A x.1.1 x.1.2.1 x.2.1, C.point A x.1.1 x.1.2.2 x.2.2)

/-- The quadratic form in the square of the distance. -/
noncomputable def form (x : ((E × E) × (ℝ × ℝ)) × (F × F)) : F × F →L[ℝ] F × F →L[ℝ] ℝ :=
  remainder (fun x => C.sqDist (C.points A x)) x

/-- The coordinates of `q`, for the geodesic with the velocity `v₀` at `q`. -/
noncomputable abbrev base (F : Type) [NormedAddCommGroup F] (_ : RayChart E q) (v₀ : E) :
    ((E × E) × (ℝ × ℝ)) × (F × F) := (((extChartAt 𝓘(ℝ, E) q q, v₀), (0, 0)), 0)

theorem rest_mem : (extChartAt 𝓘(ℝ, E) q q, (0 : ℝ) • v₀) ∈ C.e.source := by
  rw [zero_smul]; exact C.segments.mem_source

theorem axis_base : C.axis (extChartAt 𝓘(ℝ, E) q q, v₀) 0 = extChartAt 𝓘(ℝ, E) q q := by
  rw [axis, zero_smul, C.segments.apply_rest]

theorem contDiffAt_axis : ContDiffAt ℝ 4 (fun y : (E × E) × ℝ => C.axis y.1 y.2)
    ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) := by
  have h1 : ContDiffAt ℝ 4 C.e (extChartAt 𝓘(ℝ, E) q q, (0 : ℝ) • v₀) :=
    (C.segments_high.contDiffOn.contDiffAt (C.e.open_source.mem_nhds C.rest_mem)).of_le (by norm_num)
  exact contDiffAt_snd.comp _ (ContDiffAt.comp ((extChartAt 𝓘(ℝ, E) q q, v₀), (0 : ℝ)) (g := C.e)
    (f := fun y : (E × E) × ℝ => (y.1.1, y.2 • y.1.2)) h1 (by fun_prop))

theorem contDiffAt_axisVelocity : ContDiffAt ℝ 4 (fun y : (E × E) × ℝ => C.axisVelocity y.1 y.2)
    ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) := by
  have h1 : ContDiffAt ℝ 4 (fderiv ℝ C.e) (extChartAt 𝓘(ℝ, E) q q, (0 : ℝ) • v₀) :=
    (C.segments_high.contDiffOn.contDiffAt (C.e.open_source.mem_nhds C.rest_mem)).fderiv_right (by norm_num)
  have h2 := ContDiffAt.comp ((extChartAt 𝓘(ℝ, E) q q, v₀), (0 : ℝ)) (g := fderiv ℝ C.e)
    (f := fun y : (E × E) × ℝ => (y.1.1, y.2 • y.1.2)) h1 (by fun_prop)
  exact contDiffAt_snd.comp _ (h2.clm_apply (by fun_prop : ContDiffAt ℝ 4 (fun y : (E × E) × ℝ => ((0 : E), y.1.2)) _))

theorem center_mem_ball : extChartAt 𝓘(ℝ, E) q q ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := mem_ball_self C.R_pos

theorem contDiffAt_point : ContDiffAt ℝ 4 (fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2)
    ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) := by
  have h1 : ContDiffAt ℝ 4 (fun y : (E × E) × (ℝ × F) => C.axis y.1 y.2.1) ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) :=
    ContDiffAt.comp (g := fun y : (E × E) × ℝ => C.axis y.1 y.2) (f := fun y : (E × E) × (ℝ × F) => (y.1, y.2.1)) _
      C.contDiffAt_axis (by fun_prop)
  have h2 : ContDiffAt ℝ 4 (fun y : (E × E) × (ℝ × F) => C.axisVelocity y.1 y.2.1)
      ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) :=
    ContDiffAt.comp (g := fun y : (E × E) × ℝ => C.axisVelocity y.1 y.2)
      (f := fun y : (E × E) × (ℝ × F) => (y.1, y.2.1)) _ C.contDiffAt_axisVelocity (by fun_prop)
  have h3 : ContDiffAt ℝ 4 C.g (C.axis (extChartAt 𝓘(ℝ, E) q q, v₀) 0) := by
    rw [axis_base]
    exact (C.contDiffOn_high.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).of_le (by norm_num)
  have h4 := ContDiffAt.comp (g := C.g) (f := fun y : (E × E) × (ℝ × F) => C.axis y.1 y.2.1)
    ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) h3 h1
  have h5 : ContDiffAt ℝ 4 (fun y : (E × E) × (ℝ × F) => A y.2.2) ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) := by fun_prop
  exact h1.add (h5.sub (((h4.clm_apply h2).clm_apply h5).smul h2))

theorem contDiffAt_sqDist : ContDiffAt ℝ 4 C.sqDist (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q q) := by
  have h1 := C.segments_high.contDiffOn_sq_dist_of C.metric (by exact_mod_cast C.contDiffOn_high)
  refine (h1.contDiffAt ((C.e.open_target.inter (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨?_, ?_⟩)).of_le
    (by norm_num)
  · exact C.near₂ q C.center_mem q C.center_mem
  · exact ⟨C.center_mem_ball, C.center_mem_ball⟩

theorem points_base : C.points A (C.base F v₀) = (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q q) := by
  simp only [points, Prod.fst_zero, Prod.snd_zero, point_zero, axis_base]

theorem contDiffAt_points : ContDiffAt ℝ 4 (C.points A) (C.base F v₀) :=
  (ContDiffAt.comp (g := fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2)
    (f := fun x : ((E × E) × (ℝ × ℝ)) × (F × F) => (x.1.1, (x.1.2.1, x.2.1))) (C.base F v₀) (C.contDiffAt_point A)
    (by fun_prop)).prodMk
  (ContDiffAt.comp (g := fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2)
    (f := fun x : ((E × E) × (ℝ × ℝ)) × (F × F) => (x.1.1, (x.1.2.2, x.2.2))) (C.base F v₀) (C.contDiffAt_point A)
    (by fun_prop))

theorem contDiffAt_sqDist_points : ContDiffAt ℝ 4 (fun x => C.sqDist (C.points A x)) (C.base F v₀) :=
  ContDiffAt.comp (g := C.sqDist) (C.base F v₀) (by rw [points_base]; exact C.contDiffAt_sqDist)
    (C.contDiffAt_points A)

variable [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ F] in
/-- The geodesics close to a given one, in the coordinates. -/
theorem eventually_axis : ∀ᶠ x : ((E × E) × (ℝ × ℝ)) × (F × F) in 𝓝 (C.base F v₀), C.g x.1.1.1 x.1.1.2 x.1.1.2 = 1 →
    C.sqDist (C.axis x.1.1 x.1.2.1, C.axis x.1.1 x.1.2.2) = (x.1.2.1 - x.1.2.2) ^ 2 ∧
    ∀ w w', fderiv ℝ C.sqDist (C.axis x.1.1 x.1.2.1, C.axis x.1.1 x.1.2.2)
      (C.normalPart x.1.1 x.1.2.1 w, C.normalPart x.1.1 x.1.2.2 w') = 0 := by
  obtain ⟨r, hr, h⟩ := C.exists_axis
  have h1 : ∀ᶠ x : ((E × E) × (ℝ × ℝ)) × (F × F) in 𝓝 (C.base F v₀), x.1.1.1 ∈ (extChartAt 𝓘(ℝ, E) q).target ∧
      (extChartAt 𝓘(ℝ, E) q).symm x.1.1.1 ∈ ball q r := by
    have k1 : Tendsto (fun x : ((E × E) × (ℝ × ℝ)) × (F × F) => x.1.1.1) (𝓝 (C.base F v₀))
        (𝓝 (extChartAt 𝓘(ℝ, E) q q)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
    have k2 : Tendsto (extChartAt 𝓘(ℝ, E) q).symm (𝓝 (extChartAt 𝓘(ℝ, E) q q)) (𝓝 q) := by
      have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) q).tendsto
      rwa [extChartAt_to_inv] at this
    exact (k1.eventually_mem (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) q)).and
      ((k2.comp k1).eventually_mem (ball_mem_nhds q hr))
  have h2 : ∀ᶠ x : ((E × E) × (ℝ × ℝ)) × (F × F) in 𝓝 (C.base F v₀), x.1.2.1 ∈ Ioo (-r) r ∧ x.1.2.2 ∈ Ioo (-r) r := by
    have m0 : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
    have k1 : Tendsto (fun x : ((E × E) × (ℝ × ℝ)) × (F × F) => x.1.2.1) (𝓝 (C.base F v₀)) (𝓝 0) :=
      (by fun_prop : Continuous _).tendsto' _ _ rfl
    have k2 : Tendsto (fun x : ((E × E) × (ℝ × ℝ)) × (F × F) => x.1.2.2) (𝓝 (C.base F v₀)) (𝓝 0) :=
      (by fun_prop : Continuous _).tendsto' _ _ rfl
    exact (k1.eventually_mem m0).and (k2.eventually_mem m0)
  filter_upwards [h1, h2] with x ⟨a1, a2⟩ ⟨a3, a4⟩ hx
  have e1 : C.coord ((extChartAt 𝓘(ℝ, E) q).symm x.1.1.1) = x.1.1.1 := (extChartAt 𝓘(ℝ, E) q).right_inv a1
  have k := (h _ a2 x.1.1.2 (by rwa [e1])).2
  rw [e1] at k
  obtain ⟨b1, b2, b3⟩ := k _ a3 _ a4
  exact ⟨b1, fun w w' => b3 _ _ (C.normalPart_orthogonal b2 w) (C.normalPart_orthogonal (k _ a4 _ a3).2.1 w')⟩

/-- The square of the distance is the one on the geodesic plus a quadratic form. -/
theorem exists_form [FiniteDimensional ℝ F] : ∃ ρ > 0, ∀ x ∈ ball (C.base F v₀) ρ, ContDiffAt ℝ 2 (C.form A) x ∧
    (C.g x.1.1.1 x.1.1.2 x.1.1.2 = 1 →
      C.sqDist (C.points A x) = (x.1.2.1 - x.1.2.2) ^ 2 + C.form A x x.2 x.2) := by
  have h1 := (C.contDiffAt_sqDist_points A (v₀ := v₀)).eventually (by norm_num)
  have h2 : ∀ᶠ x in 𝓝 (C.base F v₀), ContDiffAt ℝ 4 C.sqDist (C.points A x) :=
    (C.contDiffAt_points A).continuousAt.eventually
      (by rw [points_base]; exact C.contDiffAt_sqDist.eventually (by norm_num))
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and C.eventually_axis))
  have hf : ContDiffOn ℝ 4 (fun x => C.sqDist (C.points A x)) (ball (C.base F v₀) ρ) := fun x hx =>
    (h x hx).1.contDiffWithinAt
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (x.1, τ • x.2) ∈ ball (C.base F v₀) ρ := fun τ hτ => by
    rw [mem_ball, Prod.dist_eq] at hx ⊢
    refine max_lt ((le_max_left _ _).trans_lt hx) (lt_of_le_of_lt ?_ ((le_max_right _ _).trans_lt hx))
    simp only [dist_zero_right]
    rw [norm_smul, Real.norm_of_nonneg hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
  refine ⟨?_, fun hu => ?_⟩
  · exact_mod_cast contDiffAt_remainder (k := 2) isOpen_ball (by norm_num; exact hf) hseg
  · have h0 := hseg 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_smul] at h0
    obtain ⟨a1, a2, a3⟩ := h _ h0
    obtain ⟨b1, b2⟩ := a3 hu
    have e1 : C.points A (x.1, 0) = (C.axis x.1.1 x.1.2.1, C.axis x.1.1 x.1.2.2) := by
      simp only [points, Prod.fst_zero, Prod.snd_zero, point_zero]
    have h3 : fderiv ℝ (fun x => C.sqDist (C.points A x)) (x.1, 0) (0, x.2) = 0 := by
      have k1 : HasFDerivAt (fun τ : ℝ => (x.1, τ • x.2)) ((0 : ℝ →L[ℝ] (E × E) × (ℝ × ℝ)).prod
          (.toSpanSingleton ℝ x.2)) 0 :=
        (hasFDerivAt_const x.1 (0 : ℝ)).prodMk (ContinuousLinearMap.toSpanSingleton ℝ x.2).hasFDerivAt
      have k2 : HasFDerivAt (fun x => C.sqDist (C.points A x)) (fderiv ℝ (fun x => C.sqDist (C.points A x)) (x.1, 0))
          (x.1, (0 : ℝ) • x.2) := by rw [zero_smul]; exact (a1.differentiableAt (by norm_num)).hasFDerivAt
      have k3 := (HasFDerivAt.comp (0 : ℝ) k2 k1).hasDerivAt
      set w := C.normalPart x.1.1 x.1.2.1 (A x.2.1)
      set w' := C.normalPart x.1.1 x.1.2.2 (A x.2.2)
      set y := (C.axis x.1.1 x.1.2.1, C.axis x.1.1 x.1.2.2)
      have k4 : HasFDerivAt (fun τ : ℝ => y + τ • (w, w')) (.toSpanSingleton ℝ (w, w')) 0 :=
        (ContinuousLinearMap.toSpanSingleton ℝ (w, w')).hasFDerivAt.const_add y
      have k5 : HasFDerivAt C.sqDist (fderiv ℝ C.sqDist y) (y + (0 : ℝ) • (w, w')) := by
        rw [zero_smul, add_zero]; rw [e1] at a2; exact (a2.differentiableAt (by norm_num)).hasFDerivAt
      have k6 := (HasFDerivAt.comp (0 : ℝ) k5 k4).hasDerivAt
      have k7 : ((fun x => C.sqDist (C.points A x)) ∘ fun τ : ℝ => (x.1, τ • x.2)) =
          C.sqDist ∘ fun τ : ℝ => y + τ • (w, w') := funext fun τ => by
        simp only [Function.comp_apply, points, Prod.smul_fst, Prod.smul_snd, point_smul]; rfl
      rw [k7] at k3
      have k8 := k3.unique k6
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] at k8
      rw [k8]; exact b2 _ _
    have h4 := eq_add_remainder isOpen_ball (hf.of_le (by norm_num)) hseg
    rw [h3, add_zero, e1, b1] at h4
    exact h4

/-- The geodesic at the time `0`. -/
theorem axis_start (hv : C.g (extChartAt 𝓘(ℝ, E) q q) v₀ v₀ = 1) :
    C.axisVelocity (extChartAt 𝓘(ℝ, E) q q, v₀) 0 = v₀ := by
  obtain ⟨r, hr, h⟩ := C.exists_axis
  exact (h q (mem_ball_self hr) v₀ hv).1.2

/-- The frame `A` is orthonormal, and orthogonal to `v₀`. -/
structure IsFrame (v₀ : E) (A : F →L[ℝ] E) : Prop where
  unit : C.g (extChartAt 𝓘(ℝ, E) q q) v₀ v₀ = 1
  norm : ∀ z, C.g (extChartAt 𝓘(ℝ, E) q q) (A z) (A z) = ‖z‖ ^ 2
  orthogonal : ∀ z, C.g (extChartAt 𝓘(ℝ, E) q q) v₀ (A z) = 0

variable {C A}

theorem IsFrame.point_base (h : C.IsFrame v₀ A) (z : F) :
    C.point A (extChartAt 𝓘(ℝ, E) q q, v₀) 0 z = extChartAt 𝓘(ℝ, E) q q + A z := by
  rw [point, normalPart, C.axis_start h.unit, axis_base, h.orthogonal, zero_smul, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- Every unit vector has a frame. -/
theorem exists_isFrame [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] (hg : IsForm q C.g) {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (hv : C.g (extChartAt 𝓘(ℝ, E) q q) v₀ v₀ = 1) :
    ∃ A : EuclideanSpace ℝ (Fin m) →L[ℝ] E, C.IsFrame v₀ A := by
  set o := extChartAt 𝓘(ℝ, E) q q
  obtain ⟨L, hL⟩ := hg.frame o (mem_extChartAt_target q) _ hm
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun u hu => by
    have k := hL u
    rw [hu, map_zero] at k
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k.symm)
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, hu₀⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hm])).1 hinj v₀
  have hu1 : ‖u₀‖ = 1 := by
    have k := hL u₀
    rw [hu₀, hv] at k
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 k.symm
  have hu0 : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at hu1; exact zero_ne_one hu1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m hu0
  let B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (Submodule.subtype _).comp b.repr.symm.toLinearEquiv.toLinearMap
  have hB : ∀ z, ‖B z‖ = ‖z‖ := fun z => b.repr.symm.norm_map z
  have hB0 : ∀ z, inner ℝ u₀ (B z) = 0 := fun z => Submodule.mem_orthogonal_singleton_iff_inner_right.1
    (b.repr.symm z).2
  refine ⟨(L.comp B).toContinuousLinearMap, hv, fun z => ?_, fun z => ?_⟩
  · exact (hL (B z)).trans (by rw [hB])
  · have k1 := hL (u₀ + B z)
    rw [norm_add_sq_real, hB0, map_add, hu₀] at k1
    simp only [map_add, add_apply, hv, hL, hu1] at k1
    rw [hg.symm o (L (B z)) v₀] at k1
    change C.g o v₀ (L (B z)) = 0
    linarith

/-- For the geodesic with the velocity `v₀` at `q` the form is that of a Euclidean space at the time `0`. -/
theorem IsFrame.form_base [FiniteDimensional ℝ F] (h : C.IsFrame v₀ A) (w : F × F) :
    C.form A (C.base F v₀) w w = ‖w.1 - w.2‖ ^ 2 := by
  obtain ⟨ρ, hρ, hform⟩ := C.exists_form A (v₀ := v₀)
  set o := extChartAt 𝓘(ℝ, E) q q
  let x (τ : ℝ) : ((E × E) × (ℝ × ℝ)) × (F × F) := (((o, v₀), (0, 0)), τ • w)
  have hx : Continuous x := by fun_prop
  have hx0 : x 0 = C.base F v₀ := by simp only [x, zero_smul]; rfl
  have h1 : Tendsto (fun τ => C.form A (x τ) w w) (𝓝[>] 0) (𝓝 (C.form A (C.base F v₀) w w)) := by
    have k1 : ContinuousAt (C.form A) (x 0) := by
      rw [hx0]; exact (hform _ (mem_ball_self hρ)).1.continuousAt
    have k2 : ContinuousAt (fun τ => C.form A (x τ) w w) 0 :=
      ((ContinuousAt.comp (g := C.form A) k1 hx.continuousAt).clm_apply continuousAt_const).clm_apply
        continuousAt_const
    have k3 := k2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hx0] at k3
  let a (τ : ℝ) : E := o + τ • A w.1
  let u : E := A (w.2 - w.1)
  have ha : Tendsto a (𝓝[>] 0) (𝓝 o) :=
    ((by fun_prop : Continuous a).tendsto' 0 o (by simp [a])).mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun τ => C.g (a τ) u u) (𝓝[>] 0) (𝓝 (‖w.1 - w.2‖ ^ 2)) := by
    have k1 : ContinuousAt C.g o := (C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).continuousAt
    have k2 : ContinuousAt (fun y => C.g y u u) o := (k1.clm_apply continuousAt_const).clm_apply continuousAt_const
    have k3 := k2.tendsto.comp ha
    rwa [h.norm, norm_sub_rev] at k3
  have hb : Tendsto (fun τ : ℝ => C.K * (τ * ‖u‖ ^ 3)) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun τ : ℝ => C.K * (τ * ‖u‖ ^ 3)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun τ => C.form A (x τ) w w - C.g (a τ) u u) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    have hb1 : Tendsto (fun τ : ℝ => o + τ • A w.2) (𝓝[>] 0) (𝓝 o) :=
      ((by fun_prop : Continuous fun τ : ℝ => o + τ • A w.2).tendsto' 0 o (by simp)).mono_left nhdsWithin_le_nhds
    have hx1 : Tendsto x (𝓝[>] 0) (𝓝 (C.base F v₀)) := (hx.tendsto' 0 _ hx0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, ha.eventually_mem (ball_mem_nhds o C.R_pos),
      hb1.eventually_mem (ball_mem_nhds o C.R_pos), hx1.eventually_mem (ball_mem_nhds _ hρ)] with τ hτ m1 m2 m3
    have hτ' : (0 : ℝ) < τ := hτ
    have k1 := (hform _ m3).2 h.unit
    have k2 : C.points A (x τ) = (a τ, o + τ • A w.2) := by
      simp only [points, x, Prod.smul_fst, Prod.smul_snd]
      rw [h.point_base, h.point_base, map_smul, map_smul]
    have k3 := C.metric.near _ m1 _ m2
    have k4 : o + τ • A w.2 - a τ = τ • u := by simp only [a, u, map_sub, smul_sub]; abel
    have k5 : dist ((extChartAt 𝓘(ℝ, E) q).symm (a τ)) ((extChartAt 𝓘(ℝ, E) q).symm (o + τ • A w.2)) ^ 2 =
        τ ^ 2 * C.form A (x τ) w w := by
      have e1 : C.sqDist (C.points A (x τ)) = _ := k1
      rw [k2] at e1
      refine e1.trans ?_
      simp only [x, map_smul, smul_apply, smul_eq_mul]; ring
    rw [k4, k5] at k3
    simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hτ'.le] at k3
    rw [Real.norm_eq_abs]
    have k6 : τ ^ 2 * |C.form A (x τ) w w - C.g (a τ) u u| ≤ τ ^ 2 * (C.K * (τ * ‖u‖ ^ 3)) := by
      rw [← abs_of_pos (pow_pos hτ' 2), ← abs_mul, abs_of_pos (pow_pos hτ' 2)]
      calc _ = |τ ^ 2 * C.form A (x τ) w w - τ * (τ * C.g (a τ) u u)| := by congr 1; ring
        _ ≤ _ := k3
        _ = _ := by ring
    exact le_of_mul_le_mul_left k6 (pow_pos hτ' 2)
  have h3 := h2.add hg
  simp only [sub_add_cancel, zero_add] at h3
  exact tendsto_nhds_unique h1 h3

/-- Close to `q` and `v₀` the form is close to that of a Euclidean space. -/
theorem IsFrame.exists_form_near [FiniteDimensional ℝ F] (h : C.IsFrame v₀ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ ball (C.base F v₀) ρ, ∀ w : F × F,
      |C.form A x w w - ‖w.1 - w.2‖ ^ 2| ≤ ε * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
  obtain ⟨ρ, hρ, hform⟩ := C.exists_form A (v₀ := v₀)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hform _ (mem_ball_self hρ)).1.continuousAt ε hε
  refine ⟨δ, hδ, fun x hx w => ?_⟩
  have h1 := (hδ' hx).le
  rw [dist_eq_norm] at h1
  rw [← h.form_base w]
  have h2 := (C.form A x - C.form A (C.base F v₀)).le_opNorm₂ w w
  rw [Real.norm_eq_abs] at h2
  have h3 : ‖w‖ * ‖w‖ ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_cases ‖w.1‖ ‖w.2‖ with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
  calc _ ≤ _ := h2
    _ = ‖C.form A x - C.form A (C.base F v₀)‖ * (‖w‖ * ‖w‖) := by ring
    _ ≤ _ := by gcongr

/-- All points close to `q` have coordinates, for all geodesics close to the given one. -/
theorem IsFrame.exists_coordinates [FiniteDimensional ℝ F] (h : C.IsFrame v₀ A)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ y : (E × E) × E in 𝓝 ((extChartAt 𝓘(ℝ, E) q q, v₀), extChartAt 𝓘(ℝ, E) q q),
      ∃ s z, |s| < ρ ∧ ‖z‖ < ρ ∧ C.point A y.1 s z = y.2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set o := extChartAt 𝓘(ℝ, E) q q
  let G (y : ((E × E) × E) × (ℝ × F)) : E := C.point A y.1.1 y.2.1 y.2.2 - y.1.2
  let u : ((E × E) × E) × (ℝ × F) := (((o, v₀), o), 0)
  have hG : ContDiffAt ℝ 4 G u :=
    ContDiffAt.sub (ContDiffAt.comp (g := fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2)
      (f := fun y : ((E × E) × E) × (ℝ × F) => (y.1.1, y.2)) u (C.contDiffAt_point A) (by fun_prop)) (by fun_prop)
  have hn : (4 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hGu : G u = 0 := by
    simp only [G, u, Prod.fst_zero, Prod.snd_zero, point_zero]
    rw [axis_base, sub_self]
  have hd1 := (hG.differentiableAt hn).hasFDerivAt
  -- the derivative in the directions of the coordinates
  have line : ∀ (w : ℝ × F) (e' : E), HasDerivAt (fun τ : ℝ => G (((o, v₀), o), τ • w)) e' 0 →
      fderiv ℝ G u (0, w) = e' := fun w e' he => by
    have k1 : HasFDerivAt (fun τ : ℝ => ((((o, v₀), o) : (E × E) × E), τ • w))
        ((0 : ℝ →L[ℝ] (E × E) × E).prod (.toSpanSingleton ℝ w)) 0 :=
      (hasFDerivAt_const _ (0 : ℝ)).prodMk (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt
    have k2 : HasFDerivAt G (fderiv ℝ G u) (((o, v₀), o), (0 : ℝ) • w) := by rw [zero_smul]; exact hd1
    have k3 := (HasFDerivAt.comp (0 : ℝ) k2 k1).hasDerivAt
    have k4 := k3.unique he
    simpa using k4
  have d1 : ∀ s : ℝ, fderiv ℝ G u (0, (s, 0)) = s • v₀ := fun s => by
    refine line _ _ ?_
    have k1 : HasDerivAt (C.axis (o, v₀)) v₀ (0 * s) := by
      rw [zero_mul]
      exact (C.hasDerivAt_axis (θ := (o, v₀)) C.rest_mem).congr_deriv (C.axis_start h.unit)
    have k2 : HasDerivAt (fun τ : ℝ => C.axis (o, v₀) (τ * s) - o) (s • v₀) 0 := by
      have k3 : HasDerivAt (fun τ : ℝ => τ * s) s 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
      exact (HasDerivAt.scomp (0 : ℝ) k1 k3).sub_const o
    refine k2.congr_of_eventuallyEq (.of_forall fun τ => ?_)
    simp only [G, Prod.smul_fst, Prod.smul_snd, smul_zero, point_zero, smul_eq_mul]
  have d2 : ∀ z : F, fderiv ℝ G u (0, (0, z)) = A z := fun z => by
    refine line _ _ ?_
    have k1 : HasDerivAt (fun τ : ℝ => τ • A z) (A z) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (A z)
    refine k1.congr_of_eventuallyEq (.of_forall fun τ => ?_)
    simp only [G, Prod.smul_fst, Prod.smul_snd, smul_zero]
    rw [h.point_base, map_smul, add_sub_cancel_left]
  have hT : ∀ w : ℝ × F, (fderiv ℝ G u ∘L .inr ℝ ((E × E) × E) (ℝ × F)) w = w.1 • v₀ + A w.2 := fun w => by
    have k1 : ((0 : (E × E) × E), w) = (0, (w.1, 0)) + (0, (0, w.2)) := by simp
    change fderiv ℝ G u (0, w) = _
    rw [k1, map_add, d1, d2]
  have hinj : Function.Injective (fderiv ℝ G u ∘L .inr ℝ ((E × E) × E) (ℝ × F)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hT] at hw
    have k1 := congrArg (C.g o v₀) hw
    rw [map_add, map_smul, h.unit, h.orthogonal, map_zero, smul_eq_mul, mul_one, add_zero] at k1
    rw [k1, zero_smul, zero_add] at hw
    have k2 := h.norm w.2
    rw [hw, map_zero] at k2
    exact Prod.ext k1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k2.symm))
  have hinv : (fderiv ℝ G u ∘L .inr ℝ ((E × E) × E) (ℝ × F)).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ G u ∘L .inr ℝ ((E × E) × E) (ℝ × F)).toLinearMap hinj
      (by rw [hd, Module.finrank_prod, Module.finrank_self, add_comm])).toContinuousLinearEquiv, by ext <;> rfl⟩
  have h1 := hG.eventually_apply_implicitFunction hn hinv
  have h2 : Tendsto (hG.implicitFunction hn hinv) (𝓝 u.1) (𝓝 0) := by
    have k1 := (hG.contDiffAt_implicitFunction hn hinv).continuousAt.tendsto
    rwa [hG.implicitFunction_apply_self hn hinv] at k1
  filter_upwards [h1, h2.eventually_mem (ball_mem_nhds 0 hρ)] with y hy hy'
  rw [hGu] at hy
  rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hy'
  exact ⟨_, _, hy'.1, hy'.2, sub_eq_zero.1 hy⟩

end RayChart

end PhysicalMemory
