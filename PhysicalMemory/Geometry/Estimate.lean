module

public import PhysicalMemory.Geometry.Adapted

/-!
# Estimates for the quadratic form close to a geodesic

The form of `Adapted.lean` belongs to two points with the coordinates `(s, z)` and `(s', z')`. For `s = s'` it is not
negative, since the square of the distance is not. So it is at least a multiple of `-|s - s'|`, and close to `z = z'`
the factor is as small as we like.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The arguments of the form: a geodesic, two times, and two displacements. -/
abbrev Args (E F : Type) := ((E × E) × (ℝ × ℝ)) × (F × F)

/-- The value of a form at `(w, w)`. -/
noncomputable def evalSq (w : F × F) : (F × F →L[ℝ] F × F →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (F × F →L[ℝ] ℝ) w)

@[simp]
theorem evalSq_apply (w : F × F) (m : F × F →L[ℝ] F × F →L[ℝ] ℝ) : evalSq w m = m w w := rfl

namespace RayChart

variable {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X}

/-- What the limits use about the form, in the ball `B` around `C.base F v₀`. The ball is small compared to the
derivatives of the form, so that the limits of pasts of events with unbounded coordinates have a boundary without
critical points. -/
structure Good (C : RayChart E q) (A : F →L[ℝ] E) (v₀ : E) (ρ K : ℝ) : Prop where
  pos : 0 < ρ
  contDiffAt : ∀ x ∈ ball (C.base F v₀) ρ, ContDiffAt ℝ 2 (C.form A) x
  sqDist_eq : ∀ x ∈ ball (C.base F v₀) ρ, C.g x.1.1.1 x.1.1.2 x.1.1.2 = 1 →
    C.sqDist (C.points A x) = (x.1.2.1 - x.1.2.2) ^ 2 + C.form A x x.2 x.2
  near : ∀ x ∈ ball (C.base F v₀) ρ, ∀ w : F × F,
    |C.form A x w w - ‖w.1 - w.2‖ ^ 2| ≤ (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / 8
  bound : ∀ x ∈ ball (C.base F v₀) ρ, ‖fderiv ℝ (C.form A) x‖ ≤ K
  bound₂ : ∀ x ∈ ball (C.base F v₀) ρ, ‖fderiv ℝ (fderiv ℝ (C.form A)) x‖ ≤ K
  small : K * ρ ≤ 1 / 100
  point : ∀ y ∈ ball (((extChartAt 𝓘(ℝ, E) q q, v₀), 0) : (E × E) × (ℝ × F)) ρ,
    ContDiffAt ℝ 2 (fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2) y ∧
      C.point A y.1 y.2.1 y.2.2 ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R

theorem IsFrame.exists_good [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {C : RayChart E q} {A : F →L[ℝ] E}
    {v₀ : E} (h : C.IsFrame v₀ A) : ∃ ρ K, C.Good A v₀ ρ K := by
  obtain ⟨ρ₁, hρ₁, h1⟩ := C.exists_form A (v₀ := v₀)
  obtain ⟨ρ₂, hρ₂, h2⟩ := h.exists_form_near (ε := 1 / 8) (by norm_num)
  have h3 : ContDiffAt ℝ 1 (fderiv ℝ (C.form A)) (C.base F v₀) :=
    (h1 _ (mem_ball_self hρ₁)).1.fderiv_right (by norm_num)
  have h4 : ContinuousAt (fderiv ℝ (fderiv ℝ (C.form A))) (C.base F v₀) :=
    (h3.fderiv_right (m := 0) (by norm_num)).continuousAt
  set K := ‖fderiv ℝ (C.form A) (C.base F v₀)‖ + ‖fderiv ℝ (fderiv ℝ (C.form A)) (C.base F v₀)‖ + 1
  have hK : 0 < K := by positivity
  have n1 := norm_nonneg (fderiv ℝ (C.form A) (C.base F v₀))
  have n2 := norm_nonneg (fderiv ℝ (fderiv ℝ (C.form A)) (C.base F v₀))
  obtain ⟨ρ₃, hρ₃, h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((h3.continuousAt.norm.tendsto.eventually_lt_const (u := K) (by simp only [K]; linarith)).and
    (h4.norm.tendsto.eventually_lt_const (u := K) (by simp only [K]; linarith)))
  have hρ₄ : 0 < 1 / (100 * K) := by positivity
  have h5 : ContDiffAt ℝ 2 (fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2) ((extChartAt 𝓘(ℝ, E) q q, v₀), 0) :=
    (C.contDiffAt_point A).of_le (by norm_num)
  have h6 : C.point A (extChartAt 𝓘(ℝ, E) q q, v₀) 0 0 ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := by
    rw [C.point_zero, C.axis_base]; exact C.center_mem_ball
  obtain ⟨ρ₅, hρ₅, h7⟩ := Metric.eventually_nhds_iff_ball.1
    ((h5.eventually (by simp)).and (h5.continuousAt.eventually_mem (isOpen_ball.mem_nhds h6)))
  have hs : ∀ {x}, x ∈ ball (C.base F v₀) (min ρ₅ (min (1 / (100 * K)) (min ρ₁ (min ρ₂ ρ₃)))) →
      x ∈ ball (C.base F v₀) ρ₁ ∧ x ∈ ball (C.base F v₀) ρ₂ ∧ x ∈ ball (C.base F v₀) ρ₃ := fun hx => by
    simp only [mem_ball, lt_min_iff] at hx ⊢
    exact hx.2.2
  refine ⟨_, K, lt_min hρ₅ (lt_min hρ₄ (lt_min hρ₁ (lt_min hρ₂ hρ₃))), fun x hx => (h1 x (hs hx).1).1,
    fun x hx => (h1 x (hs hx).1).2, fun x hx w => ?_, fun x hx => (h3 x (hs hx).2.2).1.le,
    fun x hx => (h3 x (hs hx).2.2).2.le, ?_, fun y hy => h7 y (ball_subset_ball (min_le_left _ _) hy)⟩
  · exact (h2 x (hs hx).2.1 w).trans_eq (by ring)
  · calc K * _ ≤ K * (1 / (100 * K)) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = 1 / 100 := by field_simp

namespace Good

variable {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ} (G : C.Good A v₀ ρ K)
include G

theorem bound_nonneg : 0 ≤ K := (norm_nonneg _).trans (G.bound _ (mem_ball_self G.pos))

omit G in
/-- An argument with a smaller displacement. -/
theorem mem_smul {x : Args E F} (hx : x ∈ ball (C.base F v₀) ρ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ((x.1, τ • x.2) : Args E F) ∈ ball (C.base F v₀) ρ := by
  rw [mem_ball, Prod.dist_eq] at hx ⊢
  refine max_lt ((le_max_left _ _).trans_lt hx) (lt_of_le_of_lt ?_ ((le_max_right _ _).trans_lt hx))
  simp only [dist_zero_right]
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- For a displacement `a • w` the form at `w` is the limit for displacements that are not zero. -/
theorem of_ne_zero {y : (E × E) × (ℝ × ℝ)} (hy : ((y, 0) : Args E F) ∈ ball (C.base F v₀) ρ) (w : F × F)
    {S : Set ℝ} (hS : IsClosed S) (h : ∀ a : ℝ, a ≠ 0 → ((y, a • w) : Args E F) ∈ ball (C.base F v₀) ρ →
      C.form A (y, a • w) w w ∈ S) : C.form A (y, 0) w w ∈ S := by
  have h1 : Tendsto (fun a : ℝ => ((y, a • w) : Args E F)) (𝓝[≠] 0) (𝓝 (y, 0)) :=
    ((by fun_prop : Continuous fun a : ℝ => ((y, a • w) : Args E F)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun a : ℝ => C.form A (y, a • w)) (𝓝[≠] 0) (𝓝 (C.form A (y, 0))) :=
    (G.contDiffAt _ hy).continuousAt.tendsto.comp h1
  have h3 : Tendsto (fun a : ℝ => C.form A (y, a • w) w w) (𝓝[≠] 0) (𝓝 (C.form A (y, 0) w w)) :=
    ((evalSq w).continuous.tendsto _).comp h2
  refine hS.mem_of_tendsto h3 ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_mem (isOpen_ball.mem_nhds hy)] with a ha ha'
  exact h a ha ha'

/-- The form at `w`, for the displacement `a • w`. -/
theorem sq_mul {y : (E × E) × (ℝ × ℝ)} {a : ℝ} {w : F × F} (h : ((y, a • w) : Args E F) ∈ ball (C.base F v₀) ρ)
    (hu : C.g y.1.1 y.1.2 y.1.2 = 1) :
    a ^ 2 * C.form A (y, a • w) w w = C.sqDist (C.points A (y, a • w)) - (y.2.1 - y.2.2) ^ 2 := by
  rw [G.sqDist_eq _ h hu]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit G in
theorem sqDist_nonneg (z : E × E) : 0 ≤ C.sqDist z := sq_nonneg _

theorem diag_nonneg {θ : E × E} {s a : ℝ} {w : F × F}
    (h : (((θ, (s, s)), a • w) : Args E F) ∈ ball (C.base F v₀) ρ) (hu : C.g θ.1 θ.2 θ.2 = 1) :
    0 ≤ C.form A ((θ, (s, s)), a • w) w w := by
  have key : ∀ a : ℝ, a ≠ 0 → (((θ, (s, s)), a • w) : Args E F) ∈ ball (C.base F v₀) ρ →
      C.form A ((θ, (s, s)), a • w) w w ∈ Ici (0 : ℝ) := fun a ha h => by
    have h1 := G.sq_mul h hu
    simp only [sub_self, zero_pow two_ne_zero, sub_zero] at h1
    exact nonneg_of_mul_nonneg_right (h1 ▸ sqDist_nonneg _) (by positivity)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul] at h ⊢
    exact G.of_ne_zero h w isClosed_Ici key
  · exact key a ha h

theorem diag_eq_zero {θ : E × E} {s a : ℝ} {z : F}
    (h : (((θ, (s, s)), a • (z, z)) : Args E F) ∈ ball (C.base F v₀) ρ) (hu : C.g θ.1 θ.2 θ.2 = 1) :
    C.form A ((θ, (s, s)), a • (z, z)) (z, z) (z, z) = 0 := by
  have key : ∀ a : ℝ, a ≠ 0 → (((θ, (s, s)), a • (z, z)) : Args E F) ∈ ball (C.base F v₀) ρ →
      C.form A ((θ, (s, s)), a • (z, z)) (z, z) (z, z) ∈ ({0} : Set ℝ) := fun a ha h => by
    have h1 := G.sq_mul h hu
    have h2 : C.sqDist (C.points A ((θ, (s, s)), a • (z, z))) = 0 := by simp [sqDist, points]
    simp only [sub_self, zero_pow two_ne_zero, h2, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at h1
    exact h1.resolve_left ha
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul] at h ⊢
    exact G.of_ne_zero h (z, z) isClosed_singleton key
  · exact key a ha h

theorem symm {θ : E × E} {s s' : ℝ} (z : F) (h : (((θ, (s, s')), 0) : Args E F) ∈ ball (C.base F v₀) ρ)
    (h' : (((θ, (s', s)), 0) : Args E F) ∈ ball (C.base F v₀) ρ) (hu : C.g θ.1 θ.2 θ.2 = 1) :
    C.form A ((θ, (s, s')), 0) (z, z) (z, z) = C.form A ((θ, (s', s)), 0) (z, z) (z, z) := by
  have lim : ∀ {y : (E × E) × (ℝ × ℝ)}, ((y, 0) : Args E F) ∈ ball (C.base F v₀) ρ →
      Tendsto (fun a : ℝ => C.form A (y, a • (z, z)) (z, z) (z, z)) (𝓝[≠] 0) (𝓝 (C.form A (y, 0) (z, z) (z, z))) ∧
      ∀ᶠ a : ℝ in 𝓝[≠] 0, ((y, a • (z, z)) : Args E F) ∈ ball (C.base F v₀) ρ := fun {y} hy => by
    have h1 : Tendsto (fun a : ℝ => ((y, a • (z, z)) : Args E F)) (𝓝[≠] 0) (𝓝 (y, 0)) :=
      ((by fun_prop : Continuous fun a : ℝ => ((y, a • (z, z)) : Args E F)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun a : ℝ => C.form A (y, a • (z, z))) (𝓝[≠] 0) (𝓝 (C.form A (y, 0))) :=
      (G.contDiffAt _ hy).continuousAt.tendsto.comp h1
    exact ⟨((evalSq (z, z)).continuous.tendsto _).comp h2, h1.eventually_mem (isOpen_ball.mem_nhds hy)⟩
  obtain ⟨a1, a2⟩ := lim h
  obtain ⟨b1, b2⟩ := lim h'
  refine tendsto_nhds_unique (a1.congr' ?_) b1
  filter_upwards [self_mem_nhdsWithin, a2, b2] with a ha k1 k2
  have e1 := G.sq_mul k1 hu
  have e2 := G.sq_mul k2 hu
  have e3 : C.points A ((θ, (s, s')), a • (z, z)) = (C.points A ((θ, (s', s)), a • (z, z))).swap := rfl
  rw [e3, C.sqDist_swap] at e1
  refine mul_left_cancel₀ (pow_ne_zero 2 ha) (e1.trans (Eq.trans ?_ e2.symm))
  simp only; ring

omit [InnerProductSpace ℝ F] G in
/-- An argument with the first time in place of the second. -/
theorem mem_diag {x : Args E F} (hx : x ∈ ball (C.base F v₀) ρ) :
    (((x.1.1, (x.1.2.1, x.1.2.1)), x.2) : Args E F) ∈ ball (C.base F v₀) ρ := by
  simp only [mem_ball, Prod.dist_eq, max_lt_iff] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.1⟩, hx.2⟩

/-- The form is at least a multiple of `-|s - s'|`. -/
theorem lower {x : Args E F} (hx : x ∈ ball (C.base F v₀) ρ) (hu : C.g x.1.1.1 x.1.1.2 x.1.1.2 = 1) {a : ℝ}
    {w : F × F} (hw : x.2 = a • w) : -(K * ‖w‖ ^ 2 * |x.1.2.1 - x.1.2.2|) ≤ C.form A x w w := by
  obtain ⟨⟨θ, s, s'⟩, z⟩ := x
  simp only at hu hw ⊢
  subst hw
  have h1 := mem_diag hx
  have h2 := (convex_ball (C.base F v₀) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (G.contDiffAt y hy).differentiableAt two_ne_zero) G.bound h1 hx
  have h3 : ‖(((θ, (s, s')), a • w) : Args E F) - ((θ, (s, s)), a • w)‖ = |s - s'| := by
    simp [Prod.norm_def, abs_sub_comm]
  rw [h3] at h2
  have h4 := (C.form A ((θ, (s, s')), a • w) - C.form A ((θ, (s, s)), a • w)).le_opNorm₂ w w
  have h5 := G.diag_nonneg h1 hu
  rw [Real.norm_eq_abs] at h4
  have h6 := (abs_le.1 h4).1
  simp only [sub_apply] at h6
  have h7 : ‖C.form A ((θ, (s, s')), a • w) - C.form A ((θ, (s, s)), a • w)‖ * ‖w‖ * ‖w‖ ≤
      K * |s - s'| * ‖w‖ * ‖w‖ := by
    gcongr
  nlinarith

/-- The direction in which the second time grows. -/
def second (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] : Args E F := ((0, (0, 1)), 0)

/-- The derivatives in the two times vanish on the diagonal. -/
theorem fderiv_diag {θ : E × E} {s : ℝ} (h : (((θ, (s, s)), 0) : Args E F) ∈ ball (C.base F v₀) ρ)
    (hu : C.g θ.1 θ.2 θ.2 = 1) (z : F) (d : ℝ × ℝ) :
    fderiv ℝ (C.form A) ((θ, (s, s)), 0) ((0, d), 0) (z, z) (z, z) = 0 := by
  have hd : HasFDerivAt (C.form A) (fderiv ℝ (C.form A) ((θ, (s, s)), 0)) ((θ, (s, s)), 0) :=
    ((G.contDiffAt _ h).differentiableAt two_ne_zero).hasFDerivAt
  have line : ∀ d : ℝ × ℝ, HasDerivAt (fun t : ℝ => C.form A ((θ, (s, s) + t • d), 0) (z, z) (z, z))
      (fderiv ℝ (C.form A) ((θ, (s, s)), 0) ((0, d), 0) (z, z) (z, z)) 0 := fun d => by
    have k1 : HasFDerivAt (fun t : ℝ => (((θ, (s, s) + t • d), 0) : Args E F))
        (((0 : ℝ →L[ℝ] E × E).prod (.toSpanSingleton ℝ d)).prod (0 : ℝ →L[ℝ] F × F)) 0 :=
      ((hasFDerivAt_const θ (0 : ℝ)).prodMk
        ((ContinuousLinearMap.toSpanSingleton ℝ d).hasFDerivAt.const_add (s, s))).prodMk (hasFDerivAt_const _ _)
    have k2 : HasFDerivAt (C.form A) (fderiv ℝ (C.form A) ((θ, (s, s)), 0)) ((θ, (s, s) + (0 : ℝ) • d), 0) := by
      rw [zero_smul, add_zero]; exact hd
    have k3 := (HasFDerivAt.comp (0 : ℝ) (evalSq (z, z)).hasFDerivAt (HasFDerivAt.comp (0 : ℝ) k2 k1)).hasDerivAt
    refine k3.congr_deriv ?_
    simp
  have near : ∀ d : ℝ × ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      (((θ, (s, s) + t • d), 0) : Args E F) ∈ ball (C.base F v₀) ρ := fun d => by
    have k : Tendsto (fun t : ℝ => (((θ, (s, s) + t • d), 0) : Args E F)) (𝓝 0) (𝓝 ((θ, (s, s)), 0)) :=
      (by fun_prop : Continuous _).tendsto' 0 _ (by simp)
    exact k.eventually_mem (isOpen_ball.mem_nhds h)
  have h1 : fderiv ℝ (C.form A) ((θ, (s, s)), 0) ((0, (1, 1)), 0) (z, z) (z, z) = 0 := by
    refine HasDerivAt.unique (line (1, 1)) ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [near (1, 1)] with t ht
    have k : (s, s) + t • ((1 : ℝ), (1 : ℝ)) = (s + t, s + t) := by simp
    rw [k] at ht ⊢
    have := G.diag_eq_zero (a := 0) (z := z) (by rwa [zero_smul]) hu
    rwa [zero_smul] at this
  have h2 : fderiv ℝ (C.form A) ((θ, (s, s)), 0) ((0, (1, 0)), 0) (z, z) (z, z) =
      fderiv ℝ (C.form A) ((θ, (s, s)), 0) ((0, (0, 1)), 0) (z, z) (z, z) := by
    refine HasDerivAt.unique (line (1, 0)) ((line (0, 1)).congr_of_eventuallyEq ?_)
    filter_upwards [near (1, 0), near (0, 1)] with t ht ht'
    have k1 : (s, s) + t • ((1 : ℝ), (0 : ℝ)) = (s + t, s) := by simp
    have k2 : (s, s) + t • ((0 : ℝ), (1 : ℝ)) = (s, s + t) := by simp
    rw [k1] at ht ⊢
    rw [k2] at ht' ⊢
    exact G.symm z ht ht' hu
  have h3 : (((0, (1, 1)), 0) : Args E F) = ((0, (1, 0)), 0) + ((0, (0, 1)), 0) := by simp
  rw [h3, map_add, add_apply, add_apply, h2] at h1
  have h4 : fderiv ℝ (C.form A) ((θ, (s, s)), 0) ((0, (0, 1)), 0) (z, z) (z, z) = 0 := by linarith
  have h5 : (((0, d), 0) : Args E F) = d.1 • ((0, (1, 0)), 0) + d.2 • ((0, (0, 1)), 0) := by
    ext <;> simp
  rw [h5, map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply]
  rw [h2, h4]; simp

/-- Close to equal times and displacements the form changes slowly with the second time. -/
theorem slow {θ : E × E} {s : ℝ} (h : (((θ, (s, s)), 0) : Args E F) ∈ ball (C.base F v₀) ρ)
    (hu : C.g θ.1 θ.2 θ.2 = 1) (z : F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : Args E F × (F × F) in 𝓝 (((θ, (s, s)), 0), (z, z)), y.1 ∈ ball (C.base F v₀) ρ ∧
      |C.form A y.1 y.2 y.2 - C.form A ((y.1.1.1, (y.1.1.2.1, y.1.1.2.1)), y.1.2) y.2 y.2| ≤
        ε * |y.1.1.2.1 - y.1.1.2.2| := by
  have h1 : ContinuousAt (fderiv ℝ (C.form A)) ((θ, (s, s)), 0) :=
    ((G.contDiffAt _ h).fderiv_right (m := 0) (by norm_num)).continuousAt
  have h2 : ContinuousAt (fun y : Args E F × (F × F) => fderiv ℝ (C.form A) y.1 (second E F) y.2 y.2)
      (((θ, (s, s)), 0), (z, z)) :=
    (((ContinuousAt.comp (g := fderiv ℝ (C.form A)) (f := Prod.fst) (x := ((((θ, (s, s)), 0) : Args E F), (z, z))) h1
      continuousAt_fst).clm_apply continuousAt_const).clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have h3 := h2.abs.eventually_lt_const (u := ε) (by
    simp only [second, G.fderiv_diag h hu z (0, 1), abs_zero]; exact hε)
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1
    (h3.and (continuousAt_fst.eventually_mem (isOpen_ball.mem_nhds h)))
  filter_upwards [ball_mem_nhds _ hr] with y hy
  refine ⟨(h4 y hy).2, ?_⟩
  obtain ⟨⟨⟨θ', a, b⟩, x⟩, w⟩ := y
  simp only at hy ⊢
  -- the segment between the two arguments
  let c (t : ℝ) : Args E F := ((θ', (a, a)), x) + (t * (b - a)) • second E F
  have hc : ∀ t, c t = ((θ', (a, a + t * (b - a))), x) := fun t => by simp [c, second]
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, (c t, w) ∈ ball ((((θ, (s, s)), 0) : Args E F), (z, z)) r := fun t ht => by
    rw [hc]
    simp only [mem_ball, Prod.dist_eq, max_lt_iff] at hy ⊢
    refine ⟨⟨⟨hy.1.1.1, hy.1.1.2.1, ?_⟩, hy.1.2⟩, hy.2⟩
    exact (convex_ball s r).add_smul_sub_mem (mem_ball.2 hy.1.1.2.1) (mem_ball.2 hy.1.1.2.2) ht
  have h5 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => C.form A (c t) w w)
      ((b - a) * fderiv ℝ (C.form A) (c t) (second E F) w w) (Icc 0 1) t := fun t ht => by
    have k1 : HasFDerivAt c (.toSpanSingleton ℝ ((b - a) • second E F)) t := by
      have k := (ContinuousLinearMap.toSpanSingleton ℝ ((b - a) • second E F)).hasFDerivAt.const_add
        (((θ', (a, a)), x) : Args E F) (x := t)
      refine k.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [c, smul_smul]
    have k2 := ((G.contDiffAt _ (h4 _ (hcm t ht)).2).differentiableAt two_ne_zero).hasFDerivAt
    have k3 := (HasFDerivAt.comp t (evalSq w).hasFDerivAt (HasFDerivAt.comp t k2 k1)).hasDerivAt
    refine (k3.congr_deriv ?_).hasDerivWithinAt
    simp
  have h6 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le h5 (C := ε * |a - b|) (fun t ht => by
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm b a, mul_comm]
    exact mul_le_mul_of_nonneg_right (h4 _ (hcm t ht)).1.le (abs_nonneg _)) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simpa [hc] using h6

end Good

end RayChart

end PhysicalMemory
