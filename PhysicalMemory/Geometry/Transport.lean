module

public import PhysicalMemory.Geometry.Family

/-!
# The velocity of a family along light rays

Let `K = (a, b)` be the velocity of a family of automorphisms of the order. The number `a - g(b, v)` is constant along
a light ray with velocity `(1, v)`. It follows that the derivative of `a` in the direction `v` is `g(∂b/∂t, v)`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
  {q : X}

namespace RayChart

/-- The number `a - g(b, v)` for the ray `σ`, at the place `σ s` and the time `τ`. -/
noncomputable def pairing (C : RayChart E q) (K : ℝ × X → ℝ × E) (σ : ℝ → X) (τ s : ℝ) : ℝ :=
  (inChart q K (τ, C.coord (σ s))).1 - C.g (C.coord (σ s)) (C.velocity σ s) (inChart q K (τ, C.coord (σ s))).2

theorem coord_target (C : RayChart E q) {x : X} (hx : x ∈ ball q C.r) :
    C.coord x ∈ (extChartAt 𝓘(ℝ, E) q).target := C.subset (C.near x hx).2

/-- A family in the chart, for a short time. -/
theorem eventually_local' (C : RayChart E q) (F : Family E X) {x : X} (hx : x ∈ ball q C.r) (τ : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), (extChartAt 𝓘(ℝ, E) q).symm (F.local' q (u, (τ, C.coord x))).2 = (F.map u (τ, x)).2 ∧
      (F.local' q (u, (τ, C.coord x))).1 = (F.map u (τ, x)).1 := by
  have k1 : Continuous fun u => (F.map u (τ, x)).2 :=
    continuous_snd.comp (F.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have k2 : ∀ᶠ u in 𝓝 (0 : ℝ), (F.map u (τ, x)).2 ∈ ball q C.r :=
    k1.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rw [F.zero]; exact hx))
  filter_upwards [k2] with u hu
  simp only [Family.local', inCharts, C.symm_coord hx]
  exact ⟨C.symm_coord hu, trivial⟩

variable [IsManifold 𝓘(ℝ, E) 2 X] [FiniteDimensional ℝ E] (C : RayChart E q) {K : ℝ × X → ℝ × E}
  {σ : ℝ → X} {a b : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The two ends of a short light segment. -/
theorem null_pairing (hK : K ∈ fields E X) {x y : X} (ms : x ∈ ball q C.r) (mt : y ∈ ball q C.r) (hxy : x ≠ y)
    (T : ℝ) :
    (inChart q K (T, C.coord x)).1 - C.g (C.coord x) (Segments.firstVelocity
        (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
          (C.coord x, C.coord y)) (inChart q K (T, C.coord x)).2 =
      (inChart q K (T + dist x y, C.coord y)).1 - C.g (C.coord y) (Segments.lastVelocity
        (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
          (C.coord x, C.coord y)) (inChart q K (T + dist x y, C.coord y)).2 := by
  obtain ⟨F, rfl⟩ := hK
  have hne : C.coord x ≠ C.coord y := fun h => hxy (C.coord_inj ms mt h)
  have h1 := F.hasDerivAt_field (q := q) (z := (T, C.coord x)) (C.coord_target ms)
  have h2 := F.hasDerivAt_field (q := q) (z := (T + dist x y, C.coord y)) (C.coord_target mt)
  have z1 : F.local' q (0, (T, C.coord x)) = (T, C.coord x) := F.local'_zero (C.coord_target ms)
  have z2 : F.local' q (0, (T + dist x y, C.coord y)) = (T + dist x y, C.coord y) :=
    F.local'_zero (C.coord_target mt)
  have h3 := C.segments.hasFDerivAt_dist C.metric C.contDiffOn (fun _ _ => dist_nonneg)
    (q := (C.coord x, C.coord y)) (C.near₂ _ ms _ mt) (C.near _ ms).2 hne
  have h4 : HasDerivAt (fun u => ((F.local' q (u, (T, C.coord x))).2, (F.local' q (u, (T + dist x y, C.coord y))).2))
      ((F.field q (T, C.coord x)).2, (F.field q (T + dist x y, C.coord y)).2) 0 :=
    hasDerivAt_pair (hasDerivAt_snd' h1) (hasDerivAt_snd' h2)
  have h5 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (f := fun u => ((F.local' q (u, (T, C.coord x))).2, (F.local' q (u, (T + dist x y, C.coord y))).2))
    (l := fun z : E × E => dist ((extChartAt 𝓘(ℝ, E) q).symm z.1) ((extChartAt 𝓘(ℝ, E) q).symm z.2))
    (by simp only [z1, z2]; exact h3) h4
  have h6 : ∀ᶠ u in 𝓝 (0 : ℝ),
      (F.local' q (u, (T + dist x y, C.coord y))).1 - (F.local' q (u, (T, C.coord x))).1 =
      dist ((extChartAt 𝓘(ℝ, E) q).symm (F.local' q (u, (T, C.coord x))).2)
        ((extChartAt 𝓘(ℝ, E) q).symm (F.local' q (u, (T + dist x y, C.coord y))).2) := by
    filter_upwards [C.eventually_local' F ms T, C.eventually_local' F mt (T + dist x y)] with u k1 k2
    rw [k1.1, k1.2, k2.1, k2.2]
    exact (((F.map u).null (T, x) (T + dist x y, y)).2 (by unfold Null; simp only; ring)).symm
  have h7 := HasDerivAt.unique (hasDerivAt_sub' (hasDerivAt_fst' h2) (hasDerivAt_fst' h1))
    (h5.congr_of_eventuallyEq h6)
  have h8 : (F.field q (T + dist x y, C.coord y)).1 - (F.field q (T, C.coord x)).1 =
      C.g (C.coord y) (Segments.lastVelocity
        (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
          (C.coord x, C.coord y)) (F.field q (T + dist x y, C.coord y)).2 -
        C.g (C.coord x) (Segments.firstVelocity
        (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
          (C.coord x, C.coord y)) (F.field q (T, C.coord x)).2 := h7
  rw [← F.field_eq (z := (T, C.coord x)) (C.coord_target ms),
    ← F.field_eq (z := (T + dist x y, C.coord y)) (C.coord_target mt)]
  linarith

theorem pairing_eq_of_lt (hK : K ∈ fields E X) (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) (T : ℝ) :
    C.pairing K σ (T + s) s = C.pairing K σ (T + t) t := by
  have hd : dist (σ s) (σ t) = t - s := by
    rw [hσ s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht), abs_of_pos (sub_pos.2 hst)]
  have h1 := C.null_pairing hK (hm s (Ioo_subset_Icc_self hs)) (hm t (Ioo_subset_Icc_self ht))
    (fun h => by rw [h, dist_self] at hd; linarith) (T + s)
  obtain ⟨V0, V1⟩ := C.velocity_ends hσ hm hs ht hst
  rw [V0, V1, hd, show T + s + (t - s) = T + t by ring] at h1
  exact h1

theorem pairing_eq (hK : K ∈ fields E X) (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (T : ℝ) : C.pairing K σ (T + s) s = C.pairing K σ (T + t) t := by
  rcases lt_trichotomy s t with h | rfl | h
  · exact C.pairing_eq_of_lt hK hσ hm hs ht h T
  · rfl
  · exact (C.pairing_eq_of_lt hK hσ hm ht hs h T).symm

/-- The same for the light that runs along `σ` in the other direction. -/
theorem pairing_eq_neg (hK : K ∈ fields E X) (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (T : ℝ) :
    (inChart q K (T - s, C.coord (σ s))).1 +
        C.g (C.coord (σ s)) (C.velocity σ s) (inChart q K (T - s, C.coord (σ s))).2 =
      (inChart q K (T - t, C.coord (σ t))).1 +
        C.g (C.coord (σ t)) (C.velocity σ t) (inChart q K (T - t, C.coord (σ t))).2 := by
  have h1 : IsRay (fun s => σ (-s)) (-b) (-a) := fun u hu v hv => by
    rw [hσ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩, abs_sub_comm]
    congr 1; ring
  have h2 : ∀ u ∈ Ioo a b, C.velocity (fun s => σ (-s)) (-u) = -C.velocity σ u := fun u hu => by
    have k1 : HasDerivAt (fun s => C.coord (σ s)) (C.velocity σ u) (-(-u)) := by
      rw [neg_neg]; exact C.hasDerivAt_ray hσ hm hu
    have k2 : HasDerivAt (fun s => C.coord (σ (-s))) (-C.velocity σ u) (-u) := by
      have k3 := HasDerivAt.scomp (g₁ := fun s => C.coord (σ s)) (-u) k1 (hasDerivAt_neg (-u))
      rw [neg_one_smul] at k3
      exact k3
    exact k2.deriv
  have h3 := C.pairing_eq hK h1 (fun u hu => hm _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (s := -s) (t := -t) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ T
  simp only [pairing, h2 s hs, h2 t ht, neg_neg, map_neg, neg_apply, sub_neg_eq_add, ← sub_eq_add_neg] at h3
  exact h3

/-- The derivative of the time component in the direction of a ray. -/
theorem fderiv_fst_ray (hK : K ∈ fields E X) (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r)
    (h0 : (0 : ℝ) ∈ Ioo a b) (T : ℝ) :
    (fderiv ℝ (inChart q K) (T, C.coord (σ 0)) (0, C.velocity σ 0)).1 =
      C.g (C.coord (σ 0)) (C.velocity σ 0) (fderiv ℝ (inChart q K) (T, C.coord (σ 0)) (1, 0)).2 := by
  have m0 := hm 0 (Ioo_subset_Icc_self h0)
  have hc2 := C.contDiffAt_ray hσ hm h0
  have hc := C.hasDerivAt_ray hσ hm h0
  have hL := ((contDiffAt_inChart hK (q := q) (z := (T, C.coord (σ 0))) (C.coord_target m0)).differentiableAt
    one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (inChart q K) (T, C.coord (σ 0))
  -- the covector of the velocity
  have hv : DifferentiableAt ℝ (C.velocity σ) 0 := by
    have k1 : ContDiffAt ℝ 1 (fderiv ℝ fun s => C.coord (σ s)) 0 := hc2.fderiv_right (by norm_num)
    exact (k1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ (fun s => C.g (C.coord (σ s))) 0 :=
    DifferentiableAt.comp (g := C.g) (f := fun s => C.coord (σ s)) 0
      ((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (C.near _ m0).2)).differentiableAt two_ne_zero)
      hc.differentiableAt
  have hG := (hg.clm_apply hv).hasDerivAt
  set G' := deriv (fun s => C.g (C.coord (σ s)) (C.velocity σ s)) 0
  have k1 : HasDerivAt (fun s => inChart q K (T + s, C.coord (σ s))) (L (1, C.velocity σ 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => (T + s, C.coord (σ s))) (l := inChart q K)
      (by simpa using hL) (hasDerivAt_pair ((hasDerivAt_id (0 : ℝ)).const_add T) hc)
  have k2 : HasDerivAt (fun s => inChart q K (T - s, C.coord (σ s))) (L (-1, C.velocity σ 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => (T - s, C.coord (σ s))) (l := inChart q K)
      (by simpa using hL) (hasDerivAt_pair ((hasDerivAt_id (0 : ℝ)).const_sub T) hc)
  have e1 := HasDerivAt.unique (hasDerivAt_sub' (hasDerivAt_fst' k1) (hG.clm_apply (hasDerivAt_snd' k1)))
    ((hasDerivAt_const (0 : ℝ) (C.pairing K σ (T + 0) 0)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs using C.pairing_eq hK hσ hm hs h0 T))
  have e2 := HasDerivAt.unique (hasDerivAt_add' (hasDerivAt_fst' k2) (hG.clm_apply (hasDerivAt_snd' k2)))
    ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs using C.pairing_eq_neg hK hσ hm hs h0 T))
  have d1 : L (1, C.velocity σ 0) = L (1, 0) + L (0, C.velocity σ 0) := by rw [← map_add]; simp
  have d2 : L (-1, C.velocity σ 0) = -L (1, 0) + L (0, C.velocity σ 0) := by rw [← map_neg, ← map_add]; simp
  simp only [add_zero, sub_zero, d1, d2, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, map_add,
    map_neg] at e1 e2
  linarith

/-- The derivative of the time component in space is the derivative of the space component in time. -/
theorem exists_fderiv_fst : ∃ r₀ > 0, ∀ x ∈ ball q r₀, x ∈ ball q C.r ∧ ∀ K ∈ fields E X, ∀ (T : ℝ) (v : E),
    (fderiv ℝ (inChart q K) (T, C.coord x) (0, v)).1 =
      C.g (C.coord x) v (fderiv ℝ (inChart q K) (T, C.coord x) (1, 0)).2 := by
  obtain ⟨r₀, h0, h⟩ := C.exists_rayFrom
  refine ⟨min r₀ C.r, lt_min h0 C.r_pos, fun x hx => ?_⟩
  have hx' : x ∈ ball q C.r := ball_subset_ball (min_le_right _ _) hx
  refine ⟨hx', fun K hK T v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, map_zero, zero_apply]; exact congrArg Prod.fst (map_zero _)
  obtain ⟨c, hc, hcv⟩ := exists_unit (fun v hv => C.form_pos (C.near x hx').2 hv) hv
  obtain ⟨k1, k2, k3, k4, -⟩ := h x (ball_subset_ball (min_le_left _ _) hx) r₀ h0 le_rfl _ hcv
  have k5 := C.fderiv_fst_ray hK k1 k2 ⟨by linarith, h0⟩ T
  rw [k3, k4, show ((0 : ℝ), c • v) = c • ((0 : ℝ), v) by simp, map_smul, map_smul] at k5
  exact mul_left_cancel₀ hc k5

omit [IsManifold 𝓘(ℝ, E) 2 X] [FiniteDimensional ℝ E] in
/-- The number `D(x, c(s))² / s²` tends to the square of the speed of the path `c` at `x`. -/
theorem tendsto_sq_dist {c : ℝ → E} {w : E} {x : X} (hx : x ∈ ball q C.r) (h0 : c 0 = C.coord x)
    (hc : HasDerivAt c w 0) :
    Tendsto (fun s => dist x ((extChartAt 𝓘(ℝ, E) q).symm (c s)) ^ 2 / s ^ 2) (𝓝[≠] 0) (𝓝 (C.g (C.coord x) w w)) := by
  have hxR := (C.near x hx).2
  have h1 : Tendsto (fun s => s⁻¹ • (c s - C.coord x)) (𝓝[≠] 0) (𝓝 w) := by
    have := hasDerivAt_iff_tendsto_slope_zero.1 hc
    simpa [h0] using this
  have h2 : Tendsto (fun s => C.g (C.coord x) (s⁻¹ • (c s - C.coord x)) (s⁻¹ • (c s - C.coord x))) (𝓝[≠] 0)
      (𝓝 (C.g (C.coord x) w w)) :=
    ((by fun_prop : Continuous fun v => C.g (C.coord x) v v).tendsto w).comp h1
  have h3 : Tendsto (fun s : ℝ => C.K * ‖s⁻¹ • (c s - C.coord x)‖ ^ 3 * |s|) (𝓝[≠] 0) (𝓝 0) := by
    have k1 : Tendsto (fun s : ℝ => |s|) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
    simpa using ((h1.norm.pow 3).const_mul C.K).mul k1
  refine tendsto_of_tendsto_of_dist h2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h3)
  have h4 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), c s ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R :=
    (hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rw [h0]; exact hxR))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h4, self_mem_nhdsWithin] with s hs hs0
  have h5 := C.metric.near (C.coord x) hxR _ hs
  beta_reduce at h5
  rw [C.symm_coord hx] at h5
  have hs0' : s ≠ 0 := hs0
  have hs1 : 0 < |s| := abs_pos.2 hs0'
  rw [dist_comm, Real.dist_eq]
  simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, norm_inv, Real.norm_eq_abs]
  have h6 : dist x ((extChartAt 𝓘(ℝ, E) q).symm (c s)) ^ 2 / s ^ 2 -
      s⁻¹ * (s⁻¹ * C.g (C.coord x) (c s - C.coord x) (c s - C.coord x)) =
      (dist x ((extChartAt 𝓘(ℝ, E) q).symm (c s)) ^ 2 - C.g (C.coord x) (c s - C.coord x) (c s - C.coord x)) /
        s ^ 2 := by field_simp
  rw [h6, abs_div, abs_of_nonneg (sq_nonneg s), div_le_iff₀ (by positivity)]
  refine h5.trans (le_of_eq ?_)
  rw [← sq_abs s]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- The change of coordinates preserves the scalar product. -/
theorem apply_transition {x : X} (hx : x ∈ ball q C.r) (C' : RayChart E x) (w : E) :
    C.g (C.coord x) (transition x q w) (transition x q w) = C'.g (C'.coord x) w w := by
  let c (s : ℝ) : E := C'.coord x + s • w
  have hc : HasDerivAt c w 0 := by
    have k := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (C'.coord x)
    rwa [one_smul] at k
  have hc0 : c 0 = C'.coord x := by simp [c]
  have h1 := C'.tendsto_sq_dist C'.center_mem hc0 hc
  have h3 : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) :=
    differentiableAt_transition (C.near x hx).1
  have h4 : HasDerivAt (fun s => extChartAt 𝓘(ℝ, E) q ((extChartAt 𝓘(ℝ, E) x).symm (c s))) (transition x q w) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) x).symm) (f := c)
      (by rw [hc0]; exact h3.hasFDerivAt) hc
  have h5 := C.tendsto_sq_dist hx (by rw [hc0]; exact congrArg _ (C'.symm_coord C'.center_mem)) h4
  refine tendsto_nhds_unique (h5.congr' ?_) h1
  have h6 : ContinuousAt (fun s => (extChartAt 𝓘(ℝ, E) x).symm (c s)) 0 :=
    ContinuousAt.comp (by rw [hc0]; exact continuousAt_extChartAt_symm x) hc.continuousAt
  have h7 : ∀ᶠ s in 𝓝 (0 : ℝ), (extChartAt 𝓘(ℝ, E) x).symm (c s) ∈ ball q C.r := by
    refine h6.eventually_mem (isOpen_ball.mem_nhds ?_)
    rw [hc0]; rw [C'.symm_coord C'.center_mem]; exact hx
  filter_upwards [h7.filter_mono nhdsWithin_le_nhds] with s hs
  exact congrArg (fun y => dist x y ^ 2 / s ^ 2) (C.symm_coord hs)

end RayChart

end PhysicalMemory
