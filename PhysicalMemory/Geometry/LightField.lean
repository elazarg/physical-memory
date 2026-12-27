module

public import PhysicalMemory.Geometry.Conformal
public import PhysicalMemory.Geometry.Directions
public import PhysicalMemory.Geometry.Rays

/-!
# Fields that preserve light

A field on a set of events of a chart that preserves, to first order, the equation for light between two events is
conformal. Light along a short ray in both directions gives two equations at each point.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
  {q : X}

namespace RayChart

/-- The distance in the chart. -/
noncomputable def D (_ : RayChart E q) (x y : E) : ℝ :=
  dist ((extChartAt 𝓘(ℝ, E) q).symm x) ((extChartAt 𝓘(ℝ, E) q).symm y)

/-- `K` preserves light between the events in `V`, to first order. -/
def IsLightField (C : RayChart E q) (V : Set (ℝ × E)) (K : ℝ × E → ℝ × E) : Prop :=
  ∀ z ∈ V, ∀ z' ∈ V, z.2 ≠ z'.2 → z'.1 - z.1 = C.D z.2 z'.2 →
    (K z').1 - (K z).1 = fderiv ℝ (fun p : E × E => C.D p.1 p.2) (z.2, z'.2) ((K z).2, (K z').2)

variable [FiniteDimensional ℝ E] (C : RayChart E q) {K : ℝ × E → ℝ × E} {V : Set (ℝ × E)} {σ : ℝ → X} {a b : ℝ}

/-- The equation for light along a ray. -/
theorem IsLightField.pairing (hK : C.IsLightField V K) (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r)
    {s t τ : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) (hsV : (τ + s, C.coord (σ s)) ∈ V)
    (htV : (τ + t, C.coord (σ t)) ∈ V) :
    (K (τ + s, C.coord (σ s))).1 - C.g (C.coord (σ s)) (C.velocity σ s) (K (τ + s, C.coord (σ s))).2 =
      (K (τ + t, C.coord (σ t))).1 - C.g (C.coord (σ t)) (C.velocity σ t) (K (τ + t, C.coord (σ t))).2 := by
  have ms := hm s (Ioo_subset_Icc_self hs)
  have mt := hm t (Ioo_subset_Icc_self ht)
  have hd : dist (σ s) (σ t) = t - s := by
    rw [hσ s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht), abs_of_pos (sub_pos.2 hst)]
  have hne : C.coord (σ s) ≠ C.coord (σ t) := fun h => by
    rw [C.coord_inj ms mt h, dist_self] at hd; linarith
  have hD : C.D (C.coord (σ s)) (C.coord (σ t)) = t - s := by rw [D, C.symm_coord ms, C.symm_coord mt, hd]
  have h1 := hK _ hsV _ htV hne (by rw [hD]; ring)
  have h2 := C.segments.hasFDerivAt_dist C.metric C.contDiffOn (fun _ _ => dist_nonneg)
    (q := (C.coord (σ s), C.coord (σ t))) (C.near₂ _ ms _ mt) (C.near _ ms).2 hne
  obtain ⟨V0, V1⟩ := C.velocity_ends hσ hm hs ht hst
  rw [V0, V1] at h2
  have h3 := congrArg (fun T : E × E →L[ℝ] ℝ => T ((K (τ + s, C.coord (σ s))).2, (K (τ + t, C.coord (σ t))).2))
    h2.fderiv
  have h4 := h1.trans h3
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at h4
  linarith

/-- The derivative of the covector of the velocity. -/
theorem hasDerivAt_momentum (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r)
    {t : ℝ} (ht : t ∈ Ioo a b) (w : E) :
    HasDerivAt (fun s => C.g (C.coord (σ s)) (C.velocity σ s) w)
      (fderiv ℝ C.g (C.coord (σ t)) w (C.velocity σ t) (C.velocity σ t) / 2) t := by
  have hab := ht.1.trans ht.2
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path hσ hab hm
  have h5 := (C.metric.hasDerivAt_momentum h1 h2 h3 w (t := t - a)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_sub_const t a
  have h6 : ∀ s ∈ Ioo a b, C.velocity σ s = p (s - a) := fun s hs =>
    C.velocity_eq hab h3 h4 (Ioo_subset_Icc_self hs) (C.hasDerivAt_ray hσ hm hs)
  have e1 := h4 t (Ioo_subset_Icc_self ht)
  have e2 : fderiv ℝ C.g (C.coord (σ t)) = C.g' (C.coord (σ t)) :=
    (C.metric.hasFDerivAt _ (C.near _ (hm t (Ioo_subset_Icc_self ht))).2).fderiv
  rw [e2, h6 t ht, e1]
  refine ((h5.div_const 2).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [h6 s hs, h4 s (Ioo_subset_Icc_self hs)]; ring

/-- A field that preserves light is conformal. -/
theorem exists_isConformal : ∃ r₀ > 0, ∀ (V : Set (ℝ × E)) (K : ℝ × E → ℝ × E), IsOpen V →
    (∀ z ∈ V, z.2 ∈ C.coord '' ball q r₀) → ContDiffOn ℝ 1 K V → C.IsLightField V K → IsConformal C.g V K := by
  obtain ⟨r₀, h0, hray⟩ := C.exists_rayFrom
  refine ⟨min r₀ C.r, lt_min h0 C.r_pos, fun V K hV hVr hKd hK => ?_⟩
  -- the equation for light in the direction of a unit vector
  have one : ∀ z ∈ V, ∀ v, C.g z.2 v v = 1 → (fderiv ℝ K z (1, v)).1 =
      fderiv ℝ C.g z.2 (K z).2 v v / 2 + C.g z.2 v (fderiv ℝ K z (1, v)).2 := by
    rintro ⟨τ, y⟩ hz v hv
    obtain ⟨x, hx, rfl⟩ : y ∈ C.coord '' ball q (min r₀ C.r) := hVr _ hz
    simp only at hv ⊢
    obtain ⟨k1, k2, k3, k4, -⟩ := hray x (ball_subset_ball (min_le_left _ _) hx) r₀ h0 le_rfl v hv
    set σ := C.rayFrom x r₀ v
    have m0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, h0⟩
    have hc := C.hasDerivAt_ray k1 k2 m0
    rw [k4] at hc
    have hL := ((hKd.contDiffAt (hV.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    set L := fderiv ℝ K (τ, C.coord x)
    have hgv : DifferentiableAt ℝ (fun s => C.g (C.coord (σ s)) (C.velocity σ s)) 0 := by
      have hv' : DifferentiableAt ℝ (C.velocity σ) 0 := by
        have j1 : ContDiffAt ℝ 1 (fderiv ℝ fun s => C.coord (σ s)) 0 :=
          (C.contDiffAt_ray k1 k2 m0).fderiv_right (by norm_num)
        exact (j1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
      have hg : DifferentiableAt ℝ (fun s => C.g (C.coord (σ s))) 0 :=
        DifferentiableAt.comp (g := C.g) (f := fun s => C.coord (σ s)) 0
          ((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds
            (C.near _ (k2 0 (Ioo_subset_Icc_self m0))).2)).differentiableAt two_ne_zero) hc.differentiableAt
      exact hg.clm_apply hv'
    have hG : ∀ w : E, deriv (fun s => C.g (C.coord (σ s)) (C.velocity σ s)) 0 w =
        fderiv ℝ C.g (C.coord x) w v v / 2 := fun w => by
      have j1 := hgv.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) w)
      simp only [map_zero, add_zero] at j1
      have j2 := C.hasDerivAt_momentum k1 k2 m0 w
      rw [k4, k3] at j2
      exact j1.unique j2
    have hp : HasDerivAt (fun s : ℝ => (τ + s, C.coord (σ s))) (1, v) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add τ).prodMk hc
    have hp0 : (τ + 0, C.coord (σ 0)) = (τ, C.coord x) := by rw [k3, add_zero]
    have hP : HasDerivAt (fun s => K (τ + s, C.coord (σ s))) (L (1, v)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => (τ + s, C.coord (σ s))) (l := K) (by rw [hp0]; exact hL) hp
    have h1 : HasDerivAt (fun s => (K (τ + s, C.coord (σ s))).1) (L (1, v)).1 0 := hP.fst
    have h2 : HasDerivAt (fun s => (K (τ + s, C.coord (σ s))).2) (L (1, v)).2 0 := hP.snd
    have h3 := h1.sub (hgv.hasDerivAt.clm_apply h2)
    have hV0 : ∀ᶠ s in 𝓝 (0 : ℝ), (τ + s, C.coord (σ s)) ∈ V :=
      hp.continuousAt.eventually_mem (by rw [hp0]; exact hV.mem_nhds hz)
    have hz0 : (τ + 0, C.coord (σ 0)) ∈ V := by rw [hp0]; exact hz
    have h4 := h3.unique ((hasDerivAt_const (0 : ℝ) ((K (τ + 0, C.coord (σ 0))).1 -
      C.g (C.coord (σ 0)) (C.velocity σ 0) (K (τ + 0, C.coord (σ 0))).2)).congr_of_eventuallyEq (by
        filter_upwards [hV0, isOpen_Ioo.mem_nhds m0] with s hs hs'
        rcases lt_trichotomy s 0 with k | rfl | k
        · exact hK.pairing C k1 k2 hs' m0 k hs hz0
        · rfl
        · exact (hK.pairing C k1 k2 m0 hs' k hz0 hs).symm))
    rw [hG, k3, k4, add_zero] at h4
    linarith
  -- the two equations for a unit vector
  have key : ∀ z ∈ V, ∀ v, C.g z.2 v v = 1 → (fderiv ℝ K z (0, v)).1 = C.g z.2 v (fderiv ℝ K z (1, 0)).2 ∧
      (fderiv ℝ K z (1, 0)).1 = fderiv ℝ C.g z.2 (K z).2 v v / 2 + C.g z.2 v (fderiv ℝ K z (0, v)).2 := by
    intro z hz v hv
    have e1 := one z hz v hv
    have e2 := one z hz (-v) (by simpa using hv)
    have d1 : fderiv ℝ K z (1, v) = fderiv ℝ K z (1, 0) + fderiv ℝ K z (0, v) := by rw [← map_add]; simp
    have d2 : fderiv ℝ K z (1, -v) = fderiv ℝ K z (1, 0) - fderiv ℝ K z (0, v) := by rw [← map_sub]; simp
    rw [d1] at e1
    rw [d2] at e2
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, map_add, map_sub, map_neg, neg_apply] at e1 e2
    constructor <;> linarith
  refine ⟨hKd, fun z hz v => ?_, fun z hz v => ?_⟩
  all_goals
    by_cases hv : v = 0
    · subst hv
      have : fderiv ℝ K z (0, 0) = 0 := map_zero _
      simp [this]
    have hR : z.2 ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := by
      obtain ⟨x, hx, hx'⟩ := hVr z hz
      rw [← hx']; exact (C.near x (ball_subset_ball (min_le_right _ _) hx)).2
    obtain ⟨c, hc, hcv⟩ := exists_unit (g := C.g z.2) (fun v hv => by
      have h1 := C.metric.lower z.2 hR v
      have h2 : 0 < ‖v‖ ^ 2 := by positivity
      exact pos_of_mul_pos_right (h2.trans_le h1) (zero_le_one.trans C.metric.one_le)) hv
    obtain ⟨h1, h2⟩ := key z hz _ hcv
    have h3 : fderiv ℝ K z (0, c • v) = c • fderiv ℝ K z (0, v) := by rw [← map_smul]; simp
    rw [h3] at h1 h2
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_eq_mul] at h1 h2 hcv
  · exact mul_left_cancel₀ hc h1
  · have h4 : (fderiv ℝ K z (1, 0)).1 * (c * (c * C.g z.2 v v)) = (fderiv ℝ K z (1, 0)).1 := by rw [hcv, mul_one]
    refine mul_left_cancel₀ (mul_ne_zero hc hc) ?_
    linear_combination -h4 - h2

end RayChart

end PhysicalMemory
