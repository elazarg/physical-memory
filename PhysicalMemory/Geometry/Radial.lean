module

public import PhysicalMemory.Geometry.Christoffel
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The radial field and its covariant derivative

Let `V` be the gradient of `f`, with `|V|² = 2f - kf²`. Examples include `f = ρ² / 2` for `k = 0` and `f = 1 - cos ρ`
for `k = 1`, where `ρ` is the distance from a point. We derive the equation for the covariant derivative of `V`
along itself, keeping the curvature term explicit.

In constant curvature `k`, the defect `N v = ∇_v V - (1 - kf) v` satisfies a homogeneous linear equation along `V`.
It vanishes along a ray on which its norm is at most a multiple of the length of `V`. This is the main step for
the law of cosines in Section 5 of `notes/CUTPOINTS.md`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `V` is the gradient of `f`, and `|V|² = 2f - kf²`, on `W`. The parameter `k` need not equal the curvature. -/
structure RadialField (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) (k : ℝ) (f : E → ℝ) (V : E → E)
    (W : Set E) : Prop where
  isOpen : IsOpen W
  leviCivita : LeviCivita g Γ W
  differentiableAt : ∀ x ∈ W, DifferentiableAt ℝ Γ x
  contDiffOn : ContDiffOn ℝ 2 V W
  gradient : ∀ x ∈ W, HasFDerivAt f (g x (V x)) x
  sq : ∀ x ∈ W, g x (V x) (V x) = 2 * f x - k * f x ^ 2

namespace RadialField

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {k : ℝ} {f : E → ℝ} {V : E → E} {W : Set E} {x : E}

/-- The covariant derivative of `V`. -/
noncomputable def cov (Γ : E → E →L[ℝ] E →L[ℝ] E) (V : E → E) (x : E) : E →L[ℝ] E :=
  fderiv ℝ V x + (Γ x).flip (V x)

theorem cov_apply (v : E) : cov Γ V x v = fderiv ℝ V x v + Γ x v (V x) := rfl

variable (h : RadialField g Γ k f V W)
include h

theorem hasFDerivAt (hx : x ∈ W) : HasFDerivAt V (fderiv ℝ V x) x :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt

theorem hasFDerivAt' (hx : x ∈ W) : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) x) x :=
  (((h.contDiffOn.fderiv_of_isOpen h.isOpen (m := 1) (by norm_num)).contDiffAt
    (h.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt

/-- The derivative of a product of fields. -/
theorem hasFDerivAt_apply (hx : x ∈ W) (w v : E) :
    HasFDerivAt (fun y => g y (V y) w) (((ContinuousLinearMap.apply ℝ ℝ w).comp ((fderiv ℝ g x).flip (V x))) +
      ((ContinuousLinearMap.apply ℝ ℝ w).comp ((g x).comp (fderiv ℝ V x)))) x ∧
    fderiv ℝ g x v (V x) w + g x (fderiv ℝ V x v) w = g x (cov Γ V x v) w + g x (V x) (Γ x v w) := by
  constructor
  · have k1 := ((h.leviCivita.metric x hx).clm_apply (h.hasFDerivAt hx)).clm_apply (hasFDerivAt_const w x)
    refine k1.congr_fderiv ?_
    ext v; simp [add_comm]
  · rw [h.leviCivita.compatible x hx, cov_apply, map_add, add_apply]; ring

theorem symm (hx : x ∈ W) (v w : E) : g x (cov Γ V x v) w = g x (cov Γ V x w) v := by
  have key := fun w v => (h.hasFDerivAt_apply hx w v).2
  have k0 : HasFDerivAt (fun y => g y (V y)) (((g x).comp (fderiv ℝ V x)) + (fderiv ℝ g x).flip (V x)) x :=
    (h.leviCivita.metric x hx).clm_apply (h.hasFDerivAt hx)
  have k1 := second_derivative_symmetric_of_eventually (f := f) (by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.gradient y hy) k0 v w
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at k1
  have k2 := key w v
  have k3 := key v w
  rw [h.leviCivita.torsion x hx w v] at k3
  linarith

theorem cov_self (hx : x ∈ W) : cov Γ V x (V x) = (1 - k * f x) • V x := by
  have hL := h.leviCivita
  have k1 : ∀ v, g x (cov Γ V x v) (V x) = (1 - k * f x) * g x (V x) v := fun v => by
    have a1 := ((hL.metric x hx).clm_apply (h.hasFDerivAt hx)).clm_apply (h.hasFDerivAt hx)
    have a2 := ((h.gradient x hx).const_mul 2).sub (((h.gradient x hx).pow 2).const_mul k)
    have a3 := congrArg (fun T : E →L[ℝ] ℝ => T v) (a1.unique (a2.congr_of_eventuallyEq (by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.sq y hy)))
    simp [hL.compatible x hx] at a3
    rw [cov_apply, map_add, add_apply]
    have a4 := hL.symm x hx (V x) (Γ x v (V x))
    have a5 := hL.symm x hx (V x) (fderiv ℝ V x v)
    linarith
  by_contra hne
  have k2 := hL.pos x hx _ (sub_ne_zero.2 hne)
  have k3 : ∀ w, g x (cov Γ V x (V x) - (1 - k * f x) • V x) w = 0 := fun w => by
    have := (h.symm hx (V x) w).trans (k1 w)
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]; linarith
  exact k2.ne' (k3 _)

theorem hasFDerivAt_cov (hx : x ∈ W) : ∃ T : E →L[ℝ] E →L[ℝ] E, HasFDerivAt (cov Γ V) T x ∧ ∀ v w,
    T v w = fderiv ℝ (fderiv ℝ V) x v w + fderiv ℝ Γ x v w (V x) + Γ x w (fderiv ℝ V x v) := by
  have k1 := (ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.hasFDerivAt.comp x
    (h.differentiableAt x hx).hasFDerivAt
  have k2 := (h.hasFDerivAt' hx).add (k1.clm_apply (h.hasFDerivAt hx))
  refine ⟨_, k2, fun v w => ?_⟩
  simp
  abel

/-- The derivative of the covariant derivative of `V` along `V`. -/
theorem fderiv_cov_general (hx : x ∈ W) (v : E) : fderiv ℝ (cov Γ V) x (V x) v =
    (1 - k * f x) • cov Γ V x v - cov Γ V x (cov Γ V x v) - (k * g x (V x) v) • V x +
      curv Γ x (V x) v (V x) + cov Γ V x (Γ x (V x) v) - Γ x (V x) (cov Γ V x v) := by
  have hL := h.leviCivita
  obtain ⟨T, hT, hT'⟩ := h.hasFDerivAt_cov hx
  have k1 := hT.clm_apply (h.hasFDerivAt hx)
  have k2 := (((h.gradient x hx).const_mul k).const_sub 1).smul (h.hasFDerivAt hx)
  have k3 := congrArg (fun S : E →L[ℝ] E => S v) (k1.unique (k2.congr_of_eventuallyEq (by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.cov_self hy)))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, hT'] at k3
  have k4 : fderiv ℝ (fderiv ℝ V) x (V x) v = fderiv ℝ (fderiv ℝ V) x v (V x) :=
    second_derivative_symmetric_of_eventually (by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using h.hasFDerivAt hy) (h.hasFDerivAt' hx) _ _
  have k5 := h.cov_self hx
  have k6 : fderiv ℝ V x v = cov Γ V x v - Γ x v (V x) := by rw [cov_apply]; abel
  have k7 : fderiv ℝ V x (V x) = (1 - k * f x) • V x - Γ x (V x) (V x) := by rw [← k5, cov_apply]; abel
  rw [hT.fderiv, hT', k4, k7]
  rw [k6] at k3
  rw [hL.torsion x hx (V x) v]
  simp only [curv, map_sub, map_smul, smul_eq_mul] at k3 ⊢
  linear_combination (norm := module) k3

/-- In constant curvature the curvature and gradient terms combine. -/
theorem fderiv_cov (hx : x ∈ W)
    (hk : ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)) (v : E) : fderiv ℝ (cov Γ V) x (V x) v =
    (1 - k * f x) • cov Γ V x v - cov Γ V x (cov Γ V x v) - (k * g x (V x) (V x)) • v +
      cov Γ V x (Γ x (V x) v) - Γ x (V x) (cov Γ V x v) := by
  rw [h.fderiv_cov_general hx, hk, h.leviCivita.symm x hx v (V x)]
  module

/-- The defect of the law of cosines. -/
noncomputable def defect (Γ : E → E →L[ℝ] E →L[ℝ] E) (k : ℝ) (f : E → ℝ) (V : E → E) (x : E) : E →L[ℝ] E :=
  cov Γ V x - (1 - k * f x) • ContinuousLinearMap.id ℝ E

theorem differentiableAt_defect (hx : x ∈ W) : DifferentiableAt ℝ (defect Γ k f V) x := by
  obtain ⟨T, hT, -⟩ := h.hasFDerivAt_cov hx
  have hs := (((h.gradient x hx).const_mul k).const_sub 1).smul_const (ContinuousLinearMap.id ℝ E)
  exact (hT.sub hs).differentiableAt

/-- The radial Riccati equation. The curvature term is the difference between
the actual curvature and that of the model with curvature `k`. -/
theorem fderiv_defect (hx : x ∈ W) (v : E) :
    fderiv ℝ (defect Γ k f V) x (V x) v =
      curv Γ x (V x) v (V x) + k • (g x (V x) (V x) • v - g x (V x) v • V x) -
      (defect Γ k f V x (defect Γ k f V x v) + (1 - k * f x) • defect Γ k f V x v) +
      defect Γ k f V x (Γ x (V x) v) - Γ x (V x) (defect Γ k f V x v) := by
  obtain ⟨T, hT, -⟩ := h.hasFDerivAt_cov hx
  have hs := (((h.gradient x hx).const_mul k).const_sub 1).smul_const (ContinuousLinearMap.id ℝ E)
  have hd : HasFDerivAt (defect Γ k f V) _ x := hT.sub hs
  rw [hd.fderiv, ← hT.fderiv]
  simp only [defect, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, map_sub, map_smul, h.fderiv_cov_general hx, smul_eq_mul]
  module

omit h in
/-- At `k = 0` the defect is the Hessian of `f` minus the identity.
Its derivative along the gradient has a curvature term, with no assumption on its sign. -/
theorem fderiv_defect_zero (h₀ : RadialField g Γ 0 f V W) (hx : x ∈ W) (v : E) :
    fderiv ℝ (defect Γ 0 f V) x (V x) v =
      -defect Γ 0 f V x v - defect Γ 0 f V x (defect Γ 0 f V x v) + curv Γ x (V x) v (V x) +
      defect Γ 0 f V x (Γ x (V x) v) - Γ x (V x) (defect Γ 0 f V x v) := by
  rw [h₀.fderiv_defect hx]
  simp only [zero_mul, sub_zero, one_smul, zero_smul]
  abel

theorem hasFDerivAt_defect (hx : x ∈ W)
    (hk : ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)) :
    ∃ T : E →L[ℝ] E →L[ℝ] E, HasFDerivAt (defect Γ k f V) T x ∧
    T (V x) = -(cov Γ V x ∘L defect Γ k f V x) + defect Γ k f V x ∘L Γ x (V x) - Γ x (V x) ∘L defect Γ k f V x := by
  refine ⟨_, (h.differentiableAt_defect hx).hasFDerivAt, ?_⟩
  ext v
  rw [h.fderiv_defect hx, hk, h.leviCivita.symm x hx v (V x)]
  simp only [defect, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_sub, map_smul]
  module

/-- Along a ray from the centre of `f` the defect satisfies a linear equation, so it vanishes. `S` is the length of
`V` on the ray. -/
theorem defect_eq_zero
    (hk : ∀ x ∈ W, ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ))
    {c c' : ℝ → E} {S : ℝ → ℝ} {ℓ M : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = S t • c' t)
    (hS : ∀ t ∈ Ioc 0 ℓ, HasDerivAt S (1 - k * f (c t)) t) (hS0 : Tendsto S (𝓝[>] 0) (𝓝 0))
    (hS1 : ∀ t ∈ Ioc 0 ℓ, S t ≠ 0) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Ioc 0 ℓ, ‖defect Γ k f V (c t)‖ ≤ M * |S t|) (hM' : ∀ t ∈ Ioc 0 ℓ,
      ‖Γ (c t) (c' t)‖ ≤ M) {t : ℝ} (ht : t ∈ Ioc 0 ℓ) : defect Γ k f V (c t) = 0 := by
  set N := fun t => defect Γ k f V (c t) with hN
  set A := fun t => S t • N t with hA
  -- the equation
  have key : ∀ t ∈ Ioc 0 ℓ, ∃ A', HasDerivAt A A' t ∧ ‖A'‖ ≤ 3 * M * ‖A t‖ := fun t ht => by
    obtain ⟨T, hT, hT'⟩ := h.hasFDerivAt_defect (hm t ht) (hk _ (hm t ht))
    have k1 := hT.comp_hasDerivAt t (hc t ht)
    have k2 : S t • T (c' t) = -(cov Γ V (c t) ∘L N t) + S t • (N t ∘L Γ (c t) (c' t) - Γ (c t) (c' t) ∘L N t) := by
      rw [← map_smul, ← hV t ht, hT', hV t ht]
      ext v
      simp only [hN, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_smul]
      module
    have k3 : cov Γ V (c t) = N t + (1 - k * f (c t)) • ContinuousLinearMap.id ℝ E := by simp [hN, defect]
    refine ⟨_, (hS t ht).smul k1, ?_⟩
    have e : S t • T (c' t) + (1 - k * f (c t)) • N t =
        -(N t ∘L N t) + S t • (N t ∘L Γ (c t) (c' t) - Γ (c t) (c' t) ∘L N t) := by
      rw [k2, k3]; ext v
      simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      module
    rw [e]
    have n0 : ‖A t‖ = |S t| * ‖N t‖ := by rw [hA, norm_smul, Real.norm_eq_abs]
    have n1 := norm_nonneg (N t)
    have n2 : ‖N t ∘L N t‖ ≤ M * |S t| * ‖N t‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) n1)
    have n3 : ‖N t ∘L Γ (c t) (c' t) - Γ (c t) (c' t) ∘L N t‖ ≤ 2 * M * ‖N t‖ := by
      refine (norm_sub_le _ _).trans ?_
      have a1 := (ContinuousLinearMap.opNorm_comp_le (N t) (Γ (c t) (c' t))).trans
        (mul_le_mul_of_nonneg_left (hM' t ht) n1)
      have a2 := (ContinuousLinearMap.opNorm_comp_le (Γ (c t) (c' t)) (N t)).trans
        (mul_le_mul_of_nonneg_right (hM' t ht) n1)
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, n0]
    have n4 := mul_le_mul_of_nonneg_left n3 (abs_nonneg (S t))
    linarith
  -- the bound of Gronwall
  have small : ∀ s ∈ Ioc 0 t, ‖A t‖ ≤ M * |S s| ^ 2 * Real.exp (3 * M * t) := fun s hs => by
    have hsub : ∀ r ∈ Icc s t, r ∈ Ioc 0 ℓ := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans ht.2⟩
    choose! A' h1 h2 using key
    have k := norm_le_gronwallBound_of_norm_deriv_right_le (f := A) (f' := A') (δ := M * |S s| ^ 2) (K := 3 * M)
      (ε := 0)
      (fun r hr => (h1 r (hsub r hr)).continuousAt.continuousWithinAt)
      (fun r hr => (h1 r (hsub r (Ico_subset_Icc_self hr))).hasDerivWithinAt) (by
        rw [hA, norm_smul, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left (hM s (hsub s ⟨le_rfl, hs.2⟩)) (abs_nonneg (S s))
        linarith)
      (fun r hr => by rw [add_zero]; exact h2 r (hsub r (Ico_subset_Icc_self hr))) t ⟨hs.2, le_rfl⟩
    rw [gronwallBound_ε0] at k
    refine k.trans ?_
    gcongr
    linarith [hs.1]
  have k1 : Tendsto (fun s => M * |S s| ^ 2 * Real.exp (3 * M * t)) (𝓝[>] 0) (𝓝 0) := by
    have := (((hS0.abs.pow 2).const_mul M).mul_const (Real.exp (3 * M * t)))
    simpa using this
  have k2 : ‖A t‖ ≤ 0 := ge_of_tendsto k1 (by
    filter_upwards [Ioc_mem_nhdsGT ht.1] with s hs using small s hs)
  have k3 : S t • N t = 0 := norm_le_zero_iff.1 k2
  exact (smul_eq_zero.1 k3).resolve_left (hS1 t ht)

/-- The same with bounds only close to the beginning of the ray. -/
theorem defect_eq_zero_of_eventually
    (hk : ∀ x ∈ W, ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ))
    {c c' : ℝ → E} {S : ℝ → ℝ} {ℓ M : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = S t • c' t)
    (hS : ∀ t ∈ Ioc 0 ℓ, HasDerivAt S (1 - k * f (c t)) t) (hS0 : Tendsto S (𝓝[>] 0) (𝓝 0))
    (hS1 : ∀ t ∈ Ioc 0 ℓ, S t ≠ 0) (hc' : ContinuousOn c' (Ioc 0 ℓ))
    (hM : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖defect Γ k f V (c t)‖ ≤ M * |S t| ∧ ‖Γ (c t) (c' t)‖ ≤ M) {t : ℝ}
    (ht : t ∈ Ioc 0 ℓ) : defect Γ k f V (c t) = 0 := by
  have hSc : ContinuousOn S (Ioc 0 ℓ) := fun t ht => (hS t ht).continuousAt.continuousWithinAt
  have k1 : ContinuousOn (fun t => ‖defect Γ k f V (c t)‖ / |S t|) (Ioc 0 ℓ) := by
    refine ContinuousOn.div (ContinuousOn.norm fun t ht => ?_) hSc.abs fun t ht => abs_ne_zero.2 (hS1 t ht)
    exact ((h.differentiableAt_defect (hm t ht)).continuousAt.comp (hc t ht).continuousAt).continuousWithinAt
  have k2 : ContinuousOn (fun t => ‖Γ (c t) (c' t)‖) (Ioc 0 ℓ) := by
    refine (ContinuousOn.clm_apply (fun t ht => ?_) hc').norm
    exact ((h.differentiableAt _ (hm t ht)).continuousAt.comp (hc t ht).continuousAt).continuousWithinAt
  obtain ⟨ε, hε, hε'⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hM
  have hsub : Icc ε ℓ ⊆ Ioc 0 ℓ := fun t ht => ⟨lt_of_lt_of_le hε ht.1, ht.2⟩
  obtain ⟨M₁, h1⟩ := (isCompact_Icc.bddAbove_image (k1.mono hsub))
  obtain ⟨M₂, h2⟩ := (isCompact_Icc.bddAbove_image (k2.mono hsub))
  have b1 : M ≤ max (max M 0) (max M₁ M₂) := (le_max_left _ _).trans (le_max_left _ _)
  have b0 : 0 ≤ max (max M 0) (max M₁ M₂) := (le_max_right _ _).trans (le_max_left _ _)
  refine h.defect_eq_zero hk hc hm hV hS hS0 hS1 b0 (fun s hs => ?_) (fun s hs => ?_) ht
  · rcases le_or_gt s ε with k | k
    · exact (hε' ⟨hs.1, k⟩).1.trans (mul_le_mul_of_nonneg_right b1 (abs_nonneg _))
    · have := h1 (mem_image_of_mem _ (show s ∈ Icc ε ℓ from ⟨k.le, hs.2⟩))
      rw [← div_le_iff₀ (abs_pos.2 (hS1 s hs))]
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt s ε with k | k
    · exact (hε' ⟨hs.1, k⟩).2.trans b1
    · have := h2 (mem_image_of_mem _ (show s ∈ Icc ε ℓ from ⟨k.le, hs.2⟩))
      exact this.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The second derivative along a geodesic is the Hessian evaluated on its velocity. -/
theorem hasDerivAt_geodesic_general {γ γ' : ℝ → E} {t : ℝ} (hx : γ t ∈ W)
    (h1 : HasDerivAt γ (γ' t) t) (h2 : HasDerivAt γ' (-Γ (γ t) (γ' t) (γ' t)) t) :
    HasDerivAt (fun s => f (γ s)) (g (γ t) (V (γ t)) (γ' t)) t ∧
      HasDerivAt (fun s => g (γ s) (V (γ s)) (γ' s)) (g (γ t) (cov Γ V (γ t) (γ' t)) (γ' t)) t := by
  have hL := h.leviCivita
  refine ⟨(h.gradient _ hx).comp_hasDerivAt t h1, ?_⟩
  have k1 := (((hL.metric _ hx).comp_hasDerivAt t h1).clm_apply ((h.hasFDerivAt hx).comp_hasDerivAt t h1)).clm_apply h2
  refine k1.congr_deriv ?_
  simp [cov_apply, hL.compatible _ hx]
  ring

/-- Where the defect vanishes, `f` satisfies `f'' = 1 - kf` along geodesics. -/
theorem hasDerivAt_geodesic {γ γ' : ℝ → E} {t : ℝ} (hx : γ t ∈ W) (h0 : defect Γ k f V (γ t) = 0)
    (h1 : HasDerivAt γ (γ' t) t) (h2 : HasDerivAt γ' (-Γ (γ t) (γ' t) (γ' t)) t) :
    HasDerivAt (fun s => f (γ s)) (g (γ t) (V (γ t)) (γ' t)) t ∧
      HasDerivAt (fun s => g (γ s) (V (γ s)) (γ' s)) ((1 - k * f (γ t)) * g (γ t) (γ' t) (γ' t)) t := by
  have k2 : cov Γ V (γ t) (γ' t) = (1 - k * f (γ t)) • γ' t := by
    have := congrArg (fun T : E →L[ℝ] E => T (γ' t)) h0
    simpa [defect, sub_eq_zero] using this
  obtain ⟨h₁, h₂⟩ := h.hasDerivAt_geodesic_general hx h1 h2
  exact ⟨h₁, by simpa only [k2, map_smul, smul_apply, smul_eq_mul] using h₂⟩

end RadialField

end PhysicalMemory
