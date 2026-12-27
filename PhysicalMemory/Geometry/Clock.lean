module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicalMemory.Geometry.Distance

/-!
# Clocks on light rays

A path of unit speed that is not in line with an event `P` defines a function on the events close to `P`: the time at
which a signal has to leave the path in order to arrive exactly at the event. It is twice continuously differentiable,
and its derivative is a multiple of the one of the light cone.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LocalMetric

variable [FiniteDimensional ℝ E] {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
  {o : E} {R K ℓ : ℝ} {γ p : ℝ → E} (H : LocalMetric D g g' o R K)

include H

theorem isInvertible {y : E} (hy : y ∈ ball o R) : (g y).IsInvertible := by
  have hinj : Function.Injective (g y) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 := H.lower y hy v
    rw [hv, zero_apply, mul_zero] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (g y).toLinearMap hinj hfin).toContinuousLinearEquiv, by ext; rfl⟩

/-- A shortest path is twice continuously differentiable. -/
theorem contDiffOn_path (hg : ContDiffOn ℝ 2 g (ball o R)) (hγ : IsShortest D o R γ ℓ) (hp : Continuous p)
    (hd : ∀ t, HasDerivAt γ (p t) t) : ContDiffOn ℝ 2 γ (Ioo 0 ℓ) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hm : ∀ t ∈ Ioo 0 ℓ, γ t ∈ ball o R := fun t ht => hγ.mem t (Ioo_subset_Icc_self ht)
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by
    rw [funext fun t => (hd t).deriv]; exact hp⟩
  have hgγ : ContDiffOn ℝ 1 (fun t => g (γ t)) (Ioo 0 ℓ) := (hg.of_le one_le_two).comp hγ1.contDiffOn hm
  have hM : ContDiffOn ℝ 1 (fun t => (2 : ℝ) • g (γ t) (p t)) (Ioo 0 ℓ) := by
    refine contDiffOn_clm_apply.2 fun v => ?_
    have h1 : ∀ t ∈ Ioo 0 ℓ, HasDerivAt (fun t => ((2 : ℝ) • g (γ t) (p t)) v) (g' (γ t) v (p t) (p t)) t := fun t ht =>
      H.hasDerivAt_momentum hγ hp hd v ht
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).2
      ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
    refine ContinuousOn.congr ?_ fun t ht => (h1 t ht).deriv
    exact (((H.continuousOn'.comp hγ1.continuous.continuousOn hm).clm_apply continuousOn_const).clm_apply
      hp.continuousOn).clm_apply hp.continuousOn
  have hp1 : ContDiffOn ℝ 1 p (Ioo 0 ℓ) := by
    have h1 : ContDiffOn ℝ 1 (fun t => (2⁻¹ : ℝ) • (g (γ t)).inverse ((2 : ℝ) • g (γ t) (p t))) (Ioo 0 ℓ) :=
      ContDiffOn.const_smul _ (ContDiffOn.clm_apply (fun t ht =>
        ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) (f := fun t => g (γ t)) t
          (H.isInvertible (hm t ht)).contDiffAt_map_inverse (hgγ t ht)) hM)
    refine h1.congr fun t ht => ?_
    rw [map_smul, smul_smul, (H.isInvertible (hm t ht)).inverse_apply_self]
    norm_num
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).2
    ⟨fun t _ => (hd t).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hp1.congr fun t _ => (hd t).deriv

end LocalMetric

namespace Segments

/-- The unit velocities of the shortest path at its ends. -/
noncomputable def firstVelocity (D : E → E → ℝ) (S : E × E → C(Times, E)) (e : OpenPartialHomeomorph (E × E) (E × E))
    (q : E × E) : E := (2 / D q.1 q.2) • S (e.symm q) first
@[inherit_doc firstVelocity]
noncomputable def lastVelocity (D : E → E → ℝ) (S : E × E → C(Times, E)) (e : OpenPartialHomeomorph (E × E) (E × E))
    (q : E × E) : E := (2 / D q.1 q.2) • S (e.symm q) last

variable [FiniteDimensional ℝ E] {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
  {o : E} {R K : ℝ} {S : E × E → C(Times, E)} {e : OpenPartialHomeomorph (E × E) (E × E)} {n : ℕ}

omit [FiniteDimensional ℝ E] in
theorem dist_pos (P : Segments D o R S e n) {q : E × E} (hq : q ∈ e.target) (hne : q.1 ≠ q.2) : 0 < D q.1 q.2 := by
  obtain ⟨γ, p, h, -⟩ := P.path _ (e.map_target hq) (by rwa [e.right_inv hq])
  rw [e.right_inv hq] at h
  exact h.pos

omit [FiniteDimensional ℝ E] in
/-- The derivative of the distance off the diagonal. -/
theorem hasFDerivAt_dist (P : Segments D o R S e n) (H : LocalMetric D g g' o R K) (hg : ContDiffOn ℝ 2 g (ball o R))
    (hD : ∀ a b, 0 ≤ D a b) {q : E × E} (hq : q ∈ e.target) (h1 : q.1 ∈ ball o R) (hne : q.1 ≠ q.2) :
    HasFDerivAt (fun q : E × E => D q.1 q.2) ((g q.2 (lastVelocity D S e q)).comp (.snd ℝ E E) -
      (g q.1 (firstVelocity D S e q)).comp (.fst ℝ E E)) q := by
  have h2 := P.dist_pos hq hne
  have h3 := (P.hasFDerivAt_sq_dist H hg hq h1).sqrt (by positivity)
  simp only [Real.sqrt_sq (hD _ _)] at h3
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [sqDeriv, firstVelocity, lastVelocity, map_smul, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_dist (P : Segments D o R S e n) (H : LocalMetric D g g' o R K) (hg : ContDiffOn ℝ 2 g (ball o R))
    (hD : ∀ a b, 0 ≤ D a b) {q : E × E} (hq : q ∈ e.target) (h1 : q.1 ∈ ball o R) (h2 : q.2 ∈ ball o R)
    (hne : q.1 ≠ q.2) : ContDiffAt ℝ 2 (fun q : E × E => D q.1 q.2) q := by
  have h3 := (P.contDiffOn_sq_dist H hg).contDiffAt
    ((e.open_target.inter (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨hq, h1, h2⟩)
  have h4 := h3.sqrt (pow_pos (P.dist_pos hq hne) 2).ne'
  simpa only [Real.sqrt_sq (hD _ _)] using h4

/-- The time at which a signal leaves the path `c` in order to arrive at an event. -/
theorem exists_clock (P : Segments D o R S e n) (H : LocalMetric D g g' o R K) (hg : ContDiffOn ℝ 2 g (ball o R))
    (hD : ∀ a b, 0 ≤ D a b) {c : ℝ → E} {c' y x : E} {t τ : ℝ} (hc : ContDiffAt ℝ 2 c τ) (hc' : HasDerivAt c c' τ)
    (hy : c τ = y) (hq : (y, x) ∈ e.target) (hyR : y ∈ ball o R) (hxR : x ∈ ball o R) (hne : y ≠ x)
    (ht : t - τ = D y x) (htr : g y (firstVelocity D S e (y, x)) c' ≠ 1) :
    ∃ U : ℝ × E → ℝ, ContDiffAt ℝ 2 U (t, x) ∧ U (t, x) = τ ∧
      (∀ᶠ z : (ℝ × E) × ℝ in 𝓝 ((t, x), τ), z.1.1 - z.2 = D (c z.2) z.1.2 ↔ U z.1 = z.2) ∧
      ∀ w : ℝ × E, fderiv ℝ U (t, x) w =
        (1 - g y (firstVelocity D S e (y, x)) c')⁻¹ * (w.1 - g x (lastVelocity D S e (y, x)) w.2) := by
  subst hy
  let F (z : (ℝ × E) × ℝ) : ℝ := z.1.1 - z.2 - D (c z.2) z.1.2
  let u : (ℝ × E) × ℝ := ((t, x), τ)
  have hF0 : F u = 0 := by simp only [F, u, ht, sub_self]
  have hF : ContDiffAt ℝ 2 F u := by
    refine ContDiffAt.sub (by fun_prop) ?_
    exact ContDiffAt.comp (g := fun q : E × E => D q.1 q.2) (f := fun z : (ℝ × E) × ℝ => (c z.2, z.1.2)) u
      (P.contDiffAt_dist H hg hD hq hyR hxR hne) ((ContDiffAt.comp u hc contDiffAt_snd).prodMk (by fun_prop))
  set a := g (c τ) (firstVelocity D S e (c τ, x))
  set b := g x (lastVelocity D S e (c τ, x))
  have hF' : ∀ w : (ℝ × E) × ℝ, fderiv ℝ F u w = w.1.1 - w.2 - (b w.1.2 - a (w.2 • c')) := fun w => by
    have h1 : HasFDerivAt (fun z : (ℝ × E) × ℝ => (c z.2, z.1.2))
        (((ContinuousLinearMap.toSpanSingleton ℝ c').comp (.snd ℝ (ℝ × E) ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ E).comp (.fst ℝ (ℝ × E) ℝ))) u :=
      (HasFDerivAt.comp u (g := c) hc'.hasFDerivAt hasFDerivAt_snd).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ E).comp (.fst ℝ (ℝ × E) ℝ)).hasFDerivAt)
    have h2 := HasFDerivAt.comp (g := fun q : E × E => D q.1 q.2) u (P.hasFDerivAt_dist H hg hD hq hyR hne) h1
    have h3 : HasFDerivAt (fun z : (ℝ × E) × ℝ => z.1.1 - z.2)
        ((ContinuousLinearMap.fst ℝ ℝ E).comp (.fst ℝ (ℝ × E) ℝ) - .snd ℝ (ℝ × E) ℝ) u :=
      ((ContinuousLinearMap.fst ℝ ℝ E).comp (.fst ℝ (ℝ × E) ℝ) - .snd ℝ (ℝ × E) ℝ).hasFDerivAt
    exact congrArg (fun T => T w) (HasFDerivAt.fderiv (f := F) (h3.sub h2))
  have ha : 1 - a c' ≠ 0 := sub_ne_zero.2 htr.symm
  have hinv : (fderiv ℝ F u ∘L .inr ℝ (ℝ × E) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (neg_ne_zero.2 ha)), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    refine Eq.trans ?_ (hF' ((0, 0), 1)).symm
    simp only [one_smul, map_zero]
    simp
    ring
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let U := hF.implicitFunction two_ne_zero hinv
  have hU : ContDiffAt ℝ 2 U (t, x) := hF.contDiffAt_implicitFunction two_ne_zero hinv
  have hU0 : U (t, x) = τ := hF.implicitFunction_apply_self two_ne_zero hinv
  refine ⟨U, hU, hU0, ?_, fun w => ?_⟩
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction two_ne_zero hinv] with z hz
    rw [← hz, hF0]
    exact sub_eq_zero.symm
  · have h1 : HasFDerivAt U (fderiv ℝ U (t, x)) (t, x) := (hU.differentiableAt two_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt F (fderiv ℝ F u) ((t, x), U (t, x)) := by
      rw [hU0]; exact (hF.differentiableAt two_ne_zero).hasFDerivAt
    have h3 := h2.comp (t, x) ((hasFDerivAt_id (𝕜 := ℝ) (t, x)).prodMk h1)
    have h4 : (F ∘ fun z => (id z, U z)) =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [hF.eventually_apply_implicitFunction two_ne_zero hinv] with z hz
      exact hz.trans hF0
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasFDerivAt_const 0 _)
    have h6 := (hF' (w, fderiv ℝ U (t, x) w)).symm.trans (congrArg (fun T => T w) h5)
    simp only [zero_apply, map_smul, smul_eq_mul] at h6
    rw [eq_inv_mul_iff_mul_eq₀ ha]
    linarith

end Segments

end PhysicalMemory
