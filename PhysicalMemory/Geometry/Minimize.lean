module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The minimum over some of the variables

The minimum of a twice continuously differentiable function over some of its variables is twice continuously
differentiable, if the second derivative in these variables is not degenerate at the minimum.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

section SecondDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → ℝ} {p : E}

/-- The second derivative at a minimum is not negative. -/
theorem second_nonneg (hT : ContDiffAt ℝ 2 T p) (hm : IsLocalMin T p) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ T) p v v := by
  by_contra! hneg
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hc : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have := (hl 0).continuousAt.tendsto; simpa using this
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => T (p + t • v)) (fderiv ℝ T (p + t • v) v) t := by
    filter_upwards [hc.eventually (hT.eventually (by norm_num))] with t ht
    exact (ht.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ T (p + t • v) v) (fderiv ℝ (fderiv ℝ T) p v v) 0 := by
    have k1 : HasFDerivAt (fderiv ℝ T) (fderiv ℝ (fderiv ℝ T) p) (p + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((hT.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have k2 : HasDerivAt (fun t : ℝ => fderiv ℝ T (p + t • v)) (fderiv ℝ (fderiv ℝ T) p v) 0 :=
      k1.comp_hasDerivAt (0 : ℝ) (hl 0)
    simpa using k2.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have h3 : deriv (fun t : ℝ => T (p + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ T (p + t • v) v := h1.mono fun t ht => ht.deriv
  have hm' : IsLocalMin (fun t : ℝ => T (p + t • v)) 0 := by
    have := hc.eventually hm
    simpa [IsLocalMin, IsMinFilter] using this
  have h4 : deriv (deriv fun t : ℝ => T (p + t • v)) 0 = fderiv ℝ (fderiv ℝ T) p v v := by
    rw [h3.deriv_eq, h2.deriv]
  have h5 := isLocalMax_of_deriv_deriv_neg (by rw [h4]; exact hneg) hm'.deriv_eq_zero
    h1.self_of_nhds.continuousAt
  have h6 : (fun t : ℝ => T (p + t • v)) =ᶠ[𝓝 0] fun _ => T (p + (0 : ℝ) • v) := by
    filter_upwards [hm', h5] with t a b using le_antisymm b a
  have h7 : deriv (fun t : ℝ => T (p + t • v)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h6.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq, deriv_const]
  rw [h7.deriv_eq, deriv_const] at h4
  exact hneg.ne h4.symm

/-- A vector on which the second derivative at a minimum vanishes is in its kernel. -/
theorem second_eq_zero (hT : ContDiffAt ℝ 2 T p) (hm : IsLocalMin T p) {v : E}
    (hv : fderiv ℝ (fderiv ℝ T) p v v = 0) (w : E) : fderiv ℝ (fderiv ℝ T) p v w = 0 := by
  have hs : fderiv ℝ (fderiv ℝ T) p w v = fderiv ℝ (fderiv ℝ T) p v w :=
    (hT.isSymmSndFDerivAt (by simp)).eq w v
  set B := fderiv ℝ (fderiv ℝ T) p
  have h1 : ∀ t : ℝ, 0 ≤ 2 * t * B v w + t ^ 2 * B w w := fun t => by
    have := second_nonneg hT hm (v + t • w)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at this
    change 0 ≤ B v v + t * B w v + t * (B v w + t * B w w) at this
    rw [hv, hs] at this
    linarith
  by_contra hne
  have hw : 0 ≤ B w w := second_nonneg hT hm w
  have h2 := h1 (-(B v w) / (B w w + 1))
  have h3 : 0 < B v w ^ 2 := by positivity
  have h4 : 2 * (-(B v w) / (B w w + 1)) * B v w + (-(B v w) / (B w w + 1)) ^ 2 * B w w =
      -(B v w ^ 2 * (B w w + 2)) / (B w w + 1) ^ 2 := by field_simp; ring
  rw [h4] at h2
  have h5 : -(B v w ^ 2 * (B w w + 2)) / (B w w + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

end SecondDerivative

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective map from a space of finite dimension to its dual is invertible. -/
theorem isInvertible_of_injective {T : E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ v, T v = 0 → v = 0) : T.IsInvertible := by
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap ((injective_iff_map_eq_zero _).2 h)
    hfin).toContinuousLinearEquiv, by ext; rfl⟩

/-- The minimum over the second variable is twice continuously differentiable. -/
theorem contDiffAt_of_min {H : Z × E → ℝ} {z₀ : Z} {η₀ : E} (hH : ContDiffAt ℝ 2 H (z₀, η₀))
    (hinj : ∀ v, (∀ w, fderiv ℝ (fderiv ℝ H) (z₀, η₀) (0, v) (0, w) = 0) → v = 0) {G : Z → ℝ}
    (hG : ∀ U ∈ 𝓝 η₀, ∀ᶠ z in 𝓝 z₀, ∃ η ∈ U, G z = H (z, η) ∧ IsLocalMin (fun η => H (z, η)) η) :
    ContDiffAt ℝ 2 G z₀ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R : (Z × E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ E (Z × E) ℝ).flip (.inr ℝ Z E)
  let L : (Z × E →L[ℝ] ℝ) →L[ℝ] Z →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ Z (Z × E) ℝ).flip (.inl ℝ Z E)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ H) (z₀, η₀) := hH.fderiv_right (by norm_num)
  let f : Z × E → E →L[ℝ] ℝ := fun p => R (fderiv ℝ H p)
  have hf : ContDiffAt ℝ 1 f (z₀, η₀) := R.contDiff.contDiffAt.comp _ hD
  have hf' : fderiv ℝ f (z₀, η₀) = R.comp (fderiv ℝ (fderiv ℝ H) (z₀, η₀)) :=
    (R.hasFDerivAt.comp _ (hD.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hinv : (fderiv ℝ f (z₀, η₀) ∘L .inr ℝ Z E).IsInvertible := by
    refine isInvertible_of_injective fun v hv => hinj v fun w => ?_
    have := congrArg (fun T : E →L[ℝ] ℝ => T w) hv
    rw [hf'] at this
    exact this
  -- minima are critical points
  have hdiff := hH.eventually (by norm_num)
  have hcrit : ∀ z η, ContDiffAt ℝ 2 H (z, η) → IsLocalMin (fun η => H (z, η)) η → f (z, η) = 0 := fun z η h1 h2 => by
    have h3 : HasFDerivAt (fun η => H (z, η)) (f (z, η)) η :=
      (h1.differentiableAt two_ne_zero).hasFDerivAt.comp η (hasFDerivAt_prodMk_right z η)
    exact h2.hasFDerivAt_eq_zero h3
  have hf0 : f (z₀, η₀) = 0 := by
    by_contra hne
    obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1 (hdiff.and (hf.continuousAt.eventually_ne hne))
    obtain ⟨η, hη, -, h2⟩ := (hG U hU).self_of_nhds
    obtain ⟨h3, h4⟩ := hVU (mk_mem_prod (mem_of_mem_nhds hV) hη)
    exact h4 (hcrit z₀ η h3 h2)
  set ψ := hf.implicitFunction one_ne_zero hinv
  have hψ : ContDiffAt ℝ 1 ψ z₀ := hf.contDiffAt_implicitFunction one_ne_zero hinv
  have hψ0 : ψ z₀ = η₀ := hf.implicitFunction_apply_self one_ne_zero hinv
  have hg : ContDiffAt ℝ 1 (fun z => (z, ψ z)) z₀ := contDiffAt_id.prodMk hψ
  have hgt : Tendsto (fun z => (z, ψ z)) (𝓝 z₀) (𝓝 (z₀, η₀)) := by
    have := hg.continuousAt.tendsto; rwa [hψ0] at this
  have hψf : ∀ᶠ z in 𝓝 z₀, f (z, ψ z) = 0 := by
    filter_upwards [hf.eventually_apply_implicitFunction one_ne_zero hinv] with z hz using hz.trans hf0
  have hGψ : ∀ᶠ z in 𝓝 z₀, G z = H (z, ψ z) := by
    obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.1
      (hdiff.and (hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv))
    filter_upwards [hV, hG U hU] with z hz ⟨η, hη, h1, h2⟩
    obtain ⟨h3, h4⟩ := hVU (mk_mem_prod hz hη)
    rw [h1, show ψ z = η from h4.1 ((hcrit z η h3 h2).trans hf0.symm)]
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2 ⟨fun z => L (fderiv ℝ H (z, ψ z)),
    ⟨{z | HasFDerivAt G (L (fderiv ℝ H (z, ψ z))) z}, ?_, fun z hz => hz⟩, ?_⟩
  · filter_upwards [hGψ.eventually_nhds, hψf, hgt.eventually hdiff, hψ.eventually (by norm_num)] with z h1 h2 h3 h4
    have h5 := (h3.differentiableAt two_ne_zero).hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (h4.differentiableAt one_ne_zero).hasFDerivAt)
    refine (h5.congr_of_eventuallyEq h1).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h6 := congrArg (fun T : E →L[ℝ] ℝ => T (fderiv ℝ ψ z w)) h2
    have h7 : fderiv ℝ H (z, ψ z) (0, fderiv ℝ ψ z w) = 0 := h6
    have h8 : ((w, fderiv ℝ ψ z w) : Z × E) = (w, 0) + (0, fderiv ℝ ψ z w) := by simp
    change fderiv ℝ H (z, ψ z) (w, fderiv ℝ ψ z w) = fderiv ℝ H (z, ψ z) (w, 0)
    rw [h8, map_add, h7, add_zero]
  · exact L.contDiff.contDiffAt.comp z₀ (ContDiffAt.comp (g := fderiv ℝ H) (f := fun z => (z, ψ z)) z₀
      (by rw [hψ0]; exact hD) hg)

end PhysicalMemory
