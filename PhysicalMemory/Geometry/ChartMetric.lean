module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import PhysicalMemory.Geometry.CurveLength

/-!
# The metric of a Riemannian manifold in a chart

The forms `g x` in the chart at a point, and the length of a curve in terms of them.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set MeasureTheory Manifold Bundle
open scoped ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [PseudoEMetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The derivative of the inverse of the chart at `q`. -/
noncomputable def chartDeriv (q : X) (x : E) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm x) :=
  mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q).target x

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
theorem contMDiffOn_chartDeriv (q : X) (v : E) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : E => (⟨(extChartAt 𝓘(ℝ, E) q).symm x, chartDeriv q x v⟩ : TangentBundle 𝓘(ℝ, E) X))
      (extChartAt 𝓘(ℝ, E) q).target := by
  have h1 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) q).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) (isOpen_extChartAt_target q).uniqueMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x : E => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  exact h1.comp h2.contMDiffOn fun x hx => hx

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

theorem exists_form (q : X) : ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ,
    (∀ x v w, g x v w = inner ℝ (chartDeriv q x v) (chartDeriv q x w)) ∧
    ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) q).target := by
  obtain ⟨G, -, hG⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
    (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)
  let g (x : E) : E →L[ℝ] E →L[ℝ] ℝ := (G _).bilinearComp (chartDeriv q x) (chartDeriv q x)
  have hg : ∀ x v w, g x v w = inner ℝ (chartDeriv q x v) (chartDeriv q x w) := fun x v w => (hG _ _ _).symm
  refine ⟨g, hg, contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_⟩
  rw [← contMDiffOn_iff_contDiffOn]
  have h := ‹IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)›
  exact (ContMDiffOn.inner_bundle (h := h) (E := fun x : X => TangentSpace 𝓘(ℝ, E) x)
    (b := (extChartAt 𝓘(ℝ, E) q).symm) (v := fun x => chartDeriv q x v) (w := fun x => chartDeriv q x w)
    (contMDiffOn_chartDeriv q v) (contMDiffOn_chartDeriv q w)).congr fun x _ => hg x v w

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
/-- The length of a curve is the integral of its speed in the chart. -/
theorem pathELength_symm_comp (q : X) {c : ℝ → E} {ℓ : ℝ} (hℓ : 0 < ℓ) (hc : ContDiffOn ℝ 1 c (Icc 0 ℓ))
    (hT : ∀ t ∈ Icc 0 ℓ, c t ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    pathELength 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm ∘ c) 0 ℓ =
      ∫⁻ t in Icc 0 ℓ, ‖chartDeriv q (c t) (derivWithin c (Icc 0 ℓ) t)‖ₑ := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm ∘ c) (Icc 0 ℓ) t =
      (chartDeriv q (c t)).comp (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc 0 ℓ) t) := by
    refine mfderivWithin_comp (I' := 𝓘(ℝ, E)) t ?_ ?_ hT ?_
    · exact ((contMDiffOn_extChartAt_symm (n := ∞) q) _ (hT t ht)).mdifferentiableWithinAt (by simp)
    · exact ((hc.differentiableOn one_ne_zero) t ht).mdifferentiableWithinAt
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hℓ t ht
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc 0 ℓ) t (1 : ℝ) = derivWithin c (Icc 0 ℓ) t := by
    rw [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]
    rfl
  exact congrArg eNorm ((congr($h1 (1 : ℝ))).trans (congrArg (chartDeriv q (c t)) h2))

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
theorem chartDeriv_injective (q : X) {x : E} (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    Function.Injective (chartDeriv q x) := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hx
  have e : chartDeriv q x = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q).symm (range 𝓘(ℝ, E)) x := by
    rw [chartDeriv, mfderivWithin_of_mem_nhds ((isOpen_extChartAt_target q).mem_nhds hx),
      mfderivWithin_of_mem_nhds (by simp)]
  rw [e]
  exact h.injective

/-- What the proofs use about the metric in the chart at `q`. -/
structure IsForm (q : X) (g : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  eq_inner : ∀ x v w, g x v w = inner ℝ (chartDeriv q x v) (chartDeriv q x w)
  contDiffOn : ContDiffOn ℝ ∞ g (extChartAt 𝓘(ℝ, E) q).target
  symm : ∀ x v w, g x v w = g x w v
  nonneg : ∀ x v, 0 ≤ g x v v
  pos : ∀ x ∈ (extChartAt 𝓘(ℝ, E) q).target, ∀ v ≠ 0, 0 < g x v v
  /-- The Cauchy-Schwarz inequality. -/
  le_sqrt : ∀ x v w, g x v w ≤ √(g x v v) * √(g x w w)
  /-- An orthonormal basis for the form at one point. -/
  frame : ∀ x ∈ (extChartAt 𝓘(ℝ, E) q).target, ∀ n, Module.finrank ℝ E = n →
    ∃ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E, ∀ u, g x (A u) (A u) = ‖u‖ ^ 2
  length : ∀ (c : ℝ → E) (ℓ : ℝ), 0 < ℓ → ContDiffOn ℝ 1 c (Icc 0 ℓ) →
    (∀ t ∈ Icc 0 ℓ, c t ∈ (extChartAt 𝓘(ℝ, E) q).target) →
    pathELength 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm ∘ c) 0 ℓ =
      ENNReal.ofReal (∫ t in (0)..ℓ, √(g (c t) (derivWithin c (Icc 0 ℓ) t) (derivWithin c (Icc 0 ℓ) t)))

theorem exists_isForm (q : X) : ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ, IsForm q g := by
  obtain ⟨g, hg, hs⟩ := exists_form (E := E) q
  have hn : ∀ x v : E, ‖chartDeriv q x v‖ = √(g x v v) := fun x v => by
    have h : g x v v = ‖chartDeriv q x v‖ ^ 2 := (hg x v v).trans (real_inner_self_eq_norm_sq _)
    rw [h, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨g, hg, hs, fun x v w => ?_, fun x v => ?_, fun x hx v hv => ?_, fun x v w => ?_, fun x hx n hn' => ?_,
    fun c ℓ hℓ hc hT => ?_⟩
  · rw [hg, hg, real_inner_comm]
  · rw [hg]; exact real_inner_self_nonneg
  · rw [hg]
    refine real_inner_self_pos.2 fun h => hv (chartDeriv_injective q hx ?_)
    exact h.trans (map_zero (chartDeriv q x)).symm
  · rw [← hn, ← hn, hg]; exact real_inner_le_norm _ _
  · let F := TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) q).symm x)
    let L : E →ₗ[ℝ] F := (chartDeriv q x).toLinearMap
    have hL : Function.Injective L := chartDeriv_injective q hx
    let L' : E ≃ₗ[ℝ] F := LinearEquiv.ofInjectiveOfFinrankEq L hL rfl
    have : FiniteDimensional ℝ F := L'.finiteDimensional
    let O : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ((stdOrthonormalBasis ℝ F).reindex (finCongr hn')).repr
    refine ⟨L'.symm.toLinearMap.comp O.symm.toLinearEquiv.toLinearMap, fun u => ?_⟩
    have h1 : chartDeriv q x (L'.symm (O.symm u)) = O.symm u := L'.apply_symm_apply _
    have h2 := (hg x (L'.symm (O.symm u)) (L'.symm (O.symm u))).trans (real_inner_self_eq_norm_sq _)
    rw [h1, O.symm.norm_map] at h2
    exact h2
  · have hd := hc.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
    have hgc : ContinuousOn (fun t => g (c t)) (Icc 0 ℓ) := hs.continuousOn.comp hc.continuousOn hT
    have hcont : ContinuousOn (fun t => √(g (c t) (derivWithin c (Icc 0 ℓ) t) (derivWithin c (Icc 0 ℓ) t)))
        (Icc 0 ℓ) := ((hgc.clm_apply hd).clm_apply hd).sqrt
    rw [pathELength_symm_comp q hℓ hc hT, intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    refine lintegral_congr fun t => ?_
    rw [← hn, ofReal_norm]
    rfl

end PhysicalMemory
