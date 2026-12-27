module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicalMemory.Geometry.Superposition

/-!
# The remainder of second order

A function of a parameter `p` and a vector `z` is the sum of its value at `z = 0`, its derivative there, and a quadratic
form in `z` that depends on `p` and `z`. If the function is continuously differentiable `k + 2` times, then the form is
so `k` times.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric MeasureTheory intervalIntegral

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The segment from `(p, 0)` to `(p, z)`. -/
noncomputable def segmentTo (P F : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : P × F →L[ℝ] C(Icc (0 : ℝ) 1, P × F) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun τ => (x.1, (τ : ℝ) • x.2), by fun_prop⟩
      map_add' := fun x y => by ext τ <;> simp
      map_smul' := fun c x => by ext τ <;> simp [smul_comm c] } 1 fun x => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun τ => ?_
    refine (Prod.norm_def _).trans_le (max_le (norm_fst_le x) ?_)
    change ‖(τ : ℝ) • x.2‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg τ.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) τ.2.2).trans (norm_snd_le x)

@[simp]
theorem segmentTo_apply (x : P × F) (τ : Icc (0 : ℝ) 1) : segmentTo P F x τ = (x.1, (τ : ℝ) • x.2) := rfl

/-- The integral with the weight `1 - τ`. The space is complete, since the integral of Mathlib is zero otherwise. -/
noncomputable def weightedIntegral (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] :
    C(Icc (0 : ℝ) 1, B) →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ τ in (0)..1, (1 - τ) • φ (projIcc 0 1 zero_le_one τ)
      map_add' := fun φ ψ => by
        have h : ∀ φ : C(Icc (0 : ℝ) 1, B), IntervalIntegrable
            (fun τ => (1 - τ) • φ (projIcc 0 1 zero_le_one τ)) volume 0 1 := fun φ =>
          Continuous.intervalIntegrable (by have := continuous_projIcc (h := zero_le_one (α := ℝ)); fun_prop) _ _
        rw [← integral_add (h φ) (h ψ)]
        simp [smul_add]
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]
        simp [smul_comm c] } 1 fun φ => by
    rw [one_mul]
    refine (norm_integral_le_of_norm_le_const (C := ‖φ‖) fun τ hτ => ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at hτ
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hτ.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])).trans (ContinuousMap.norm_coe_le_norm _ _)

theorem weightedIntegral_apply {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (φ : C(Icc (0 : ℝ) 1, B)) : weightedIntegral B φ = ∫ τ in (0)..1, (1 - τ) • φ (projIcc 0 1 zero_le_one τ) := rfl

/-- The second derivative in the direction of the second factor. -/
noncomputable def hessian (f : P × F → ℝ) (x : P × F) : F →L[ℝ] F →L[ℝ] ℝ :=
  (fderiv ℝ (fderiv ℝ f) x).bilinearComp (.inr ℝ P F) (.inr ℝ P F)

@[simp]
theorem hessian_apply (f : P × F → ℝ) (x : P × F) (v w : F) :
    hessian f x v w = fderiv ℝ (fderiv ℝ f) x (0, v) (0, w) := rfl

/-- The quadratic form in the remainder. -/
noncomputable def remainder (f : P × F → ℝ) (x : P × F) : F →L[ℝ] F →L[ℝ] ℝ :=
  weightedIntegral _ (superpose (Icc (0 : ℝ) 1) (hessian f) (segmentTo P F x))

variable [FiniteDimensional ℝ F] {f : P × F → ℝ} {U : Set (P × F)} {k : ℕ}

theorem contDiffOn_hessian (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 2) f U) : ContDiffOn ℝ k (hessian f) U := by
  have h1 : ContDiffOn ℝ (k + 1) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by rw [add_assoc, one_add_one_eq_two])
  have h2 : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ f)) U := h1.fderiv_of_isOpen hU le_rfl
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  simp only [hessian_apply]
  exact (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem contDiffAt_remainder (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 2) f U) {x : P × F}
    (hx : ∀ τ ∈ Icc (0 : ℝ) 1, (x.1, τ • x.2) ∈ U) : ContDiffAt ℝ k (remainder f) x := by
  have h1 : ContDiffAt ℝ k (superpose (Icc (0 : ℝ) 1) (hessian f)) (segmentTo P F x) :=
    contDiffAt_superpose hU (contDiffOn_hessian hU hf) fun τ => hx τ τ.2
  have h2 : ContDiff ℝ k (weightedIntegral (F →L[ℝ] F →L[ℝ] ℝ)) := ContinuousLinearMap.contDiff _
  have h3 : ContDiff ℝ k (segmentTo P F) := ContinuousLinearMap.contDiff _
  exact h2.contDiffAt.comp x (ContDiffAt.comp x h1 h3.contDiffAt)

/-- Taylor's formula. -/
theorem eq_add_remainder (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : P × F}
    (hx : ∀ τ ∈ Icc (0 : ℝ) 1, (x.1, τ • x.2) ∈ U) :
    f x = f (x.1, 0) + fderiv ℝ f (x.1, 0) (0, x.2) + remainder f x x.2 x.2 := by
  obtain ⟨p, z⟩ := x
  simp only at hx ⊢
  have hH : ContinuousOn (hessian f) U :=
    (contDiffOn_hessian (k := 0) hU (by simpa using hf)).continuousOn
  have hc : ∀ τ, HasDerivAt (fun τ : ℝ => (p, τ • z)) ((0 : P), z) τ := fun τ => by
    have k1 : HasDerivAt (fun τ : ℝ => τ • z) z τ := by simpa using (hasDerivAt_id τ).smul_const z
    have k2 : HasFDerivAt (fun τ : ℝ => (p, τ • z))
        ((0 : ℝ →L[ℝ] P).prod (ContinuousLinearMap.toSpanSingleton ℝ z)) τ :=
      HasFDerivAt.prodMk (hasFDerivAt_const p τ) k1.hasFDerivAt
    exact k2.hasDerivAt.congr_deriv (by simp)
  have h1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => f (p, τ • z)) (fderiv ℝ f (p, τ • z) (0, z)) τ := fun τ hτ =>
    HasFDerivAt.comp_hasDerivAt τ (f := fun τ : ℝ => (p, τ • z))
      ((hf.contDiffAt (hU.mem_nhds (hx τ hτ))).differentiableAt two_ne_zero).hasFDerivAt (hc τ)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have h2 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => fderiv ℝ f (p, τ • z) (0, z)) (hessian f (p, τ • z) z z) τ :=
    fun τ hτ => by
      have k1 := HasFDerivAt.comp_hasDerivAt τ (f := fun τ : ℝ => (p, τ • z))
        ((hf1.contDiffAt (hU.mem_nhds (hx τ hτ))).differentiableAt one_ne_zero).hasFDerivAt (hc τ)
      exact HasFDerivAt.comp_hasDerivAt τ (ContinuousLinearMap.apply ℝ ℝ ((0 : P), z)).hasFDerivAt k1
  have hcont : ContinuousOn (fun τ : ℝ => (1 - τ) * hessian f (p, τ • z) z z) (Icc 0 1) :=
    (by fun_prop : Continuous fun τ : ℝ => 1 - τ).continuousOn.mul
      (((hH.comp (by fun_prop) hx).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have h3 : ∫ τ in (0)..1, (1 - τ) * hessian f (p, τ • z) z z = f (p, z) - f (p, 0) - fderiv ℝ f (p, 0) (0, z) := by
    have k1 : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ => (1 - τ) * fderiv ℝ f (p, τ • z) (0, z) + f (p, τ • z))
        ((1 - τ) * hessian f (p, τ • z) z z) τ := fun τ hτ => by
      rw [uIcc_of_le zero_le_one] at hτ
      refine ((((hasDerivAt_id τ).const_sub 1).mul (h2 τ hτ)).add (h1 τ hτ)).congr_deriv ?_
      simp only [id]; ring
    rw [integral_eq_sub_of_hasDerivAt k1 (hcont.intervalIntegrable_of_Icc zero_le_one)]
    simp only [sub_self, zero_mul, one_smul, zero_smul, sub_zero, one_mul, zero_add]
    ring
  have h4 : remainder f (p, z) z z = ∫ τ in (0)..1, (1 - τ) * hessian f (p, τ • z) z z := by
    have k1 : IntervalIntegrable (fun τ => (1 - τ) • superpose (Icc (0 : ℝ) 1) (hessian f) (segmentTo P F (p, z))
        (projIcc 0 1 zero_le_one τ)) volume 0 1 :=
      Continuous.intervalIntegrable (by have := continuous_projIcc (h := zero_le_one (α := ℝ)); fun_prop) _ _
    have k2 := ContinuousLinearMap.intervalIntegral_comp_comm
      ((ContinuousLinearMap.apply ℝ ℝ z).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) z)) k1
    refine Eq.trans k2.symm (integral_congr fun τ hτ => ?_)
    rw [uIcc_of_le zero_le_one] at hτ
    change (ContinuousLinearMap.apply ℝ ℝ z).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) z) _ = _
    have k3 : superpose (Icc (0 : ℝ) 1) (hessian f) (segmentTo P F (p, z)) ⟨τ, hτ⟩ = hessian f (p, τ • z) :=
      superpose_apply hH (p := segmentTo P F (p, z)) (fun τ => hx τ τ.2) _
    rw [projIcc_of_mem zero_le_one hτ, k3]
    simp
  rw [h4, h3]; ring

end PhysicalMemory
