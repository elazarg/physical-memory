module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicalMemory.Geometry.Superposition

/-!
# Short paths from the position and the velocity in the middle

The velocity of a shortest path satisfies the integral equation `LocalMetric.equation`. Here the equation is solved on
the times `[-1, 1]` for a given position and a given small velocity at time `0`. By the implicit function theorem in the
space of continuous maps, the solution is continuously differentiable in both, once less often than the metric.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric MeasureTheory intervalIntegral

/-- The times of a path. The middle is `0`. -/
abbrev Times : Type := Icc (-1 : ℝ) 1

/-- A function of the times, constant before `-1` and after `1`. -/
noncomputable def extend {F : Type*} (φ : Times → F) (t : ℝ) : F := φ (projIcc (-1) 1 (by norm_num) t)

theorem extend_coe {F : Type*} (φ : Times → F) (s : Times) : extend φ s = φ s := by rw [extend, projIcc_val]

theorem extend_of_mem {F : Type*} (φ : Times → F) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : extend φ t = φ ⟨t, ht⟩ :=
  extend_coe φ ⟨t, ht⟩

theorem continuous_extend {F : Type*} [TopologicalSpace F] (φ : C(Times, F)) : Continuous (extend φ) :=
  φ.continuous.comp continuous_projIcc

section Integral

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral from the middle. -/
noncomputable def primitive : C(Times, F) →L[ℝ] C(Times, F) :=
  LinearMap.mkContinuous
    { toFun := fun φ => ⟨fun s => ∫ u in (0)..(s : ℝ), extend φ u,
        (continuous_primitive (fun _ _ => (continuous_extend φ).intervalIntegrable _ _) 0).comp continuous_subtypeVal⟩
      map_add' := fun φ ψ => by
        ext s
        exact integral_add ((continuous_extend φ).intervalIntegrable _ _) ((continuous_extend ψ).intervalIntegrable _ _)
      map_smul' := fun c φ => by ext s; exact integral_smul c _ } 1 fun φ => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
    refine (norm_integral_le_of_norm_le_const (C := ‖φ‖) fun u _ => ContinuousMap.norm_coe_le_norm φ _).trans ?_
    rw [sub_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.2 s.2)

variable {F}

theorem primitive_apply (φ : C(Times, F)) (s : Times) : primitive F φ s = ∫ u in (0)..(s : ℝ), extend φ u := rfl

theorem primitive_const [CompleteSpace F] (c : F) (s : Times) : primitive F (.const _ c) s = (s : ℝ) • c := by
  rw [primitive_apply]
  exact (intervalIntegral.integral_const c).trans (by rw [sub_zero])

end Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant maps. -/
noncomputable def constant (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] C(Times, E) :=
  LinearMap.mkContinuous { toFun := fun c => .const _ c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun c => by rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl

@[simp]
theorem constant_apply (c : E) (s : Times) : constant E c s = c := rfl

/-- The path with the position `m` in the middle and the velocity `p`, together with the velocity. -/
noncomputable def lift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × E) × C(Times, E) →L[ℝ] C(Times, E × E) :=
  let A : (E × E) × C(Times, E) →L[ℝ] C(Times, E) :=
    (constant E).comp ((ContinuousLinearMap.fst ℝ E E).comp (.fst ℝ _ _)) + (primitive E).comp (.snd ℝ _ _)
  ((ContinuousLinearMap.inl ℝ E E).compLeftContinuous ℝ Times).comp A +
    ((ContinuousLinearMap.inr ℝ E E).compLeftContinuous ℝ Times).comp (.snd ℝ _ _)

theorem lift_apply (v : (E × E) × C(Times, E)) (s : Times) :
    lift E v s = (v.1.1 + ∫ u in (0)..(s : ℝ), extend v.2 u, v.2 s) := by
  change (v.1.1 + primitive E v.2 s, (0 : E)) + ((0 : E), v.2 s) = _
  rw [Prod.mk_add_mk, add_zero, zero_add, primitive_apply]

/-- Twice the momentum. -/
noncomputable def momentum (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E × E) : E →L[ℝ] ℝ := (2 : ℝ) • g y.1 y.2

/-- The derivative of the energy density in the position. -/
noncomputable def force (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E × E) : E →L[ℝ] ℝ := ((fderiv ℝ g y.1).flip y.2).flip y.2

theorem force_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E × E) (v : E) : force g y v = fderiv ℝ g y.1 v y.2 y.2 := rfl

/-- The difference of the two sides of the equation. -/
noncomputable def defect (g : E → E →L[ℝ] E →L[ℝ] ℝ) (v : (E × E) × C(Times, E)) : C(Times, E →L[ℝ] ℝ) :=
  superpose Times (momentum g) (lift E v) - constant (E →L[ℝ] ℝ) (momentum g v.1) -
    primitive (E →L[ℝ] ℝ) (superpose Times (force g) (lift E v))

section

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U)

include hU hg

omit [FiniteDimensional ℝ E] hU hg in
theorem contDiffOn_momentum_of {n : ℕ} (hg : ContDiffOn ℝ (n + 1) g U) :
    ContDiffOn ℝ n (momentum g) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ n (fun y : E × E => g y.1 y.2) (U ×ˢ univ) :=
    ((hg.of_le (by exact_mod_cast n.le_succ)).comp (t := U) contDiffOn_fst
      fun _ h => (mem_prod.1 h).1).clm_apply contDiffOn_snd
  exact h1.const_smul (2 : ℝ)

omit [FiniteDimensional ℝ E] hU in
theorem contDiffOn_momentum : ContDiffOn ℝ 1 (momentum g) (U ×ˢ univ) := by
  exact_mod_cast contDiffOn_momentum_of (n := 1) (by exact_mod_cast hg)

omit hg in
theorem contDiffOn_force_of {n : ℕ} (hg : ContDiffOn ℝ (n + 1) g U) : ContDiffOn ℝ n (force g) (U ×ˢ univ) := by
  have h1 : ContDiffOn ℝ n (fderiv ℝ g) U := hg.fderiv_of_isOpen hU le_rfl
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [force_apply]
  exact (((h1.comp (t := U) contDiffOn_fst fun _ h => (mem_prod.1 h).1).clm_apply contDiffOn_const).clm_apply
    contDiffOn_snd).clm_apply contDiffOn_snd

theorem contDiffOn_force : ContDiffOn ℝ 1 (force g) (U ×ˢ univ) := by
  exact_mod_cast contDiffOn_force_of hU (n := 1) (by exact_mod_cast hg)

variable {o : E} (ho : o ∈ U)

include ho

set_option linter.unusedSectionVars false

theorem hasFDerivAt_momentum :
    HasFDerivAt (momentum g) (((2 : ℝ) • g o).comp (ContinuousLinearMap.snd ℝ E E)) (o, 0) := by
  have h1 : HasFDerivAt g (fderiv ℝ g o) o :=
    ((hg.contDiffAt (hU.mem_nhds ho)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((h1.comp (o, (0 : E)) (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply (hasFDerivAt_snd (𝕜 := ℝ))).const_smul (2 : ℝ)
  refine h2.congr_fderiv ?_
  ext <;> simp

theorem hasFDerivAt_force : HasFDerivAt (force g) (0 : E × E →L[ℝ] E →L[ℝ] ℝ) (o, 0) := by
  have h0 : DifferentiableAt ℝ (force g) (o, 0) :=
    ((contDiffOn_force hU hg).contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ho, mem_univ _⟩)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) o) o :=
    (((hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt (hU.mem_nhds ho)).differentiableAt
      one_ne_zero).hasFDerivAt
  refine h0.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y => ContinuousLinearMap.ext fun v => ?_
  have h2 := ((((h1.comp (o, (0 : E)) (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply (hasFDerivAt_const v _)).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ))).clm_apply (hasFDerivAt_snd (𝕜 := ℝ)))
  have h3 := (h0.hasFDerivAt.clm_apply (hasFDerivAt_const v _)).unique h2
  have h4 := congrArg (fun T => T y) h3
  simpa using h4

theorem lift_mem_rest (s : Times) : lift E ((o, 0), 0) s ∈ U ×ˢ (univ : Set E) := by
  rw [lift_apply]
  refine ⟨?_, mem_univ _⟩
  have : ∫ u in (0)..(s : ℝ), extend (0 : C(Times, E)) u = 0 := by simp [extend]
  simpa only [this, add_zero] using ho

theorem lift_rest (s : Times) : lift E ((o, 0), 0) s = (o, 0) := by
  rw [lift_apply]
  simp [extend]

theorem contDiffAt_defect {n : ℕ} (hn : ContDiffOn ℝ (n + 1) g U) : ContDiffAt ℝ n (defect g) ((o, 0), 0) := by
  have hUU := hU.prod (isOpen_univ (X := E))
  have hr := lift_mem_rest hU hg ho
  have h1 : ContDiffAt ℝ n (fun v => superpose Times (momentum g) (lift E v)) ((o, 0), 0) :=
    (contDiffAt_superpose hUU (contDiffOn_momentum_of hn) hr).comp _ (lift E).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ n (fun v => superpose Times (force g) (lift E v)) ((o, 0), 0) :=
    (contDiffAt_superpose hUU (contDiffOn_force_of hU hn) hr).comp _ (lift E).contDiff.contDiffAt
  have h3 : ContDiffAt ℝ n (momentum g) (o, 0) := (contDiffOn_momentum_of hn).contDiffAt (hUU.mem_nhds ⟨ho, mem_univ _⟩)
  have h4 : ContDiffAt ℝ n (fun v : (E × E) × C(Times, E) => momentum g v.1) ((o, 0), 0) :=
    ContDiffAt.comp (g := momentum g) (f := Prod.fst) ((o, (0 : E)), (0 : C(Times, E))) h3 contDiffAt_fst
  have h5 : ContDiffAt ℝ n (fun v : (E × E) × C(Times, E) => constant (E →L[ℝ] ℝ) (momentum g v.1)) ((o, 0), 0) :=
    (constant (E →L[ℝ] ℝ)).contDiff.contDiffAt.comp _ h4
  have h6 : ContDiffAt ℝ n (fun v => primitive (E →L[ℝ] ℝ) (superpose Times (force g) (lift E v))) ((o, 0), 0) :=
    (primitive (E →L[ℝ] ℝ)).contDiff.contDiffAt.comp _ h2
  exact (h1.sub h5).sub h6

theorem defect_rest : defect g ((o, 0), 0) = 0 := by
  have hr := lift_mem_rest hU hg ho
  have e1 : superpose Times (momentum g) (lift E ((o, 0), 0)) = 0 := by
    ext1 s
    rw [superpose_apply (contDiffOn_momentum hg).continuousOn hr, lift_rest hU hg ho]
    simp [momentum]
  have e2 : superpose Times (force g) (lift E ((o, 0), 0)) = 0 := by
    ext1 s
    rw [superpose_apply (contDiffOn_force hU hg).continuousOn hr, lift_rest hU hg ho]
    ext v; simp [force_apply]
  rw [defect, e1, e2]
  simp [momentum]

/-- The derivative at rest: only the momentum contributes. -/
theorem fderiv_defect (v : (E × E) × C(Times, E)) (s : Times) :
    fderiv ℝ (defect g) ((o, 0), 0) v s = (2 : ℝ) • g o (v.2 s) - (2 : ℝ) • g o v.1.2 := by
  have hUU := hU.prod (isOpen_univ (X := E))
  have hr := lift_mem_rest hU hg ho
  have k1 := hasFDerivAt_superpose (α := Times) hUU
    (fun z hz => (((contDiffOn_momentum hg).contDiffAt (hUU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt)
    ((contDiffOn_momentum hg).continuousOn_fderiv_of_isOpen hUU le_rfl) hr
  have k2 := hasFDerivAt_superpose (α := Times) hUU
    (fun z hz => (((contDiffOn_force hU hg).contDiffAt (hUU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt)
    ((contDiffOn_force hU hg).continuousOn_fderiv_of_isOpen hUU le_rfl) hr
  have h1 := k1.comp _ (lift E).hasFDerivAt
  have h2 := k2.comp _ (lift E).hasFDerivAt
  have h3 := hasFDerivAt_momentum hU hg ho
  have h := (h1.sub ((constant _).hasFDerivAt.comp _ (h3.comp ((o, (0 : E)), (0 : C(Times, E))) hasFDerivAt_fst))).sub
    ((primitive _).hasFDerivAt.comp _ h2)
  have e2 : applyAt Times (E × E) (E →L[ℝ] ℝ) (superpose Times (fderiv ℝ (force g)) (lift E ((o, 0), 0)))
      (lift E v) = 0 := by
    ext1 s
    rw [applyAt_apply, superpose_apply ((contDiffOn_force hU hg).continuousOn_fderiv_of_isOpen hUU le_rfl) hr,
      lift_rest hU hg ho, (hasFDerivAt_force hU hg ho).fderiv]
    rfl
  have e1 : applyAt Times (E × E) (E →L[ℝ] ℝ) (superpose Times (fderiv ℝ (momentum g)) (lift E ((o, 0), 0)))
      (lift E v) s = (2 : ℝ) • g o (v.2 s) := by
    rw [applyAt_apply, superpose_apply ((contDiffOn_momentum hg).continuousOn_fderiv_of_isOpen hUU le_rfl) hr,
      lift_rest hU hg ho, h3.fderiv, lift_apply]
    rfl
  rw [HasFDerivAt.fderiv (f := defect g) h]
  change applyAt Times (E × E) (E →L[ℝ] ℝ) (superpose Times (fderiv ℝ (momentum g)) (lift E ((o, 0), 0))) (lift E v) s -
    (2 : ℝ) • g o v.1.2 - primitive _ (applyAt Times (E × E) (E →L[ℝ] ℝ)
      (superpose Times (fderiv ℝ (force g)) (lift E ((o, 0), 0))) (lift E v)) s = _
  rw [e1, e2, map_zero, zero_apply, sub_zero]

/-- For a given position and small velocity in the middle, the equation has exactly one small solution. -/
theorem exists_flow {n : ℕ} (hn1 : 1 ≤ n) (hn : ContDiffOn ℝ (n + 1) g U) (pos : ∀ v, v ≠ 0 → 0 < g o v v) :
    ∃ S : E × E → C(Times, E), ContDiffAt ℝ n S (o, 0) ∧ S (o, 0) = 0 ∧
    (∀ v s, fderiv ℝ S (o, 0) v s = v.2) ∧
    ∀ᶠ v in 𝓝 (((o, 0), 0) : (E × E) × C(Times, E)), defect g v = 0 ↔ S v.1 = v.2 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hinj : Function.Injective ((2 : ℝ) • g o) := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h
    have h1 := congrArg (fun T : E →L[ℝ] ℝ => T v) hv
    have h2 := pos v h
    simp at h1
    linarith
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  let e : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq ((2 : ℝ) • g o).toLinearMap hinj hfin).toContinuousLinearEquiv
  have he : ∀ v, e v = (2 : ℝ) • g o v := fun v => rfl
  have hd := contDiffAt_defect hU hg ho hn
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hinv : (fderiv ℝ (defect g) ((o, 0), 0) ∘L .inr ℝ (E × E) C(Times, E)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap ((e : E →L[ℝ] E →L[ℝ] ℝ).compLeftContinuous ℝ Times)
      ((e.symm : (E →L[ℝ] ℝ) →L[ℝ] E).compLeftContinuous ℝ Times)
      (ContinuousLinearMap.ext fun φ => ContinuousMap.ext fun s => e.apply_symm_apply _)
      (ContinuousLinearMap.ext fun φ => ContinuousMap.ext fun s => e.symm_apply_apply _), ?_⟩
    refine ContinuousLinearMap.ext fun φ => ContinuousMap.ext fun s => ?_
    refine Eq.trans ?_ (fderiv_defect hU hg ho (0, φ) s).symm
    change e (φ s) = _
    rw [he]; simp
  refine ⟨hd.implicitFunction hn0 hinv, hd.contDiffAt_implicitFunction hn0 hinv,
    hd.implicitFunction_apply_self hn0 hinv, fun v s => ?_, ?_⟩
  · set S := hd.implicitFunction hn0 hinv
    have h1 : HasFDerivAt S (fderiv ℝ S (o, 0)) (o, 0) :=
      ((hd.contDiffAt_implicitFunction hn0 hinv).differentiableAt hn0).hasFDerivAt
    have h0 : S (o, 0) = 0 := hd.implicitFunction_apply_self hn0 hinv
    have h2 : HasFDerivAt (defect g) (fderiv ℝ (defect g) ((o, 0), 0)) ((o, 0), S (o, 0)) := by
      rw [h0]; exact (hd.differentiableAt hn0).hasFDerivAt
    have h3 := h2.comp (o, (0 : E)) ((hasFDerivAt_id (𝕜 := ℝ) (o, (0 : E))).prodMk h1)
    have h4 : (defect g ∘ fun x => (id x, S x)) =ᶠ[𝓝 (o, 0)] fun _ => 0 := by
      filter_upwards [hd.eventually_apply_implicitFunction hn0 hinv] with x hx
      exact hx.trans (defect_rest hU hg ho)
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasFDerivAt_const 0 _)
    have h6 := congrArg (fun T => T v s) h5
    have h7 := (fderiv_defect hU hg ho (v, fderiv ℝ S (o, 0) v) s).symm.trans h6
    refine hinj ?_
    exact sub_eq_zero.1 h7
  · have := hd.eventually_apply_eq_iff_implicitFunction hn0 hinv
    rwa [defect_rest hU hg ho] at this

end

end PhysicalMemory
