module

public import PhysicalMemory.Geometry.Estimate

/-!
# The quadratic form for close points

For two points with the coordinates `(s, a • z)` and `(s + τ, a • (z + h))` the form of `Adapted.lean`, at `(z, z + h)`,
is a quadratic form in `(τ, h)`. It is a continuous function of all variables, also at `a = 0`. The reason is that the
square of the distance has a minimum where the points agree.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The parameters: a geodesic, a time `s`, a number `a` and a vector `z`. -/
abbrev Par (E F : Type) := ((E × E) × ℝ) × (ℝ × F)

/-- The arguments of the form for the points `(s, a • z)` and `(s + τ, a • (z + h))`. -/
noncomputable def parArgs (y : Par E F × (ℝ × F)) : Args E F :=
  ((y.1.1.1, (y.1.1.2, y.1.1.2 + y.2.1)), y.1.2.1 • (y.1.2.2, y.1.2.2 + y.2.2))

theorem contDiff_parArgs : ContDiff ℝ 2 (parArgs (E := E) (F := F)) := by unfold parArgs; fun_prop

namespace RayChart

variable {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X}

/-- The value of the form. -/
noncomputable def parForm (C : RayChart E q) (A : F →L[ℝ] E) (y : Par E F × (ℝ × F)) : ℝ :=
  C.form A (parArgs y) (y.1.2.2, y.1.2.2 + y.2.2) (y.1.2.2, y.1.2.2 + y.2.2)

/-- The quadratic form in `(τ, h)`. -/
noncomputable def quad (C : RayChart E q) (A : F →L[ℝ] E) (y : Par E F × (ℝ × F)) : ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ :=
  remainder (C.parForm A) y

namespace Good

variable {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ} (G : C.Good A v₀ ρ K)

theorem isOpen_par : IsOpen (parArgs ⁻¹' ball (C.base F v₀) ρ) :=
  isOpen_ball.preimage (by unfold parArgs; fun_prop)

include G

theorem contDiffOn_parForm : ContDiffOn ℝ 2 (C.parForm A) (parArgs ⁻¹' ball (C.base F v₀) ρ) := fun y hy => by
  have h1 : ContDiffAt ℝ 2 (fun y => C.form A (parArgs y)) y :=
    ContDiffAt.comp (g := C.form A) (f := parArgs) y (G.contDiffAt _ hy) contDiff_parArgs.contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun y : Par E F × (ℝ × F) => (y.1.2.2, y.1.2.2 + y.2.2)) y := by fun_prop
  exact ((h1.clm_apply h2).clm_apply h2).contDiffWithinAt

omit G in
theorem parArgs_segment {p : Par E F} {x : ℝ × F} (h0 : parArgs (p, 0) ∈ ball (C.base F v₀) ρ)
    (h1 : parArgs (p, x) ∈ ball (C.base F v₀) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parArgs (p, t • x) ∈ ball (C.base F v₀) ρ := by
  have h := (convex_ball (C.base F v₀) ρ).add_smul_sub_mem h0 h1 ht
  convert h using 1
  simp only [parArgs, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, add_zero, smul_eq_mul]
  ext <;> simp [smul_add, smul_comm t]

theorem parForm_zero {p : Par E F} (h : parArgs (p, 0) ∈ ball (C.base F v₀) ρ)
    (hu : C.g p.1.1.1 p.1.1.2 p.1.1.2 = 1) : C.parForm A (p, 0) = 0 := by
  obtain ⟨⟨θ, s⟩, a, z⟩ := p
  simp only [parForm, parArgs, Prod.fst_zero, Prod.snd_zero, add_zero] at h ⊢
  exact G.diag_eq_zero h hu

/-- The derivative of the form vanishes where the two points agree. -/
theorem fderiv_parForm {p : Par E F} (h : parArgs (p, 0) ∈ ball (C.base F v₀) ρ)
    (hu : C.g p.1.1.1 p.1.1.2 p.1.1.2 = 1) (x : ℝ × F) : fderiv ℝ (C.parForm A) (p, 0) (0, x) = 0 := by
  obtain ⟨⟨θ, s⟩, a, z⟩ := p
  have key : ∀ a : ℝ, a ≠ 0 → parArgs ((((θ, s), (a, z)) : Par E F), 0) ∈ ball (C.base F v₀) ρ →
      fderiv ℝ (C.parForm A) (((θ, s), (a, z)), 0) (0, x) = 0 := fun a ha h => by
    set p : Par E F := ((θ, s), (a, z))
    have k1 : HasFDerivAt (fun t : ℝ => (p, t • x)) ((0 : ℝ →L[ℝ] Par E F).prod (.toSpanSingleton ℝ x)) 0 :=
      (hasFDerivAt_const p (0 : ℝ)).prodMk (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt
    have k2 : HasFDerivAt (C.parForm A) (fderiv ℝ (C.parForm A) (p, 0)) (p, (0 : ℝ) • x) := by
      rw [zero_smul]
      exact ((G.contDiffOn_parForm.contDiffAt (isOpen_par.mem_nhds h)).differentiableAt two_ne_zero).hasFDerivAt
    have k3 := (HasFDerivAt.comp (0 : ℝ) k2 k1).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at k3
    -- the square of the distance has a minimum
    have k4 : HasDerivAt (fun t : ℝ => a ^ 2 * C.parForm A (p, t • x) + t ^ 2 * x.1 ^ 2)
        (a ^ 2 * fderiv ℝ (C.parForm A) (p, 0) (0, x)) 0 := by
      have e := (HasDerivAt.const_mul (a ^ 2) k3).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (x.1 ^ 2))
      refine e.congr_deriv ?_
      simp
    have k5 : IsLocalMin (fun t : ℝ => a ^ 2 * C.parForm A (p, t • x) + t ^ 2 * x.1 ^ 2) 0 := by
      have m : ∀ᶠ t : ℝ in 𝓝 0, parArgs (p, t • x) ∈ ball (C.base F v₀) ρ := by
        have c : ContinuousAt (fun t : ℝ => (p, t • x)) 0 := by fun_prop
        refine c.eventually_mem (s := parArgs ⁻¹' ball (C.base F v₀) ρ) ?_
        rw [zero_smul]; exact isOpen_par.mem_nhds h
      filter_upwards [m] with t ht
      have e0 := G.parForm_zero (p := p) h hu
      have e1 : a ^ 2 * C.parForm A (p, t • x) = _ := G.sq_mul (y := (θ, (s, s + (t • x).1))) ht hu
      have e2 := sqDist_nonneg (C := C) (C.points A (((θ, (s, s + (t • x).1)), a • (z, z + (t • x).2)) : Args E F))
      simp only [zero_smul, e0]
      rw [e1]
      simp only [Prod.smul_fst, smul_eq_mul] at e2 ⊢
      nlinarith
    exact (mul_eq_zero.1 (k5.hasDerivAt_eq_zero k4)).resolve_left (pow_ne_zero 2 ha)
  rcases eq_or_ne a 0 with rfl | ha
  · -- the limit of small numbers `a`
    have c1 : ContinuousAt (fderiv ℝ (C.parForm A)) ((((θ, s), ((0 : ℝ), z)) : Par E F), 0) :=
      ((G.contDiffOn_parForm.contDiffAt (isOpen_par.mem_nhds h)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have c2 : Tendsto (fun a : ℝ => ((((θ, s), (a, z)) : Par E F), (0 : ℝ × F))) (𝓝[≠] 0)
        (𝓝 (((θ, s), ((0 : ℝ), z)), 0)) :=
      ((by fun_prop : Continuous fun a : ℝ => ((((θ, s), (a, z)) : Par E F), (0 : ℝ × F))).tendsto' 0 _ rfl).mono_left
        nhdsWithin_le_nhds
    have c3 : Tendsto (fun a : ℝ => fderiv ℝ (C.parForm A) (((θ, s), (a, z)), 0) (0, x)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (C.parForm A) (((θ, s), ((0 : ℝ), z)), 0) (0, x))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (((0 : Par E F), x))).continuous.tendsto _).comp (c1.tendsto.comp c2)
    refine tendsto_nhds_unique (c3.congr' ?_) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, c2.eventually_mem (isOpen_par.mem_nhds (x := (((θ, s), ((0 : ℝ), z)), 0)) h)]
      with a ha h' using key a ha h'
  · exact key a ha h

variable [FiniteDimensional ℝ F]

/-- The form is a quadratic form in the difference of the two points. -/
theorem parForm_eq {p : Par E F} {x : ℝ × F} (h0 : parArgs (p, 0) ∈ ball (C.base F v₀) ρ)
    (h1 : parArgs (p, x) ∈ ball (C.base F v₀) ρ) (hu : C.g p.1.1.1 p.1.1.2 p.1.1.2 = 1) :
    C.parForm A (p, x) = C.quad A (p, x) x x := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (p, t • x) ∈ parArgs ⁻¹' ball (C.base F v₀) ρ := fun t ht =>
    parArgs_segment h0 h1 ht
  have h := eq_add_remainder (f := C.parForm A) (U := parArgs ⁻¹' ball (C.base F v₀) ρ) (x := (p, x)) isOpen_par
    G.contDiffOn_parForm hs
  have e0 : C.parForm A (p, 0) = 0 := G.parForm_zero h0 hu
  have e1 : fderiv ℝ (C.parForm A) (p, 0) (0, x) = 0 := G.fderiv_parForm h0 hu x
  simp only at h
  rw [e0, e1, zero_add, zero_add] at h
  exact h

theorem continuousAt_quad {p : Par E F} {x : ℝ × F} (h0 : parArgs (p, 0) ∈ ball (C.base F v₀) ρ)
    (h1 : parArgs (p, x) ∈ ball (C.base F v₀) ρ) : ContinuousAt (C.quad A) (p, x) := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (p, t • x) ∈ parArgs ⁻¹' ball (C.base F v₀) ρ := fun t ht =>
    parArgs_segment h0 h1 ht
  have h2 : ContDiffOn ℝ ((0 : ℕ) + 2) (C.parForm A) (parArgs ⁻¹' ball (C.base F v₀) ρ) :=
    G.contDiffOn_parForm.of_le (by norm_num)
  have h3 : ContDiffAt ℝ (0 : ℕ) (remainder (C.parForm A)) (p, x) :=
    contDiffAt_remainder (f := C.parForm A) (U := parArgs ⁻¹' ball (C.base F v₀) ρ) (x := (p, x)) isOpen_par h2 hs
  exact h3.continuousAt

end Good

end RayChart

end PhysicalMemory
