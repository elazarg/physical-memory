module

public import PhysicalMemory.Geometry.Cone
public import PhysicalMemory.Geometry.Magnify

/-!
# The light cone at a point of the limit

For events close to a point `P` of the limit in Lemma 7.1, the function `S n` is close to a quadratic form in the
difference of the coordinates, `Magnified.cone`. In the paper this is minus the plane wave metric at `P`. We need it for
the first order comparison of images that converge to the same point, in Lemma 8.7.

A direction at `P` is a linear function that is not positive on the vectors that are timelike and future directed for
this form. If two directions vanish at the same causal vector, then they are proportional.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q : ℝ × ℝ × F} {n : ℕ}

/-- The parameters of the form for the point `P`. -/
noncomputable def par (n : ℕ) (P : ℝ × ℝ × F) : Par E F := ((N.θ n, N.s n P), (N.a n, P.2.2))

/-- The difference of two points. -/
noncomputable def diff (n : ℕ) (P Q : ℝ × ℝ × F) : ℝ × F := (N.s n Q - N.s n P, Q.2.2 - P.2.2)

/-- The parameters in the limit. -/
noncomputable def par₀ (P : ℝ × ℝ × F) : Par E F := ((N.θ₀, N.ν₀ * P.2.1 / 2), (0, P.2.2))

theorem parArgs_eq : parArgs (N.par n P, N.diff n P Q) = N.args n P Q := by
  simp only [parArgs, par, diff, args, add_sub_cancel]

theorem parArgs_zero : parArgs (N.par n P, 0) = N.args n P P := by
  simp only [parArgs, par, args, Prod.fst_zero, Prod.snd_zero, add_zero]

theorem parArgs₀ : parArgs (N.par₀ P, 0) = N.args₀ P.2.1 P.2.1 := by
  simp only [parArgs, par₀, args₀, Prod.fst_zero, Prod.snd_zero, add_zero, zero_smul]

/-- The differences of the time `s` and of `z`, in the limit. -/
noncomputable def slope : ℝ × ℝ × F →L[ℝ] ℝ × F :=
  ((N.ν₀ / 2) • (ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F))).prod
    ((ContinuousLinearMap.snd ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F)))

theorem slope_apply (w : ℝ × ℝ × F) : N.slope w = (N.ν₀ * w.2.1 / 2, w.2.2) := by
  simp [slope, div_mul_eq_mul_div]

/-- The quadratic form `S` for the difference of close points. -/
noncomputable def cone (P w : ℝ × ℝ × F) : ℝ := w.1 * w.2.1 - C.quad A (N.par₀ P, 0) (N.slope w) (N.slope w)

/-- The derivative of `cone` at `w`. -/
noncomputable def polar (P w x : ℝ × ℝ × F) : ℝ :=
  w.1 * x.2.1 + x.1 * w.2.1 - (C.quad A (N.par₀ P, 0) (N.slope w) (N.slope x) +
    C.quad A (N.par₀ P, 0) (N.slope x) (N.slope w))

theorem cone_add_smul (w x : ℝ × ℝ × F) (τ : ℝ) :
    N.cone P (w + τ • x) = N.cone P w + τ * N.polar P w x + τ ^ 2 * N.cone P x := by
  simp only [cone, polar, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd]
  ring

theorem cone_neg (w : ℝ × ℝ × F) : N.cone P (-w) = N.cone P w := by
  simp only [cone, map_neg, neg_apply, neg_neg, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]

variable [FiniteDimensional ℝ F]

theorem val_eq (h0 : N.args n P P ∈ ball (C.base F v₀) ρ) (h1 : N.args n P Q ∈ ball (C.base F v₀) ρ) :
    N.val n P Q = C.quad A (N.par n P, N.diff n P Q) (N.diff n P Q) (N.diff n P Q) := by
  rw [← N.good.parForm_eq (by rwa [parArgs_zero]) (by rwa [parArgs_eq]) (N.unit n), RayChart.parForm, parArgs_eq]
  simp only [val, par, diff, add_sub_cancel]

/-- For vectors with constant `v` the form is negative. -/
theorem cone_line_le (hP : P.2.1 ∈ N.dom) {w : ℝ × ℝ × F} (hw : w.2.1 = 0) : N.cone P w ≤ -(‖w.2.2‖ ^ 2 / 2) := by
  have h0 : parArgs (N.par₀ P, 0) ∈ ball (C.base F v₀) ρ := by rw [parArgs₀]; exact N.args₀_mem hP hP
  -- the arguments of the form do not depend on the second vector for `a = 0`
  have h1 : parArgs (N.par₀ P, ((0 : ℝ), w.2.2)) = N.args₀ P.2.1 P.2.1 := by
    simp only [parArgs, par₀, args₀, add_zero, zero_smul]
  have key : ∀ τ : ℝ, C.quad A (N.par₀ P, τ • ((0 : ℝ), w.2.2)) (0, w.2.2) (0, w.2.2) * τ ^ 2 ≥
      ‖w.2.2‖ ^ 2 / 2 * τ ^ 2 := fun τ => by
    have h2 : parArgs (N.par₀ P, τ • ((0 : ℝ), w.2.2)) = N.args₀ P.2.1 P.2.1 := by
      simp only [parArgs, par₀, args₀, Prod.smul_fst, smul_zero, add_zero, zero_smul]
    have h3 := N.good.parForm_eq h0 (x := τ • ((0 : ℝ), w.2.2)) (by rw [h2]; exact N.args₀_mem hP hP) N.unit₀
    have h4 := WaveForm.le_diag (m := N.wave) hP (P.2.2, P.2.2 + τ • w.2.2)
    have h5 : N.wave.form P.2.1 P.2.1 (P.2.2, P.2.2 + τ • w.2.2) (P.2.2, P.2.2 + τ • w.2.2) =
        C.parForm A (N.par₀ P, τ • ((0 : ℝ), w.2.2)) := by
      rw [RayChart.parForm, h2]; rfl
    rw [h5, h3] at h4
    simp only [map_smul, smul_apply, smul_eq_mul, sub_add_cancel_left, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h4
    nlinarith
  have lim : Tendsto (fun τ : ℝ => C.quad A (N.par₀ P, τ • ((0 : ℝ), w.2.2)) (0, w.2.2) (0, w.2.2)) (𝓝[≠] 0)
      (𝓝 (C.quad A (N.par₀ P, 0) (0, w.2.2) (0, w.2.2))) := by
    have k1 : Tendsto (fun τ : ℝ => (N.par₀ P, τ • ((0 : ℝ), w.2.2))) (𝓝[≠] 0) (𝓝 (N.par₀ P, 0)) :=
      ((by fun_prop : Continuous fun τ : ℝ => (N.par₀ P, τ • ((0 : ℝ), w.2.2))).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have k2 := (N.good.continuousAt_quad h0 h0).tendsto.comp k1
    have k3 : Continuous fun B : ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ => B (0, w.2.2) (0, w.2.2) := by fun_prop
    exact (k3.tendsto _).comp k2
  have h6 : ‖w.2.2‖ ^ 2 / 2 ≤ C.quad A (N.par₀ P, 0) (0, w.2.2) (0, w.2.2) := by
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact le_of_mul_le_mul_right (key τ) (by have : τ ≠ 0 := hτ; positivity)
  have h7 : N.slope w = (0, w.2.2) := by rw [slope_apply, hw, mul_zero, zero_div]
  rw [cone, h7, hw, mul_zero]
  linarith

/-- For two sequences with the same limit the function `S n` is given by the quadratic form. -/
theorem tendsto_cone {l : Filter ℕ} (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 P)) (hP : P.2.1 ∈ N.dom) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {w : ℝ × ℝ × F}
    (hw : Tendsto (fun n => (ε n)⁻¹ • (p' n - p n)) l (𝓝 w)) :
    Tendsto (fun n => (((p' n).1 - (p n).1) * ((p' n).2.1 - (p n).2.1) - N.val n (p n) (p' n)) / ε n ^ 2) l
      (𝓝 (N.cone P w)) := by
  have hμ := N.tendsto_μ.mono_left hl
  have hν := N.tendsto_ν.mono_left hl
  have s1 : ∀ {p : ℕ → ℝ × ℝ × F}, Tendsto p l (𝓝 P) → Tendsto (fun n => N.s n (p n)) l (𝓝 (N.ν₀ * P.2.1 / 2)) :=
    fun hp => by simpa [s] using ((hν.mul hp.snd_nhds.fst_nhds).sub (hμ.mul hp.fst_nhds)).div_const 2
  have h1 : Tendsto (fun n => N.par n (p n)) l (𝓝 (N.par₀ P)) :=
    ((N.tendsto_θ.mono_left hl).prodMk_nhds (s1 hp)).prodMk_nhds
      ((N.tendsto_a.mono_left hl).prodMk_nhds hp.snd_nhds.snd_nhds)
  have h2 : Tendsto (fun n => N.diff n (p n) (p' n)) l (𝓝 0) := by
    have k := ((s1 hp').sub (s1 hp)).prodMk_nhds (hp'.snd_nhds.snd_nhds.sub hp.snd_nhds.snd_nhds)
    rw [sub_self, sub_self] at k
    exact k
  have h0 : parArgs (N.par₀ P, 0) ∈ ball (C.base F v₀) ρ := by rw [parArgs₀]; exact N.args₀_mem hP hP
  have h3 := (N.good.continuousAt_quad h0 h0).tendsto.comp (h1.prodMk_nhds h2)
  have h4 : Tendsto (fun n => (ε n)⁻¹ • N.diff n (p n) (p' n)) l (𝓝 (N.slope w)) := by
    have k := (((hν.mul hw.snd_nhds.fst_nhds).sub (hμ.mul hw.fst_nhds)).div_const 2).prodMk_nhds hw.snd_nhds.snd_nhds
    rw [zero_mul, sub_zero, ← slope_apply] at k
    refine k.congr fun n => ?_
    simp only [diff, s, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1; ring
  have h5 : Continuous fun x : (ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) × (ℝ × F) => x.1 x.2 x.2 :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have h6 := (hw.fst_nhds.mul hw.snd_nhds.fst_nhds).sub ((h5.tendsto _).comp (h3.prodMk_nhds h4))
  refine h6.congr' ?_
  filter_upwards [N.eventually_mem hl hp hp hP hP, N.eventually_mem hl hp hp' hP hP] with n k1 k2
  have k3 := (hε n).ne'
  rw [N.val_eq k1 k2]
  simp only [Function.comp_apply, map_smul, smul_apply, smul_eq_mul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd]
  field_simp

/-- The difference of causally related events is causal in the limit. -/
theorem cone_nonneg {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 P)) (hP : P.2.1 ∈ N.dom) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {w : ℝ × ℝ × F}
    (hw : Tendsto (fun n => (ε n)⁻¹ • (p' n - p n)) l (𝓝 w))
    (h : ∀ᶠ n in l, Causal (N.event n (p n)) (N.event n (p' n))) : 0 ≤ N.cone P w := by
  refine ge_of_tendsto (N.tendsto_cone hl hp hp' hP hε hw) ?_
  filter_upwards [h, N.eventually_mem hl hp hp' hP hP] with n k1 k2
  exact div_nonneg (sub_nonneg.2 ((N.causal_iff k2).1 k1).2) (sq_nonneg _)

omit [FiniteDimensional ℝ F] in
/-- A linear function that is not positive on the future directed timelike vectors at `P`. In the paper this is
`w ↦ g(k, w)` for a future directed causal vector `k`. -/
structure IsDirection (P : ℝ × ℝ × F) (f : ℝ × ℝ × F →L[ℝ] ℝ) : Prop where
  ne_zero : f ≠ 0
  nonpos : ∀ w : ℝ × ℝ × F, 0 < w.2.1 → 0 < N.cone P w → f w ≤ 0

variable {N}

/-- A direction that vanishes at a causal vector is given by this vector. -/
theorem IsDirection.eq_polar (hP : P.2.1 ∈ N.dom) {f : ℝ × ℝ × F →L[ℝ] ℝ} (hf : N.IsDirection P f)
    {w : ℝ × ℝ × F} (hw : 0 ≤ N.cone P w) (hv : 0 < w.2.1 ∨ w.2.1 = 0 ∧ 0 < w.1) (h : f w = 0) :
    ∃ c > 0, ∀ x, f x = -(c * N.polar P w x) := by
  have hz : w.2.1 = 0 → w.2.2 = 0 := fun k => by
    have := N.cone_line_le hP k
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
  -- where the derivative of the form is positive, `f` is not positive
  have h1 : ∀ x, 0 < N.polar P w x → f x ≤ 0 := fun x hx => by
    have k1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < N.polar P w x + τ * N.cone P x := by
      have : Tendsto (fun τ : ℝ => N.polar P w x + τ * N.cone P x) (𝓝[>] 0) (𝓝 (N.polar P w x)) :=
        ((by fun_prop : Continuous fun τ : ℝ => N.polar P w x + τ * N.cone P x).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds
      exact this.eventually_const_lt hx
    have k2 : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < (w + τ • x).2.1 := by
      rcases hv with hv | ⟨hv, hu⟩
      · have : Tendsto (fun τ : ℝ => (w + τ • x).2.1) (𝓝[>] 0) (𝓝 w.2.1) :=
          ((by fun_prop : Continuous fun τ : ℝ => (w + τ • x).2.1).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
        exact this.eventually_const_lt hv
      · have hx' : 0 < x.2.1 := by
          have e : N.polar P w x = w.1 * x.2.1 := by
            have : N.slope w = 0 := by rw [slope_apply, hv, hz hv]; simp
            simp only [polar, this, map_zero, zero_apply, hv]; ring
          rw [e] at hx
          exact pos_of_mul_pos_right hx hu.le
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        have : (0 : ℝ) < τ := hτ
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hv, zero_add, smul_eq_mul]
        positivity
    obtain ⟨τ, a1, a2, a3⟩ := (k1.and (k2.and self_mem_nhdsWithin)).exists
    have hτ : (0 : ℝ) < τ := a3
    have k3 := hf.nonpos (w + τ • x) a2 (by
      rw [cone_add_smul]; nlinarith [mul_pos hτ a1])
    rw [map_add, map_smul, h, zero_add, smul_eq_mul] at k3
    exact nonpos_of_mul_nonpos_right k3 hτ
  -- a vector at which the derivative is one
  obtain ⟨e, he⟩ : ∃ e, N.polar P w e = 1 := by
    rcases hv with hv | ⟨hv, hu⟩
    · refine ⟨(w.2.1⁻¹, 0, 0), ?_⟩
      have : N.slope (w.2.1⁻¹, 0, 0) = 0 := by rw [slope_apply]; simp
      simp only [polar, this, map_zero, zero_apply]
      rw [mul_zero, inv_mul_cancel₀ hv.ne']; ring
    · refine ⟨(0, w.1⁻¹, 0), ?_⟩
      have : N.slope w = 0 := by rw [slope_apply, hv, hz hv]; simp
      simp only [polar, this, map_zero, zero_apply, hv]
      rw [mul_inv_cancel₀ hu.ne']; ring
  have hadd : ∀ x y (τ : ℝ), N.polar P w (x + τ • y) = N.polar P w x + τ * N.polar P w y := fun x y τ => by
    simp only [polar, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd]
    ring
  have h2 : ∀ x, N.polar P w x = 0 → f x = 0 := fun x hx => by
    have k : ∀ τ : ℝ, f e + τ * f x ≤ 0 := fun τ => by
      have := h1 (e + τ • x) (by rw [hadd, he, hx]; norm_num)
      rwa [map_add, map_smul, smul_eq_mul] at this
    by_contra hne
    have k1 := k ((1 - f e) / f x)
    rw [div_mul_cancel₀ _ hne] at k1
    linarith
  have h3 : ∀ x, f x = N.polar P w x * f e := fun x => by
    have k := h2 (x + (-N.polar P w x) • e) (by rw [hadd, he]; ring)
    rw [map_add, map_smul, smul_eq_mul] at k
    linarith
  refine ⟨-f e, ?_, fun x => by rw [h3 x]; ring⟩
  refine neg_pos.2 (lt_of_le_of_ne (h1 e (by rw [he]; exact one_pos)) fun k => hf.ne_zero ?_)
  refine ContinuousLinearMap.ext fun x => ?_
  rw [h3 x, k, mul_zero, zero_apply]

/-- If two directions vanish at the same causal vector, then they are proportional. -/
theorem IsDirection.proportional (hP : P.2.1 ∈ N.dom) {f f' : ℝ × ℝ × F →L[ℝ] ℝ} (hf : N.IsDirection P f)
    (hf' : N.IsDirection P f') {w : ℝ × ℝ × F} (hw0 : w ≠ 0) (hw : 0 ≤ N.cone P w) (h : f w = 0) (h' : f' w = 0) :
    ∃ c > (0 : ℝ), f' = c • f := by
  have hz : w.2.1 = 0 → w.2.2 = 0 := fun k => by
    have := N.cone_line_le hP k
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
  -- one of `w` and `-w` is directed to the future
  obtain ⟨w', a1, a2, a3, a4⟩ : ∃ w', 0 ≤ N.cone P w' ∧ (0 < w'.2.1 ∨ w'.2.1 = 0 ∧ 0 < w'.1) ∧ f w' = 0 ∧
      f' w' = 0 := by
    have hneg : N.cone P (-w) = N.cone P w := N.cone_neg w
    have hfn : f (-w) = 0 ∧ f' (-w) = 0 := by rw [map_neg, map_neg, h, h', neg_zero]; exact ⟨rfl, rfl⟩
    rcases lt_trichotomy w.2.1 0 with k | k | k
    · exact ⟨-w, hneg ▸ hw, .inl (neg_pos.2 k), hfn⟩
    · rcases lt_trichotomy w.1 0 with k' | k' | k'
      · exact ⟨-w, hneg ▸ hw, .inr ⟨by simp [k], neg_pos.2 k'⟩, hfn⟩
      · exact absurd (Prod.ext k' (Prod.ext k (hz k))) hw0
      · exact ⟨w, hw, .inr ⟨k, k'⟩, h, h'⟩
    · exact ⟨w, hw, .inl k, h, h'⟩
  obtain ⟨c, hc, k⟩ := hf.eq_polar hP a1 a2 a3
  obtain ⟨c', hc', k'⟩ := hf'.eq_polar hP a1 a2 a4
  refine ⟨c' / c, div_pos hc' hc, ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  rw [smul_apply, k, k', smul_eq_mul]
  field_simp

end Magnified

end PhysicalMemory
