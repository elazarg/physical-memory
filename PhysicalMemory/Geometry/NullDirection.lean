module

public import PhysicalMemory.Geometry.Samples

/-!
# Directions and null lines

Let `R`, `P`, `Q` be points of the limit order with `R` before `P` and `P` before `Q`, and let `f` be a linear function
at `P`. If `f` is not negative in the directions of the points strictly before `Q`, and not positive in the directions
of the points strictly after `R`, then `R` is not strictly before `Q`. So the later points in a limit of pasts with the
direction `f` and the earlier points on the boundary of another one are on one null line.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q R : ℝ × ℝ × F}

theorem differentiableAt_sep_left (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) :
    DifferentiableAt ℝ (fun D => N.wave.sep D Q) P := by
  have h1 : DifferentiableAt ℝ (fun D : ℝ × ℝ × F => C.form A (N.args₀ D.2.1 Q.2.1)) P :=
    DifferentiableAt.comp (g := C.form A) (f := fun D : ℝ × ℝ × F => N.args₀ D.2.1 Q.2.1) P
      ((N.good.contDiffAt _ (N.args₀_mem hP hQ)).differentiableAt (by norm_num)) (by unfold args₀; fun_prop)
  have h2 : DifferentiableAt ℝ (fun D : ℝ × ℝ × F => (D.2.2, Q.2.2)) P := by fun_prop
  exact (by fun_prop : DifferentiableAt ℝ (fun D : ℝ × ℝ × F => (Q.1 - D.1) * (Q.2.1 - D.2.1)) P).sub
    ((h1.clm_apply h2).clm_apply h2)

theorem differentiableAt_sep_right (hP : P.2.1 ∈ N.dom) (hR : R.2.1 ∈ N.dom) :
    DifferentiableAt ℝ (fun D => N.wave.sep R D) P := by
  have h1 : DifferentiableAt ℝ (fun D : ℝ × ℝ × F => C.form A (N.args₀ R.2.1 D.2.1)) P :=
    DifferentiableAt.comp (g := C.form A) (f := fun D : ℝ × ℝ × F => N.args₀ R.2.1 D.2.1) P
      ((N.good.contDiffAt _ (N.args₀_mem hR hP)).differentiableAt (by norm_num)) (by unfold args₀; fun_prop)
  have h2 : DifferentiableAt ℝ (fun D : ℝ × ℝ × F => (R.2.2, D.2.2)) P := by fun_prop
  exact (by fun_prop : DifferentiableAt ℝ (fun D : ℝ × ℝ × F => (D.1 - R.1) * (D.2.1 - R.2.1)) P).sub
    ((h1.clm_apply h2).clm_apply h2)

/-- The quotients along a line. -/
theorem tendsto_slope {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → ℝ} {x : G}
    (h : DifferentiableAt ℝ f x) (w : G) :
    Tendsto (fun τ : ℝ => τ⁻¹ * (f (x + τ • w) - f x)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x w)) := by
  have k := (h.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right
  simpa using k

theorem tendsto_line (P w : ℝ × ℝ × F) : Tendsto (fun τ : ℝ => P + τ • w) (𝓝[>] 0) (𝓝 P) :=
  ((by fun_prop : Continuous fun τ : ℝ => P + τ • w).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds

/-- The directions of a function that is zero at `P`. -/
theorem eventually_pos_of_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G → ℝ} {x : G}
    (h : DifferentiableAt ℝ f x) (h0 : f x = 0) {w : G} (hw : 0 < fderiv ℝ f x w) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < f (x + τ • w) := by
  filter_upwards [(tendsto_slope h w).eventually_const_lt hw, self_mem_nhdsWithin] with τ k1 k2
  rw [h0, sub_zero] at k1
  exact pos_of_mul_pos_right k1 (inv_pos.2 k2).le

/-- The derivative in `u`. -/
theorem fderiv_sep_left_line (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) :
    fderiv ℝ (fun D => N.wave.sep D Q) P (1, 0, 0) = -(Q.2.1 - P.2.1) := by
  refine tendsto_nhds_unique (tendsto_slope (N.differentiableAt_sep_left hP hQ) _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ : τ ≠ 0 := ne_of_gt hτ
  have e : P + τ • ((1 : ℝ), (0 : ℝ), (0 : F)) = (P.1 + τ, P.2) := by ext <;> simp
  rw [e, WaveForm.sep_add_left]; field_simp; ring

theorem fderiv_sep_right_line (hP : P.2.1 ∈ N.dom) (hR : R.2.1 ∈ N.dom) :
    fderiv ℝ (fun D => N.wave.sep R D) P (1, 0, 0) = P.2.1 - R.2.1 := by
  refine tendsto_nhds_unique (tendsto_slope (N.differentiableAt_sep_right hP hR) _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ : τ ≠ 0 := ne_of_gt hτ
  have e : P + τ • ((1 : ℝ), (0 : ℝ), (0 : F)) = (P.1 + τ, P.2) := by ext <;> simp
  rw [e, WaveForm.sep_add_right]; field_simp; ring

/-- The function `S` is concave on the points with one value of `v`. -/
theorem le_fderiv_sep_left (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) (h0 : N.wave.sep P Q = 0) {D : ℝ × ℝ × F}
    (hD : D.2.1 = P.2.1) : N.wave.sep D Q ≤ fderiv ℝ (fun D => N.wave.sep D Q) P (D - P) := by
  refine ge_of_tendsto (tendsto_slope (N.differentiableAt_sep_left hP hQ) _) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
  set w := D.2.2 - P.2.2 with hw
  have e1 : P + τ • (D - P) = (P.1 + τ * (D.1 - P.1), P.2.1, P.2.2 + τ • w) := by
    ext <;> simp [hD, hw]
  have e2 : D = (D.1, P.2.1, P.2.2 + w) := by rw [hw, add_sub_cancel, ← hD]
  have e3 : N.wave.sep D Q = N.wave.sep (D.1, P.2.1, P.2.2 + w) Q := by rw [← e2]
  have e4 : (τ • w, (0 : F)) = τ • (w, (0 : F)) := by simp
  rw [e1, e3, WaveForm.sep_move₁, WaveForm.sep_move₁, h0]
  have k := (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 / 2).trans (WaveForm.quad₁_ge (m := N.wave) hP hQ w)
  simp only [WaveForm.lin₁, e4, map_smul, smul_apply, smul_eq_mul]
  rw [inv_mul_eq_div, le_div_iff₀ hτ.1]
  nlinarith [mul_nonneg (mul_nonneg hτ.1.le (sub_nonneg.2 hτ.2.le)) k]

theorem le_fderiv_sep_right (hP : P.2.1 ∈ N.dom) (hR : R.2.1 ∈ N.dom) (h0 : N.wave.sep R P = 0) {D : ℝ × ℝ × F}
    (hD : D.2.1 = P.2.1) : N.wave.sep R D ≤ fderiv ℝ (fun D => N.wave.sep R D) P (D - P) := by
  refine ge_of_tendsto (tendsto_slope (N.differentiableAt_sep_right hP hR) _) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
  set w := D.2.2 - P.2.2 with hw
  have e1 : P + τ • (D - P) = (P.1 + τ * (D.1 - P.1), P.2.1, P.2.2 + τ • w) := by
    ext <;> simp [hD, hw]
  have e2 : D = (D.1, P.2.1, P.2.2 + w) := by rw [hw, add_sub_cancel, ← hD]
  have e3 : N.wave.sep R D = N.wave.sep R (D.1, P.2.1, P.2.2 + w) := by rw [← e2]
  have e4 : ((0 : F), τ • w) = τ • ((0 : F), w) := by simp
  rw [e1, e3, WaveForm.sep_move₂, WaveForm.sep_move₂, h0]
  have k := (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 / 2).trans (WaveForm.quad₂_ge (m := N.wave) hR hP w)
  simp only [WaveForm.lin₂, e4, map_smul, smul_apply, smul_eq_mul]
  rw [inv_mul_eq_div, le_div_iff₀ hτ.1]
  nlinarith [mul_nonneg (mul_nonneg hτ.1.le (sub_nonneg.2 hτ.2.le)) k]

/-- `f` is not negative in the directions of the points strictly before `Q`. -/
def Up (P : ℝ × ℝ × F) (f : ℝ × ℝ × F →L[ℝ] ℝ) (Q : ℝ × ℝ × F) : Prop :=
  N.wave.Le P Q ∧ ∀ w, (∀ᶠ τ : ℝ in 𝓝[>] 0, N.wave.Before (P + τ • w) Q) → 0 ≤ f w

/-- `f` is not positive in the directions of the points strictly after `R`. -/
def Down (P : ℝ × ℝ × F) (f : ℝ × ℝ × F →L[ℝ] ℝ) (R : ℝ × ℝ × F) : Prop :=
  N.wave.Le R P ∧ ∀ w, (∀ᶠ τ : ℝ in 𝓝[>] 0, N.wave.Before R (P + τ • w)) → f w ≤ 0

variable {N} {f : ℝ × ℝ × F →L[ℝ] ℝ}

theorem eventually_dom (hP : P.2.1 ∈ N.dom) (w : ℝ × ℝ × F) : ∀ᶠ τ : ℝ in 𝓝[>] 0, (P + τ • w).2.1 ∈ N.dom :=
  (tendsto_line P w).snd_nhds.fst_nhds.eventually_mem (N.wave.isOpen_dom.mem_nhds hP)

theorem eq_zero_of_nonneg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G →L[ℝ] ℝ} (h : ∀ w, 0 ≤ f w) :
    f = 0 := ContinuousLinearMap.ext fun w => by
  have k1 := h w
  have k2 := h (-w)
  rw [map_neg] at k2
  exact le_antisymm (neg_nonneg.1 k2) k1

theorem Up.not_before (hf : f ≠ 0) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) (h : N.Up P f Q) :
    ¬ N.wave.Before P Q := fun k => hf (eq_zero_of_nonneg fun w => h.2 w (by
  have k1 := (N.differentiableAt_sep_left hP hQ).continuousAt.tendsto.comp (tendsto_line P w)
  filter_upwards [k1.eventually_const_lt k.2, (tendsto_line P w).snd_nhds.fst_nhds.eventually_lt_const k.1] with τ a b
    using ⟨b, a⟩))

theorem Down.not_before (hf : f ≠ 0) (hP : P.2.1 ∈ N.dom) (hR : R.2.1 ∈ N.dom) (h : N.Down P f R) :
    ¬ N.wave.Before R P := fun k => neg_ne_zero.2 hf (eq_zero_of_nonneg fun w => by
  rw [neg_apply, neg_nonneg]
  refine h.2 w ?_
  have k1 := (N.differentiableAt_sep_right hP hR).continuousAt.tendsto.comp (tendsto_line P w)
  filter_upwards [k1.eventually_const_lt k.2, (tendsto_line P w).snd_nhds.fst_nhds.eventually_const_lt k.1] with τ a b
    using ⟨b, a⟩)

/-- The function is a positive multiple of the derivative of `S`. -/
theorem Up.exists_smul (hf : f ≠ 0) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) (h : N.Up P f Q)
    (hv : P.2.1 < Q.2.1) : N.wave.sep P Q = 0 ∧ ∃ c > (0 : ℝ), f = c • fderiv ℝ (fun D => N.wave.sep D Q) P := by
  have h0 : N.wave.sep P Q = 0 := le_antisymm (not_lt.1 fun k => h.not_before hf hP hQ ⟨hv, k⟩) h.1.2.1
  refine ⟨h0, exists_eq_smul_of_nonneg (fun k => ?_) hf fun w hw => h.2 w ?_⟩
  · have k1 := N.fderiv_sep_left_line hP hQ
    rw [k, zero_apply] at k1; linarith
  · filter_upwards [eventually_pos_of_fderiv (N.differentiableAt_sep_left hP hQ) h0 hw,
      (tendsto_line P w).snd_nhds.fst_nhds.eventually_lt_const hv] with τ a b using ⟨b, a⟩

theorem Down.exists_smul (hf : f ≠ 0) (hP : P.2.1 ∈ N.dom) (hR : R.2.1 ∈ N.dom) (h : N.Down P f R)
    (hv : R.2.1 < P.2.1) : N.wave.sep R P = 0 ∧ ∃ c > (0 : ℝ), -f = c • fderiv ℝ (fun D => N.wave.sep R D) P := by
  have h0 : N.wave.sep R P = 0 := le_antisymm (not_lt.1 fun k => h.not_before hf hP hR ⟨hv, k⟩) h.1.2.1
  refine ⟨h0, exists_eq_smul_of_nonneg (fun k => ?_) (neg_ne_zero.2 hf) fun w hw => ?_⟩
  · have k1 := N.fderiv_sep_right_line hP hR
    rw [k, zero_apply] at k1; linarith
  · rw [neg_apply, neg_nonneg]
    refine h.2 w ?_
    filter_upwards [eventually_pos_of_fderiv (N.differentiableAt_sep_right hP hR) h0 hw,
      (tendsto_line P w).snd_nhds.fst_nhds.eventually_const_lt hv] with τ a b using ⟨b, a⟩

/-- A point `R` before `P` and a point `Q` after `P` for the same `f` are not strictly related. -/
theorem Up.not_before_of_down (hm : N.wave.IsOrder) (hf : f ≠ 0) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom)
    (hR : R.2.1 ∈ N.dom) (h : N.Up P f Q) (h' : N.Down P f R) : ¬ N.wave.Before R Q := fun hRQ => by
  rcases h'.1.1.eq_or_lt with a | a <;> rcases h.1.1.eq_or_lt with b | b
  · exact absurd hRQ.1 (by rw [a, b]; exact lt_irrefl _)
  · -- `R` and `P` differ in `u` only
    obtain ⟨c1, c2⟩ := h'.1.eq_of_eq hR a
    have c3 : R.1 < P.1 := c2.lt_of_ne fun k => h.not_before hf hP hQ (Prod.ext k c1 ▸ hRQ)
    obtain ⟨-, c, hc, e⟩ := h.exists_smul hf hP hQ b
    have e1 : f (1, 0, 0) < 0 := by
      rw [e, smul_apply, N.fderiv_sep_left_line hP hQ, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hc (by linarith)
    set M := (f (0, 1, 0) - 1) / f (1, 0, 0) with hM
    have e2 : f (-M, 1, 0) = 1 := by
      have : ((-M, 1, 0) : ℝ × ℝ × F) = -M • ((1 : ℝ), (0 : ℝ), (0 : F)) + (0, 1, 0) := by ext <;> simp
      rw [this, map_add, map_smul, smul_eq_mul, hM, neg_mul, div_mul_cancel₀ _ e1.ne]; ring
    refine absurd (h'.2 (-M, 1, 0) ?_) (by rw [e2]; norm_num)
    have k1 : Tendsto (fun τ : ℝ => ((P.2.1, P.2.1 + τ) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (P.2.1, P.2.1)) :=
      ((by fun_prop : Continuous fun τ : ℝ => ((P.2.1, P.2.1 + τ) : ℝ × ℝ)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have k2 : Tendsto (fun τ : ℝ => τ * M) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun τ : ℝ => τ * M).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [k1.eventually (N.wave.flat_diag _ hP P.2.2 ((P.1 - R.1) / 2) (by linarith)),
      k2.eventually_lt_const (show 0 < (P.1 - R.1) / 2 by linarith), self_mem_nhdsWithin] with τ d1 d2 d3
    have d3 : (0 : ℝ) < τ := d3
    have e3 : P + τ • ((-M, 1, 0) : ℝ × ℝ × F) = (P.1 - τ * M, P.2.1 + τ, P.2.2) := by
      ext <;> simp; ring
    rw [sub_add_cancel_left, abs_neg, abs_of_pos d3] at d1
    rw [e3]
    refine ⟨by simp only [a]; linarith, ?_⟩
    simp only [WaveForm.sep, c1, add_sub_cancel_left]
    nlinarith [mul_pos (sub_pos.2 d2) d3]
  · -- `P` and `Q` differ in `u` only
    obtain ⟨c1, c2⟩ := h.1.eq_of_eq hP b
    have c3 : P.1 < Q.1 := c2.lt_of_ne fun k => h'.not_before hf hP hR ((Prod.ext k c1 : P = Q) ▸ hRQ)
    obtain ⟨-, c, hc, e⟩ := h'.exists_smul hf hP hR a
    have e1 : f (1, 0, 0) < 0 := by
      have k := congrArg (fun g : ℝ × ℝ × F →L[ℝ] ℝ => g (1, 0, 0)) e
      simp only [neg_apply, smul_apply, N.fderiv_sep_right_line hP hR, smul_eq_mul] at k
      linarith [mul_pos hc (sub_pos.2 a)]
    set M := (f (0, 1, 0) - 1) / f (1, 0, 0) with hM
    have e2 : f (M, -1, 0) = -1 := by
      have : ((M, -1, 0) : ℝ × ℝ × F) = M • ((1 : ℝ), (0 : ℝ), (0 : F)) - (0, 1, 0) := by ext <;> simp
      rw [this, map_sub, map_smul, smul_eq_mul, hM, div_mul_cancel₀ _ e1.ne]; ring
    refine absurd (h.2 (M, -1, 0) ?_) (by rw [e2]; norm_num)
    have k1 : Tendsto (fun τ : ℝ => ((P.2.1 - τ, P.2.1) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (P.2.1, P.2.1)) :=
      ((by fun_prop : Continuous fun τ : ℝ => ((P.2.1 - τ, P.2.1) : ℝ × ℝ)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have k2 : Tendsto (fun τ : ℝ => τ * M) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun τ : ℝ => τ * M).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [k1.eventually (N.wave.flat_diag _ hP P.2.2 ((Q.1 - P.1) / 2) (by linarith)),
      k2.eventually_lt_const (show 0 < (Q.1 - P.1) / 2 by linarith), self_mem_nhdsWithin] with τ d1 d2 d3
    have d3 : (0 : ℝ) < τ := d3
    have e3 : P + τ • ((M, -1, 0) : ℝ × ℝ × F) = (P.1 + τ * M, P.2.1 - τ, P.2.2) := by
      ext <;> simp; ring
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos d3] at d1
    rw [e3]
    refine ⟨by simp only [← b]; linarith, ?_⟩
    simp only [WaveForm.sep, ← c1, sub_sub_cancel]
    nlinarith [mul_pos (sub_pos.2 d2) d3]
  · -- a point between `R` and `Q` with the value of `v` at `P`
    obtain ⟨s1, c, hc, e⟩ := h.exists_smul hf hP hQ b
    obtain ⟨s2, c', hc', e'⟩ := h'.exists_smul hf hP hR a
    have hv := sub_pos.2 hRQ.1
    set δ := N.wave.sep R Q / (2 * (Q.2.1 - R.2.1)) with hδ
    have hδ0 : 0 < δ := div_pos hRQ.2 (by linarith)
    have g1 : N.wave.Le (R.1 + δ, R.2) (Q.1 + -δ, Q.2) := by
      refine ⟨hRQ.1.le, ?_, fun k => absurd k hRQ.1.ne⟩
      have k := WaveForm.sep_add_right N.wave (R.1 + δ, R.2) Q (-δ)
      rw [k, WaveForm.sep_add_left]
      have : δ * (2 * (Q.2.1 - R.2.1)) = N.wave.sep R Q := div_mul_cancel₀ _ (by linarith)
      simp only
      linarith
    obtain ⟨D, h1, h2, h3⟩ := hm.between (R.1 + δ, R.2) (Q.1 + -δ, Q.2) hR hQ g1 P.2.1 ⟨a.le, b.le⟩
    have k1 : 0 < N.wave.sep R D := by
      have := h2.2.1
      rw [WaveForm.sep_add_left, h1] at this
      nlinarith [mul_pos hδ0 (sub_pos.2 a)]
    have k2 : 0 < N.wave.sep D Q := by
      have := h3.2.1
      rw [WaveForm.sep_add_right, h1] at this
      nlinarith [mul_pos hδ0 (sub_pos.2 b)]
    have k3 := mul_pos hc (k2.trans_le (N.le_fderiv_sep_left hP hQ s1 h1))
    have k4 := mul_pos hc' (k1.trans_le (N.le_fderiv_sep_right hP hR s2 h1))
    have k5 := congrArg (fun g : ℝ × ℝ × F →L[ℝ] ℝ => g (D - P)) e
    have k6 := congrArg (fun g : ℝ × ℝ × F →L[ℝ] ℝ => g (D - P)) e'
    simp only [neg_apply, smul_apply, smul_eq_mul] at k5 k6
    linarith

end Magnified

end PhysicalMemory
