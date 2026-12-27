module

public import PhysicalMemory.Geometry.Between

/-!
# The derivative of the rescaled function `S n`

For an event with the coordinates `Y`, which may be large, we divide the function `S n (·, Y)` by a number `L`. Its
derivative is `RayChart.grad`, a continuous function of numbers and vectors that stay bounded for `L = 1 + |U| + |V|`.
So the derivatives converge, uniformly close to a point, as soon as these numbers and vectors do.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

/-- The displacement of the first of two points. -/
noncomputable def incl (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : ℝ × ℝ × F →L[ℝ] F × F :=
  ((ContinuousLinearMap.snd ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F))).prod 0

@[simp]
theorem incl_apply (x : ℝ × ℝ × F) : incl F x = (x.2.2, 0) := rfl

/-- The change of the arguments of the form, divided by `ν`. Here `k ^ 2 = μ / ν`. -/
noncomputable def shift (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℝ) : ℝ × ℝ × F →L[ℝ] Args E F :=
  ((0 : ℝ × ℝ × F →L[ℝ] E × E).prod (((1 / 2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F)) -
    k ^ 2 • .fst ℝ ℝ (ℝ × F))).prod 0)).prod (k • incl F)

theorem shift_apply (k : ℝ) (x : ℝ × ℝ × F) :
    shift E F k x = ((0, ((x.2.1 - k ^ 2 * x.1) / 2, 0)), k • (x.2.2, 0)) := by
  simp [shift, div_eq_inv_mul]

/-- The parameters: the arguments of the form, the root of `μ / ν`, two multiples of the pair of displacements, and
multiples of the differences of `u` and `v`. -/
abbrev Slopes (E F : Type) := Args E F × ℝ × (F × F) × (F × F) × (ℝ × ℝ)

/-- The derivative of the rescaled function. -/
noncomputable def RayChart.grad (C : RayChart E q) (A : F →L[ℝ] E) (p : Slopes E F) : ℝ × ℝ × F →L[ℝ] ℝ :=
  -(p.2.2.2.2.2 • .fst ℝ ℝ (ℝ × F) + p.2.2.2.2.1 • (ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F))) -
    ((evalSq p.2.2.1).comp ((fderiv ℝ (C.form A) p.1).comp (shift E F p.2.1)) +
      (C.form A p.1 p.2.2.2.1 + (C.form A p.1).flip p.2.2.2.1).comp (incl F))

theorem RayChart.grad_apply (p : Slopes E F) (x : ℝ × ℝ × F) : C.grad A p x =
    -(p.2.2.2.2.2 * x.1 + p.2.2.2.2.1 * x.2.1) -
      (fderiv ℝ (C.form A) p.1 (shift E F p.2.1 x) p.2.2.1 p.2.2.1 +
        (C.form A p.1 p.2.2.2.1 (x.2.2, 0) + C.form A p.1 (x.2.2, 0) p.2.2.2.1)) := by
  simp [RayChart.grad]

theorem RayChart.Good.continuousAt_grad [FiniteDimensional ℝ F] (G : C.Good A v₀ ρ K) {p : Slopes E F}
    (hp : p.1 ∈ ball (C.base F v₀) ρ) : ContinuousAt (C.grad A) p := by
  refine continuousAt_clm_apply.2 fun x => ?_
  simp only [RayChart.grad_apply, shift_apply]
  have h1 : ContinuousAt (fun p : Slopes E F => C.form A p.1) p :=
    ContinuousAt.comp (g := C.form A) (G.contDiffAt _ hp).continuousAt continuousAt_fst
  have h2 : ContinuousAt (fun p : Slopes E F => fderiv ℝ (C.form A) p.1) p :=
    ContinuousAt.comp (g := fderiv ℝ (C.form A))
      ((G.contDiffAt _ hp).fderiv_right (m := 0) (by norm_num)).continuousAt continuousAt_fst
  have h3 : ContinuousAt (fun p : Slopes E F =>
      (((0, ((x.2.1 - p.2.1 ^ 2 * x.1) / 2, 0)), p.2.1 • (x.2.2, 0)) : Args E F)) p := by fun_prop
  have h4 : ContinuousAt (fun p : Slopes E F => p.2.2.1) p := by fun_prop
  have h5 : ContinuousAt (fun p : Slopes E F => p.2.2.2.1) p := by fun_prop
  have h6 : ContinuousAt (fun p : Slopes E F => -(p.2.2.2.2.2 * x.1 + p.2.2.2.2.1 * x.2.1)) p := by fun_prop
  exact h6.sub ((((h2.clm_apply h3).clm_apply h4).clm_apply h4).add
    (((h1.clm_apply h5).clm_apply continuousAt_const).add ((h1.clm_apply continuousAt_const).clm_apply h5)))

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {n : ℕ}

/-- The parameters for the events with the coordinates `D` and `Y`. -/
noncomputable def slopes (n : ℕ) (L : ℝ) (Y D : ℝ × ℝ × F) : Slopes E F :=
  (N.args n D Y, √(N.μ n / N.ν n), √(N.ν n / L) • (D.2.2, Y.2.2), L⁻¹ • (D.2.2, Y.2.2),
    (L⁻¹ * (Y.1 - D.1), L⁻¹ * (Y.2.1 - D.2.1)))

/-- The function `S n (·, Y)`. -/
noncomputable def sepTo (n : ℕ) (Y D : ℝ × ℝ × F) : ℝ := (Y.1 - D.1) * (Y.2.1 - D.2.1) - N.val n D Y

theorem hasFDerivAt_args (Y D : ℝ × ℝ × F) :
    HasFDerivAt (fun D => N.args n D Y) (N.ν n • shift E F √(N.μ n / N.ν n)) D := by
  have hν := N.ν_pos n
  have h1 : √(N.μ n / N.ν n) ^ 2 = N.μ n / N.ν n := Real.sq_sqrt (div_pos (N.μ_pos n) hν).le
  have h2 : N.ν n * √(N.μ n / N.ν n) = N.a n := by
    rw [a, ← Real.sqrt_sq hν.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hν.le]
    congr 1; field_simp
  have h3 : (fun D => N.args n D Y) =
      fun D => N.args n 0 Y + (N.ν n • shift E F √(N.μ n / N.ν n)) D := funext fun D => by
    rw [smul_apply, shift_apply, h1]
    simp only [args, s, Prod.smul_mk, Prod.mk_add_mk, smul_smul, h2, smul_zero, add_zero, Prod.fst_zero,
      Prod.snd_zero, mul_zero, zero_add, sub_zero, zero_div, smul_eq_mul]
    congr 4
    field_simp
  rw [h3]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

theorem hasFDerivAt_sepTo {L : ℝ} (hL : 0 < L) {Y D : ℝ × ℝ × F} (h : N.args n D Y ∈ ball (C.base F v₀) ρ) :
    HasFDerivAt (fun D => L⁻¹ * N.sepTo n Y D) (C.grad A (N.slopes n L Y D)) D := by
  have hν := N.ν_pos n
  have h1 : HasFDerivAt (fun D => C.form A (N.args n D Y))
      ((fderiv ℝ (C.form A) (N.args n D Y)).comp (N.ν n • shift E F √(N.μ n / N.ν n))) D :=
    HasFDerivAt.comp (g := C.form A) D
      ((N.good.contDiffAt _ h).differentiableAt two_ne_zero).hasFDerivAt (N.hasFDerivAt_args Y D)
  have h2 : HasFDerivAt (fun D : ℝ × ℝ × F => (D.2.2, Y.2.2)) (incl F) D := by
    have k : (fun D : ℝ × ℝ × F => (D.2.2, Y.2.2)) = fun D => (0, Y.2.2) + incl F D := funext fun D => by simp
    rw [k]
    exact (incl F).hasFDerivAt.const_add _
  have h3 : HasFDerivAt (fun D : ℝ × ℝ × F => (Y.1 - D.1) * (Y.2.1 - D.2.1))
      ((Y.1 - D.1) • -((ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F))) +
        (Y.2.1 - D.2.1) • -(.fst ℝ ℝ (ℝ × F))) D :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × F)).hasFDerivAt.const_sub Y.1).mul
      (((ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F))).hasFDerivAt.const_sub Y.2.1)
  refine ((h3.sub ((h1.clm_apply h2).clm_apply h2)).const_mul L⁻¹).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  have h4 : √(N.ν n / L) * √(N.ν n / L) = N.ν n / L := Real.mul_self_sqrt (div_pos hν hL).le
  rw [RayChart.grad_apply]
  simp only [slopes, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc √(N.ν n / L), h4]
  simp
  field_simp
  ring

/-- If the parameters converge, then the rescaled functions are close to a linear function. -/
theorem exists_approx [FiniteDimensional ℝ F] {l : Filter ℕ} {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    {Y : ℕ → ℝ × ℝ × F} {P : ℝ × ℝ × F} {p : Slopes E F}
    (h : Tendsto (fun x : (ℝ × ℝ × F) × ℕ => N.slopes x.2 (L x.2) (Y x.2) x.1) (𝓝 P ×ˢ l) (𝓝 p))
    (hp : p.1 ∈ ball (C.base F v₀) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 P, ∀ᶠ n in l, ∀ D ∈ U, ∀ D' ∈ U, N.args n D (Y n) ∈ ball (C.base F v₀) ρ ∧
      |(L n)⁻¹ * N.sepTo n (Y n) D - (L n)⁻¹ * N.sepTo n (Y n) D' - C.grad A p (D - D')| ≤ ε * ‖D - D'‖ := by
  have h1 := ((N.good.continuousAt_grad hp).tendsto.comp h).eventually (ball_mem_nhds _ hε)
  have h2 : ∀ᶠ x : (ℝ × ℝ × F) × ℕ in 𝓝 P ×ˢ l, N.args x.2 x.1 (Y x.2) ∈ ball (C.base F v₀) ρ :=
    h.fst_nhds.eventually (isOpen_ball.mem_nhds hp)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h1.and h2)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 ha
  refine ⟨ball P r, ball_mem_nhds _ hr, hb.mono fun n hn D hD D' hD' => ⟨(hab (hr' hD) hn).2, ?_⟩⟩
  refine (convex_ball P r).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun D => (L n)⁻¹ * N.sepTo n (Y n) D)
    (f' := fun D => C.grad A (N.slopes n (L n) (Y n) D)) (fun D hD => ?_) (fun D hD => ?_) hD' hD
  · exact (N.hasFDerivAt_sepTo (hL n) (hab (hr' hD) hn).2).hasFDerivWithinAt
  · exact (mem_ball_iff_norm.1 (hab (hr' hD) hn).1).le

/-- If the slopes have the same limit at all points of a compact convex set, the differences of `S n` are almost linear
on the whole set. -/
theorem eventually_approx [FiniteDimensional ℝ F] {l : Filter ℕ} {L : ℕ → ℝ} (hL : ∀ n, 0 < L n)
    {Y : ℕ → ℝ × ℝ × F} {T : Set (ℝ × ℝ × F)} (hT : IsCompact T) (hTc : Convex ℝ T) {p : Slopes E F}
    (h : ∀ P ∈ T, Tendsto (fun x : (ℝ × ℝ × F) × ℕ => N.slopes x.2 (L x.2) (Y x.2) x.1) (𝓝 P ×ˢ l) (𝓝 p))
    (hp : p.1 ∈ ball (C.base F v₀) ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ D ∈ T, ∀ D' ∈ T, N.args n D (Y n) ∈ ball (C.base F v₀) ρ ∧
      |(L n)⁻¹ * N.sepTo n (Y n) D - (L n)⁻¹ * N.sepTo n (Y n) D' - C.grad A p (D - D')| ≤ ε * ‖D - D'‖ := by
  have key : ∀ᶠ n in l, ∀ D ∈ T, C.grad A (N.slopes n (L n) (Y n) D) ∈ ball (C.grad A p) ε ∧
      N.args n D (Y n) ∈ ball (C.base F v₀) ρ := by
    refine hT.induction_on (p := fun s => ∀ᶠ n in l, ∀ D ∈ s, C.grad A (N.slopes n (L n) (Y n) D) ∈
      ball (C.grad A p) ε ∧ N.args n D (Y n) ∈ ball (C.base F v₀) ρ) (by simp)
      (fun s t hst ht => ht.mono fun n k D hD => k D (hst hD)) (fun s t hs ht => ?_) fun P hP => ?_
    · filter_upwards [hs, ht] with n k1 k2 D hD using hD.elim (k1 D) (k2 D)
    · have h1 := ((N.good.continuousAt_grad hp).tendsto.comp (h P hP)).eventually (ball_mem_nhds _ hε)
      have h2 : ∀ᶠ x : (ℝ × ℝ × F) × ℕ in 𝓝 P ×ˢ l, N.args x.2 x.1 (Y x.2) ∈ ball (C.base F v₀) ρ :=
        (h P hP).fst_nhds.eventually (isOpen_ball.mem_nhds hp)
      obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h1.and h2)
      exact ⟨{D | pa D}, mem_nhdsWithin_of_mem_nhds ha, hb.mono fun n hn D hD => hab hD hn⟩
  filter_upwards [key] with n hn D hD D' hD'
  refine ⟨(hn D hD).2, ?_⟩
  refine hTc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun D => (L n)⁻¹ * N.sepTo n (Y n) D)
    (f' := fun D => C.grad A (N.slopes n (L n) (Y n) D)) (fun D hD => ?_) (fun D hD => ?_) hD' hD
  · exact (N.hasFDerivAt_sepTo (hL n) (hn D hD).2).hasFDerivWithinAt
  · exact (mem_ball_iff_norm.1 (hn D hD).1).le

end Magnified

end PhysicalMemory
