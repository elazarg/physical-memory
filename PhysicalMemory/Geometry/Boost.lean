module

public import PhysicalMemory.Geometry.UnitSphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Orders over the round sphere occur close to a great circle

The maps `boost` of the events over a round sphere come from linear maps of a space with an indefinite form. They
preserve the order of the events. For parameters close to one they move all places close to one great circle, so every
finite order that occurs over the sphere occurs with all shortest paths between the places in a cap that is a little
larger than a half-sphere. This is a part of Lemma 11.1 of the geometry paper.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Complex ComplexConjugate

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : ℂ →ₗᵢ[ℝ] V)

/-- The component of a vector in the plane `J`. -/
noncomputable def planar (x : V) : ℂ := ⟨inner ℝ (J 1) x, inner ℝ (J I) x⟩

theorem inner_plane (z : ℂ) (x : V) : inner ℝ (J z) x = (z * conj (planar J x)).re := by
  have h : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.re_add_im]
  have h1 : J z = z.re • J 1 + z.im • J I := by conv_lhs => rw [h, map_add, map_smul, map_smul]
  rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp [planar]

theorem inner_plane_plane (z w : ℂ) : inner ℝ (J z) (J w) = (z * conj w).re := by
  rw [J.inner_map_map, Complex.inner]; simp; ring

theorem planar_plane (z : ℂ) : planar J (J z) = z := by
  apply Complex.ext
  · exact (inner_plane_plane J 1 z).trans (by simp)
  · exact (inner_plane_plane J I z).trans (by simp)

theorem norm_planar_le (x : V) : ‖planar J x‖ ≤ ‖x‖ := by
  have h1 := inner_plane J (planar J x) x
  have h2 := real_inner_le_norm (J (planar J x)) x
  rw [J.norm_map] at h2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h1
  rw [h1] at h2
  rcases (norm_nonneg (planar J x)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg x
  · nlinarith

/-- The event `(t, x)` as a complex number, up to the factor `exp (I t)`. -/
noncomputable def boostFactor (τ t : ℝ) (x : V) : ℂ := 1 + τ * planar J x * exp (-(t * I))

/-- The image of the place, before it is divided by the norm. -/
noncomputable def boostVec (τ t : ℝ) (x : V) : V :=
  J (τ * exp (t * I) + planar J x) + √(1 - τ ^ 2) • (x - J (planar J x))

theorem exp_mul_boostFactor (τ t : ℝ) (x : V) :
    exp (t * I) * boostFactor J τ t x = exp (t * I) + τ * planar J x := by
  have : exp (t * I) * exp (-(t * I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [boostFactor]; linear_combination (τ * planar J x) * this

theorem boostFactor_re_pos {τ : ℝ} (hτ : |τ| < 1) (t : ℝ) {x : V} (hx : ‖x‖ = 1) : 0 < (boostFactor J τ t x).re := by
  have h1 : ‖(τ : ℂ) * planar J x * exp (-(t * I))‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -((t : ℂ) * I) = ((-t : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    have := norm_planar_le J x
    rw [hx] at this
    calc |τ| * ‖planar J x‖ ≤ |τ| * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
  rw [boostFactor, Complex.add_re, Complex.one_re]
  linarith

/-- The form is preserved, up to a factor. -/
theorem inner_boostVec {τ : ℝ} (hτ : |τ| < 1) (t s : ℝ) (x y : V) :
    inner ℝ (boostVec J τ t x) (boostVec J τ s y) -
      ((exp (t * I) + τ * planar J x) * conj (exp (s * I) + τ * planar J y)).re =
        (1 - τ ^ 2) * (inner ℝ x y - Real.cos (s - t)) := by
  have h1 : √(1 - τ ^ 2) * √(1 - τ ^ 2) = 1 - τ ^ 2 := Real.mul_self_sqrt (by
    have := (sq_lt_one_iff_abs_lt_one τ).2 hτ; linarith)
  have e1 := fun z x => inner_plane J z x
  have e2 : ∀ z (x : V), inner ℝ x (J z) = (z * conj (planar J x)).re := fun z x => by rw [real_inner_comm, inner_plane]
  have h2 : (exp (t * I) * conj (exp (s * I))).re = Real.cos (s - t) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show (t : ℂ) * I + s * -I = ((t - s : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
      ← Real.cos_neg]
    congr 1; ring
  rw [← h2]
  simp only [boostVec, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  simp only [e1, e2, planar_plane]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (inner ℝ x y - ((planar J x).re * (planar J y).re + (planar J x).im * (planar J y).im)) * h1

theorem norm_boostVec {τ : ℝ} (hτ : |τ| < 1) (t : ℝ) {x : V} (hx : ‖x‖ = 1) :
    ‖boostVec J τ t x‖ = ‖boostFactor J τ t x‖ := by
  have h := inner_boostVec J hτ t t x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, sub_self, Real.cos_zero, ← exp_mul_boostFactor,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

theorem boostFactor_ne_zero {τ : ℝ} (hτ : |τ| < 1) (t : ℝ) {x : V} (hx : ‖x‖ = 1) :
    boostFactor J τ t x ≠ 0 := fun h => by
  have := boostFactor_re_pos J hτ t hx
  rw [h] at this; exact this.false

/-- The time of the image. -/
noncomputable def boostTime (τ t : ℝ) (x : V) : ℝ := t + arg (boostFactor J τ t x)

/-- The place of the image. -/
noncomputable def boostPlace {τ : ℝ} (hτ : |τ| < 1) (t : ℝ) (x : UnitSphere V) : UnitSphere V where
  val := ‖boostFactor J τ t x.val‖⁻¹ • boostVec J τ t x.val
  norm_eq := by
    rw [norm_smul, norm_inv, norm_norm, norm_boostVec J hτ t x.norm_eq,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (boostFactor_ne_zero J hτ t x.norm_eq))]

/-- The form in terms of times and distances. -/
theorem cos_boost_eq {τ : ℝ} (hτ : |τ| < 1) (t s : ℝ) (x y : UnitSphere V) :
    Real.cos (dist (boostPlace J hτ t x) (boostPlace J hτ s y)) -
      Real.cos (boostTime J τ s y.val - boostTime J τ t x.val) =
        (1 - τ ^ 2) / (‖boostFactor J τ t x.val‖ * ‖boostFactor J τ s y.val‖) *
          (Real.cos (dist x y) - Real.cos (s - t)) := by
  set a := boostFactor J τ t x.val with ha
  set b := boostFactor J τ s y.val with hb
  have ha0 := boostFactor_ne_zero J hτ t x.norm_eq
  have hb0 := boostFactor_ne_zero J hτ s y.norm_eq
  have h1 := inner_boostVec J hτ t s x.val y.val
  have ha1 : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hb1 : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have h2 : ∀ (t : ℝ) (a : ℂ), a ≠ 0 → exp (t * I) * a = ‖a‖ * exp ((t + arg a : ℝ) * I) := fun t a ha => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
    push_cast
    rw [add_mul, Complex.exp_add]; ring
  have h3 : ((exp (t * I) + τ * planar J x.val) * conj (exp (s * I) + τ * planar J y.val)).re =
      ‖a‖ * ‖b‖ * Real.cos (boostTime J τ s y.val - boostTime J τ t x.val) := by
    rw [← exp_mul_boostFactor, ← exp_mul_boostFactor, h2 t _ ha0, h2 s _ hb0, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [show ∀ p q r u : ℂ, p * q * (r * u) = p * r * (q * u) by intros; ring, ← Complex.exp_add,
      show ((t + arg a : ℝ) : ℂ) * I + ((s + arg b : ℝ) : ℂ) * -I =
        ((-(boostTime J τ s y.val - boostTime J τ t x.val) : ℝ) : ℂ) * I by simp only [boostTime]; push_cast; ring,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [UnitSphere.cos_dist, UnitSphere.cos_dist]
  rw [h3] at h1
  change inner ℝ (‖a‖⁻¹ • _) (‖b‖⁻¹ • _) - _ = _
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp
  linear_combination h1

theorem cos_boost {τ : ℝ} (hτ : |τ| < 1) (t s : ℝ) (x y : UnitSphere V) :
    ∃ c > 0, Real.cos (dist (boostPlace J hτ t x) (boostPlace J hτ s y)) -
      Real.cos (boostTime J τ s y.val - boostTime J τ t x.val) = c * (Real.cos (dist x y) - Real.cos (s - t)) := by
  have ha1 := norm_pos_iff.2 (boostFactor_ne_zero J hτ t x.norm_eq)
  have hb1 := norm_pos_iff.2 (boostFactor_ne_zero J hτ s y.norm_eq)
  have hτ2 : 0 < 1 - τ ^ 2 := by have := (sq_lt_one_iff_abs_lt_one τ).2 hτ; linarith
  exact ⟨_, by positivity, cos_boost_eq J hτ t s x y⟩

theorem continuous_boostVec (t : ℝ) (x : V) : Continuous fun τ : ℝ => boostVec J τ t x := by
  unfold boostVec
  exact (J.continuous.comp (by fun_prop)).add ((by fun_prop : Continuous fun τ : ℝ => √(1 - τ ^ 2)).smul
    continuous_const)

theorem continuous_boostFactor (t : ℝ) (x : V) : Continuous fun τ : ℝ => boostFactor J τ t x := by
  unfold boostFactor; fun_prop

theorem dist_boostPlace {τ : ℝ} (hτ : |τ| < 1) (t s : ℝ) (x y : UnitSphere V) :
    dist (boostPlace J hτ t x) (boostPlace J hτ s y) =
      InnerProductGeometry.angle (boostVec J τ t x.val) (boostVec J τ s y.val) := by
  have h1 := inv_pos.2 (norm_pos_iff.2 (boostFactor_ne_zero J hτ t x.norm_eq))
  have h2 := inv_pos.2 (norm_pos_iff.2 (boostFactor_ne_zero J hτ s y.norm_eq))
  exact (InnerProductGeometry.angle_smul_left_of_pos _ _ h1).trans
    (InnerProductGeometry.angle_smul_right_of_pos _ _ h2)

/-- The maps preserve the order and the incomparability of two events, except for some borderline cases. -/
theorem order_boost {τ : ℝ} (h0 : 0 ≤ τ) (hτ : |τ| < 1) {t s : ℝ} {x y : UnitSphere V}
    (hB : Real.cos (dist x y) ≠ Real.cos (s - t)) :
    (dist x y < s - t → dist (boostPlace J hτ t x) (boostPlace J hτ s y) <
      boostTime J τ s y.val - boostTime J τ t x.val) ∧
    (|s - t| < dist x y → |boostTime J τ s y.val - boostTime J τ t x.val| <
      dist (boostPlace J hτ t x) (boostPlace J hτ s y)) := by
  let D (σ : ℝ) := InnerProductGeometry.angle (boostVec J σ t x.val) (boostVec J σ s y.val)
  let T (σ : ℝ) := boostTime J σ s y.val - boostTime J σ t x.val
  have hσ : ∀ σ ∈ Icc 0 τ, |σ| < 1 := fun σ h => by
    rw [abs_of_nonneg h.1]; exact h.2.trans_lt ((le_abs_self τ).trans_lt hτ)
  have hne : ∀ σ ∈ Icc 0 τ, ∀ (t : ℝ) (x : UnitSphere V), boostVec J σ t x.val ≠ 0 := fun σ h t x => by
    rw [← norm_ne_zero_iff, norm_boostVec J (hσ σ h) t x.norm_eq, norm_ne_zero_iff]
    exact boostFactor_ne_zero J (hσ σ h) t x.norm_eq
  have hD : ContinuousOn D (Icc 0 τ) := fun σ h => by
    exact (ContinuousAt.comp (g := fun z : V × V => InnerProductGeometry.angle z.1 z.2)
      (f := fun σ : ℝ => (boostVec J σ t x.val, boostVec J σ s y.val))
      (InnerProductGeometry.continuousAt_angle (hne σ h t x) (hne σ h s y))
      ((continuous_boostVec J t x.val).prodMk (continuous_boostVec J s y.val)).continuousAt).continuousWithinAt
  have hT1 : ∀ (t : ℝ) (x : UnitSphere V), ContinuousOn (fun σ => boostTime J σ t x.val) (Icc 0 τ) := fun t x σ h => by
    refine (continuousAt_const.add (ContinuousAt.comp (g := arg) (f := fun σ : ℝ => boostFactor J σ t x.val)
      (Complex.continuousAt_arg ?_) (continuous_boostFactor J t x.val).continuousAt)).continuousWithinAt
    exact Complex.mem_slitPlane_iff.2 (.inl (boostFactor_re_pos J (hσ σ h) t x.norm_eq))
  have hT : ContinuousOn T (Icc 0 τ) := (hT1 s y).sub (hT1 t x)
  have hc : ∀ σ ∈ Icc 0 τ, Real.cos (D σ) ≠ Real.cos (T σ) := fun σ h h' => by
    obtain ⟨c, hc, e⟩ := cos_boost J (hσ σ h) t s x y
    rw [dist_boostPlace] at e
    rw [show Real.cos (InnerProductGeometry.angle _ _) = _ from h', sub_self] at e
    exact hB (sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left hc.ne'))
  have hf : ∀ x : UnitSphere V, ∀ t, boostFactor J 0 t x.val = 1 := fun x t => by simp [boostFactor]
  have hv : ∀ x : UnitSphere V, ∀ t, boostVec J 0 t x.val = x.val := fun x t => by simp [boostVec]
  have hD0 : D 0 = dist x y := by simp only [D, hv]; rfl
  have hT0 : T 0 = s - t := by simp [T, boostTime, hf]
  have sign : ∀ F : ℝ → ℝ, ContinuousOn F (Icc 0 τ) → (∀ σ ∈ Icc 0 τ, F σ ≠ 0) → 0 < F 0 → 0 < F τ :=
    fun F hF h h1 => by
      by_contra! h2
      obtain ⟨σ, h3, h4⟩ := intermediate_value_Icc' h0 hF ⟨h2, h1.le⟩
      exact h σ h3 h4
  have m1 : ∀ σ ∈ Icc 0 τ, T σ - D σ ≠ 0 := fun σ h h' => hc σ h (by rw [sub_eq_zero.1 h'])
  have m2 : ∀ σ ∈ Icc 0 τ, T σ + D σ ≠ 0 := fun σ h h' => hc σ h (by
    rw [show T σ = -D σ by linarith, Real.cos_neg])
  rw [dist_boostPlace]
  change (_ → D τ < T τ) ∧ (_ → |T τ| < D τ)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := sign (fun σ => T σ - D σ) (hT.sub hD) m1 (by simp only [hD0, hT0]; linarith)
    linarith
  · have h1 := sign (fun σ => D σ - T σ) (hD.sub hT) (fun σ h h' => m1 σ h (by linarith))
      (by simp only [hD0, hT0]; linarith [(abs_lt.1 h).2])
    have h2 := sign (fun σ => T σ + D σ) (hT.add hD) m2 (by simp only [hD0, hT0]; linarith [(abs_lt.1 h).1])
    exact abs_lt.2 ⟨by linarith, by linarith⟩

section Generic

/-- A combination of the sine and the cosine that is constant close to a point is trivial. -/
theorem trig_eq_zero {A B C u₀ : ℝ} (h : ∀ᶠ u in 𝓝 u₀, A * Real.cos u + B * Real.sin u + C = 0) : A = 0 ∧ B = 0 := by
  have d1 : ∀ u : ℝ, HasDerivAt (fun u => A * Real.cos u + B * Real.sin u + C)
      (A * -Real.sin u + B * Real.cos u) u := fun u =>
    (((Real.hasDerivAt_cos u).const_mul A).add ((Real.hasDerivAt_sin u).const_mul B)).add_const C
  have d2 : ∀ u : ℝ, HasDerivAt (fun u => A * -Real.sin u + B * Real.cos u)
      (A * -Real.cos u + B * -Real.sin u) u := fun u =>
    ((Real.hasDerivAt_sin u).neg.const_mul A).add ((Real.hasDerivAt_cos u).const_mul B)
  have z : ∀ {f g : ℝ → ℝ}, (∀ u, HasDerivAt f (g u) u) → (∀ᶠ u in 𝓝 u₀, f u = 0) → ∀ᶠ u in 𝓝 u₀, g u = 0 :=
    fun hf h => h.eventually_nhds.mono fun u hu =>
      (hf u).unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hu)
  have h1 := z d1 h
  have e1 := h1.self_of_nhds
  have e2 := (z d2 h1).self_of_nhds
  have e3 := Real.sin_sq_add_cos_sq u₀
  constructor
  · linear_combination -Real.cos u₀ * e2 - Real.sin u₀ * e1 - A * e3
  · linear_combination -Real.sin u₀ * e2 + Real.cos u₀ * e1 - B * e3

variable {E : Type} [DecidableEq E]

theorem dense_of_update {S T : Set (E → ℝ)} (hT : Dense T) (i : E)
    (h : ∀ t ∈ T, ∃ᶠ u in 𝓝 (t i), Function.update t i u ∈ S) : Dense S := by
  refine dense_iff_inter_open.2 fun O hO hne => ?_
  obtain ⟨t, htO, htT⟩ := hT.inter_open_nonempty O hO hne
  have h1 : Continuous fun u : ℝ => Function.update t i u := continuous_const.update i continuous_id
  have h2 : ∀ᶠ u in 𝓝 (t i), Function.update t i u ∈ O :=
    h1.continuousAt.eventually_mem (by simpa using hO.mem_nhds htO)
  obtain ⟨u, h3, h4⟩ := ((h t htT).and_eventually h2).exists
  exact ⟨_, h4, h3⟩

/-- The limit of the places, up to a positive factor. -/
noncomputable def limitPoint (t : ℝ) (x : V) : ℂ := exp (t * I) + planar J x

theorem limitPoint_re (t : ℝ) (x : V) : (limitPoint J t x).re = Real.cos t + (planar J x).re := by
  rw [limitPoint, Complex.add_re, Complex.exp_ofReal_mul_I_re]

theorem limitPoint_im (t : ℝ) (x : V) : (limitPoint J t x).im = Real.sin t + (planar J x).im := by
  rw [limitPoint, Complex.add_im, Complex.exp_ofReal_mul_I_im]

theorem continuous_limitPoint (x : V) : Continuous fun t => limitPoint J t x := by
  unfold limitPoint; fun_prop

theorem dense_limitPoint_ne (x : E → V) (i : E) : Dense {t : E → ℝ | limitPoint J (t i) (x i) ≠ 0} := by
  refine dense_of_update dense_univ i fun t _ h => ?_
  have h1 : ∀ᶠ u in 𝓝 (t i), (1 : ℝ) * Real.cos u + 0 * Real.sin u + (planar J (x i)).re = 0 := h.mono fun u hu => by
    simp only [mem_ofPred_eq, Function.update_self, not_not] at hu
    rw [one_mul, zero_mul, add_zero, ← limitPoint_re, hu, Complex.zero_re]
  exact one_ne_zero (trig_eq_zero h1).1

theorem dense_limitPoint_cross (x : E → V) {i j : E} (hij : i ≠ j) :
    Dense {t : E → ℝ | (limitPoint J (t i) (x i) * conj (limitPoint J (t j) (x j))).im ≠ 0} := by
  refine dense_of_update (dense_limitPoint_ne J x j) i fun t ht h => ht ?_
  set w := limitPoint J (t j) (x j) with hw
  have h1 : ∀ᶠ u in 𝓝 (t i), -w.im * Real.cos u + w.re * Real.sin u +
      ((planar J (x i)).im * w.re - (planar J (x i)).re * w.im) = 0 := h.mono fun u hu => by
    simp only [mem_ofPred_eq, Function.update_self, Function.update_of_ne hij.symm, not_not] at hu
    rw [← hw, Complex.mul_im, limitPoint_re, limitPoint_im, Complex.conj_re, Complex.conj_im] at hu
    linear_combination hu
  obtain ⟨h2, h3⟩ := trig_eq_zero h1
  exact Complex.ext h3 (neg_eq_zero.1 h2)

theorem dense_cos_ne (c : ℝ) {i j : E} (hij : i ≠ j) : Dense {t : E → ℝ | c ≠ Real.cos (t j - t i)} := by
  refine dense_of_update dense_univ i fun t _ h => ?_
  have h1 : ∀ᶠ u in 𝓝 (t i), Real.cos (t j) * Real.cos u + Real.sin (t j) * Real.sin u + -c = 0 := h.mono fun u hu => by
    simp only [mem_ofPred_eq, Function.update_self, Function.update_of_ne hij.symm, not_not] at hu
    rw [← Real.cos_sub, ← hu]; ring
  obtain ⟨h2, h3⟩ := trig_eq_zero h1
  have := Real.sin_sq_add_cos_sq (t j)
  rw [h2, h3] at this
  norm_num at this

end Generic

theorem sin_angle_pos {z w : ℂ} (h : (z * conj w).im ≠ 0) : 0 < Real.sin (InnerProductGeometry.angle (J z) (J w)) := by
  refine (InnerProductGeometry.sin_angle_nonneg _ _).lt_of_ne' fun h0 => h ?_
  have h1 := InnerProductGeometry.sin_angle_mul_norm_mul_norm (J z) (J w)
  rw [h0, zero_mul, inner_plane_plane, inner_plane_plane, inner_plane_plane] at h1
  have h2 : (z * conj z).re * (w * conj w).re - (z * conj w).re * (z * conj w).re = (z * conj w).im ^ 2 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [h2, Real.sqrt_sq_eq_abs] at h1
  exact abs_eq_zero.1 h1.symm

/-- The distance of a vector from the plane `J`. -/
noncomputable def transverse (x : V) : ℝ := ‖x - J (planar J x)‖

theorem continuous_transverse : Continuous (transverse J) := by
  have h : Continuous (planar J) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : V => (inner ℝ (J 1) x, inner ℝ (J I) x)) (by fun_prop)
  exact (continuous_id.sub (J.continuous.comp h)).norm

theorem transverse_plane (z : ℂ) : transverse J (J z) = 0 := by rw [transverse, planar_plane, sub_self, norm_zero]

theorem abs_inner_le_transverse {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ N (J z) = 0) (x : V) :
    |inner ℝ N x| ≤ transverse J x := by
  have h1 := abs_real_inner_le_norm N (x - J (planar J x))
  rwa [inner_sub_right, h, sub_zero, hN, one_mul] at h1

/-- The distance of the image of a place from the plane. -/
theorem transverse_boostPlace {τ : ℝ} (hτ : |τ| < 1) (t : ℝ) (x : UnitSphere V) :
    transverse J (boostPlace J hτ t x).val =
      √(1 - τ ^ 2) * (‖boostFactor J τ t x.val‖⁻¹ * transverse J x.val) := by
  have hadd : ∀ u v : V, planar J (u + v) = planar J u + planar J v := fun u v => by
    apply Complex.ext <;> simp [planar, inner_add_right]
  have hsub : ∀ u v : V, planar J (u - v) = planar J u - planar J v := fun u v => by
    apply Complex.ext <;> simp [planar, inner_sub_right]
  have hsmul : ∀ (c : ℝ) (v : V), planar J (c • v) = c • planar J v := fun c v => by
    apply Complex.ext <;> simp [planar, real_inner_smul_right]
  have h1 : (boostPlace J hτ t x).val - J (planar J (boostPlace J hτ t x).val) =
      ‖boostFactor J τ t x.val‖⁻¹ • √(1 - τ ^ 2) • (x.val - J (planar J x.val)) := by
    change ‖boostFactor J τ t x.val‖⁻¹ • boostVec J τ t x.val - J (planar J (_ • _)) = _
    rw [hsmul, J.map_smul, ← smul_sub, boostVec, hadd, hsmul, hsub, planar_plane, planar_plane, sub_self, smul_zero,
      add_zero, add_sub_cancel_left]
  rw [transverse, h1, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), transverse]
  ring

/-- Lemma 11.1 of the geometry paper, in terms of limits. A finite order that occurs over the round sphere occurs with
all places as close as we want to a great circle, in comparison with the sines of the distances between them. The fourth
powers of the distances to the circle are small in comparison with the margins. -/
theorem exists_concentrated {E : Type} [Finite E] {r : E → E → Prop} (h : OccursOver (UnitSphere V) r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : E → ℝ) (x : E → UnitSphere V), (∀ e f, r e f → e ≠ f → dist (x e) (x f) < t f - t e) ∧
      (∀ e f, e ≠ f → ¬ r e f → ¬ r f e → |t f - t e| < dist (x e) (x f)) ∧
      ∀ e f, e ≠ f → 0 < Real.sin (dist (x e) (x f)) ∧
        transverse J (x e).val + transverse J (x f).val < ε * Real.sin (dist (x e) (x f)) ∧
        (transverse J (x e).val + transverse J (x f).val) ^ 4 < ε * Real.sin (dist (x e) (x f)) ^ 4 *
          |Real.cos (dist (x e) (x f)) - Real.cos (t f - t e)| := by
  classical
  obtain ⟨t₀, x, h1, h2⟩ := h
  -- times in general position
  obtain ⟨t, ⟨g1, g2⟩, g3, g4, g5⟩ : ∃ t : E → ℝ, ((∀ e f, r e f → dist (x e) (x f) < t f - t e) ∧
      ∀ e f, e ≠ f → ¬ r e f → ¬ r f e → |t f - t e| < dist (x e) (x f)) ∧
      (∀ i, limitPoint J (t i) (x i).val ≠ 0) ∧
      (∀ p : {p : E × E // p.1 ≠ p.2},
        (limitPoint J (t p.1.1) (x p.1.1).val * conj (limitPoint J (t p.1.2) (x p.1.2).val)).im ≠ 0) ∧
      ∀ p : {p : E × E // p.1 ≠ p.2}, Real.cos (dist (x p.1.1) (x p.1.2)) ≠ Real.cos (t p.1.2 - t p.1.1) := by
    have hc : ∀ i, Continuous fun t : E → ℝ => limitPoint J (t i) (x i).val := fun i =>
      (continuous_limitPoint J _).comp (continuous_apply i)
    have o1 : ∀ i, IsOpen {t : E → ℝ | limitPoint J (t i) (x i).val ≠ 0} := fun i =>
      isOpen_ne_fun (hc i) continuous_const
    have o2 : ∀ p : {p : E × E // p.1 ≠ p.2}, IsOpen {t : E → ℝ |
        (limitPoint J (t p.1.1) (x p.1.1).val * conj (limitPoint J (t p.1.2) (x p.1.2).val)).im ≠ 0} := fun p =>
      isOpen_ne_fun (Complex.continuous_im.comp ((hc _).mul (Complex.continuous_conj.comp (hc _)))) continuous_const
    have o3 : ∀ p : {p : E × E // p.1 ≠ p.2}, IsOpen {t : E → ℝ |
        Real.cos (dist (x p.1.1) (x p.1.2)) ≠ Real.cos (t p.1.2 - t p.1.1)} := fun p =>
      isOpen_ne_fun continuous_const (by fun_prop)
    have d1 := dense_iInter_of_isOpen o1 fun i => dense_limitPoint_ne J (fun i => (x i).val) i
    have d2 := dense_iInter_of_isOpen o2 fun p => dense_limitPoint_cross J (fun i => (x i).val) p.2
    have d3 := dense_iInter_of_isOpen o3 fun p => dense_cos_ne _ p.2
    have d := (d1.inter_of_isOpen_left d2 (isOpen_iInter_of_finite o1)).inter_of_isOpen_right d3
      (isOpen_iInter_of_finite o3)
    have ev : ∀ᶠ t in 𝓝 t₀, (∀ e f, r e f → dist (x e) (x f) < t f - t e) ∧
        ∀ e f, e ≠ f → ¬ r e f → ¬ r f e → |t f - t e| < dist (x e) (x f) := by
      simp only [Filter.eventually_and, Filter.eventually_all]
      exact ⟨fun e f h => (isOpen_lt continuous_const (by fun_prop)).mem_nhds (h1 e f h),
        fun e f h h' h'' => (isOpen_lt (by fun_prop) continuous_const).mem_nhds (h2 e f h h' h'')⟩
    obtain ⟨t, ⟨⟨ht1, ht2⟩, ht3⟩, ht⟩ := d.inter_nhds_nonempty ev
    exact ⟨t, ht, fun i => mem_iInter.1 ht1 i, fun p => mem_iInter.1 ht2 p, fun p => mem_iInter.1 ht3 p⟩
  -- the limit
  have v1 : ∀ i, boostVec J 1 (t i) (x i).val = J (limitPoint J (t i) (x i).val) := fun i => by
    simp [boostVec, limitPoint]
  have f1 : ∀ i, boostFactor J 1 (t i) (x i).val ≠ 0 := fun i h => g3 i (by
    have := exp_mul_boostFactor J 1 (t i) (x i).val
    rw [h, mul_zero, Complex.ofReal_one, one_mul] at this
    exact this.symm)
  let S (p : {p : E × E // p.1 ≠ p.2}) (τ : ℝ) : ℝ := Real.sin (InnerProductGeometry.angle
    (boostVec J τ (t p.1.1) (x p.1.1).val) (boostVec J τ (t p.1.2) (x p.1.2).val))
  let N (i : E) (τ : ℝ) : ℝ := ‖boostFactor J τ (t i) (x i).val‖⁻¹ * transverse J (x i).val
  let B (p : {p : E × E // p.1 ≠ p.2}) : ℝ := |Real.cos (dist (x p.1.1) (x p.1.2)) - Real.cos (t p.1.2 - t p.1.1)|
  have ev : ∀ p : {p : E × E // p.1 ≠ p.2}, ∀ᶠ τ in 𝓝 (1 : ℝ), ((1 - τ ^ 2) * (N p.1.1 τ + N p.1.2 τ) ^ 4 <
      ε * S p τ ^ 4 * (‖boostFactor J τ (t p.1.1) (x p.1.1).val‖⁻¹ *
        ‖boostFactor J τ (t p.1.2) (x p.1.2).val‖⁻¹ * B p)) ∧
      0 < Real.sin (InnerProductGeometry.angle (boostVec J τ (t p.1.1) (x p.1.1).val)
        (boostVec J τ (t p.1.2) (x p.1.2).val)) ∧
      transverse J (‖boostFactor J τ (t p.1.1) (x p.1.1).val‖⁻¹ • boostVec J τ (t p.1.1) (x p.1.1).val) +
        transverse J (‖boostFactor J τ (t p.1.2) (x p.1.2).val‖⁻¹ • boostVec J τ (t p.1.2) (x p.1.2).val) <
        ε * Real.sin (InnerProductGeometry.angle (boostVec J τ (t p.1.1) (x p.1.1).val)
        (boostVec J τ (t p.1.2) (x p.1.2).val)) := by
    intro p
    have n1 : ∀ i, boostVec J 1 (t i) (x i).val ≠ 0 := fun i h => g3 i (J.injective (by rw [← v1, h, map_zero]))
    have c1 : ContinuousAt (fun τ : ℝ => Real.sin (InnerProductGeometry.angle (boostVec J τ (t p.1.1) (x p.1.1).val)
        (boostVec J τ (t p.1.2) (x p.1.2).val))) 1 :=
      Real.continuous_sin.continuousAt.comp (ContinuousAt.comp
        (g := fun z : V × V => InnerProductGeometry.angle z.1 z.2)
        (f := fun τ : ℝ => (boostVec J τ (t p.1.1) (x p.1.1).val, boostVec J τ (t p.1.2) (x p.1.2).val))
        (InnerProductGeometry.continuousAt_angle (n1 _) (n1 _))
        ((continuous_boostVec J _ _).prodMk (continuous_boostVec J _ _)).continuousAt)
    have s1 := sin_angle_pos J (g4 p)
    rw [← v1, ← v1] at s1
    have c2 : ∀ i, ContinuousAt (fun τ : ℝ =>
        transverse J (‖boostFactor J τ (t i) (x i).val‖⁻¹ • boostVec J τ (t i) (x i).val)) 1 := fun i =>
      (continuous_transverse J).continuousAt.comp (((continuous_boostFactor J _ _).continuousAt.norm.inv₀
        (norm_ne_zero_iff.2 (f1 i))).smul (continuous_boostVec J _ _).continuousAt)
    have cf : ∀ i, ContinuousAt (fun τ : ℝ => ‖boostFactor J τ (t i) (x i).val‖⁻¹) 1 := fun i =>
      (continuous_boostFactor J _ _).continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (f1 i))
    have hf0 : ∀ i, 0 < ‖boostFactor J 1 (t i) (x i).val‖⁻¹ := fun i => inv_pos.2 (norm_pos_iff.2 (f1 i))
    have hB : 0 < B p := abs_pos.2 (sub_ne_zero.2 (g5 p))
    refine Eventually.and ?_ ((c1.eventually (lt_mem_nhds s1)).and ?_)
    · have cN : ∀ i, ContinuousAt (N i) 1 := fun i => (cf i).mul continuousAt_const
      have k1 : ContinuousAt (fun τ : ℝ => (1 - τ ^ 2) * (N p.1.1 τ + N p.1.2 τ) ^ 4) 1 :=
        (by fun_prop : Continuous fun τ : ℝ => 1 - τ ^ 2).continuousAt.mul (((cN _).add (cN _)).pow 4)
      have k2 : ContinuousAt (fun τ : ℝ => ε * S p τ ^ 4 * (‖boostFactor J τ (t p.1.1) (x p.1.1).val‖⁻¹ *
          ‖boostFactor J τ (t p.1.2) (x p.1.2).val‖⁻¹ * B p)) 1 :=
        (continuousAt_const.mul (c1.pow 4)).mul (((cf _).mul (cf _)).mul continuousAt_const)
      refine k1.eventually_lt k2 ?_
      have h1 := hf0 p.1.1
      have h2 := hf0 p.1.2
      have h3 : 0 < S p 1 := s1
      simp only [one_pow, sub_self, zero_mul]
      positivity
    refine
      ((c2 p.1.1).add (c2 p.1.2)).eventually_lt (continuousAt_const.mul c1) ?_
    simp only [Pi.add_apply, v1, ← J.map_smul, transverse_plane, add_zero]
    rw [← v1, ← v1]; positivity
  have e1 := (eventually_all.2 ev).filter_mono (nhdsWithin_le_nhds (s := Iio 1))
  have e2 : ∀ᶠ τ in 𝓝[<] (1 : ℝ), τ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨τ, h3, h4⟩ := (e2.and e1).exists
  have hτ : |τ| < 1 := by rw [abs_of_pos h3.1]; exact h3.2
  refine ⟨fun e => boostTime J τ (t e) (x e).val, fun e => boostPlace J hτ (t e) (x e), fun e f h hef => ?_,
    fun e f h h' h'' => ?_, fun e f hef => ?_⟩
  · exact (order_boost J h3.1.le hτ (g5 ⟨(e, f), hef⟩)).1 (g1 e f h)
  · exact (order_boost J h3.1.le hτ (g5 ⟨(e, f), h⟩)).2 (g2 e f h h' h'')
  · obtain ⟨k1, k2, k3⟩ := h4 ⟨(e, f), hef⟩
    have hw : 0 < 1 - τ ^ 2 := by have := (sq_lt_one_iff_abs_lt_one τ).2 hτ; linarith
    rw [cos_boost_eq, dist_boostPlace]
    refine ⟨k2, k3, ?_⟩
    rw [transverse_boostPlace, transverse_boostPlace, ← mul_add, mul_pow,
      show √(1 - τ ^ 2) ^ 4 = (1 - τ ^ 2) * (1 - τ ^ 2) by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hw.le, sq], mul_assoc, abs_mul, abs_of_pos (by
          have := norm_pos_iff.2 (boostFactor_ne_zero J hτ (t e) (x e).norm_eq)
          have := norm_pos_iff.2 (boostFactor_ne_zero J hτ (t f) (x f).norm_eq)
          positivity)]
    refine (mul_lt_mul_of_pos_left k1 hw).trans_eq ?_
    simp only [S, B]
    rw [div_eq_mul_inv, mul_inv]; ring

end PhysicalMemory
