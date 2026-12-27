module

public import PhysicalMemory.Geometry.Christoffel
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A check of the definition of the curvature

The metric `(1 - (k / 2) |x|²) ⟨v, w⟩` has the curvature `k` at the origin. For `k = 1` this is the metric of the round
sphere up to second order, in stereographic coordinates.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The metric of the example. -/
noncomputable def roundMetric (k : ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := (1 - k / 2 * ‖x‖ ^ 2) • innerSL ℝ

omit [FiniteDimensional ℝ E] in
theorem fderiv_roundMetric (k : ℝ) (x u v w : E) :
    fderiv ℝ (roundMetric k) x u v w = -(k * inner ℝ x u * inner ℝ v w) := by
  have h1 : HasFDerivAt (fun x : E => 1 - k / 2 * ‖x‖ ^ 2) (-((k / 2) • (2 • innerSL ℝ x))) x :=
    (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (k / 2)).const_sub 1)
  have h2 := h1.smul_const (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  have h3 : HasFDerivAt (roundMetric k) _ x := h2
  have e : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v w = inner ℝ v w := rfl
  rw [h3.fderiv]
  simp [e]
  exact .inl (by ring)

/-- The curvature of the example. -/
theorem curvatureAt_roundMetric (k : ℝ) : CurvatureAt (roundMetric k) (0 : E) k := by
  have hc : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let U : Set E := {x | 0 < 1 - k / 2 * ‖x‖ ^ 2}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have h0 : (0 : E) ∈ U := by simp [U]
  have hg : ContDiffOn ℝ ∞ (roundMetric k : E → E →L[ℝ] E →L[ℝ] ℝ) U :=
    ((contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).smul contDiff_const).contDiffOn
  have hp : ∀ x ∈ U, ∀ v : E, v ≠ 0 → 0 < roundMetric k x v v := fun x hx v hv => by
    have h1 : 0 < inner ℝ v v := real_inner_self_pos.2 hv
    exact mul_pos hx h1
  have hΓ : ∀ x ∈ U, ∀ v w z : E, (1 - k / 2 * ‖x‖ ^ 2) * inner ℝ (christoffel (roundMetric k) x v w) z =
      -(k / 2 * (inner ℝ x v * inner ℝ w z + inner ℝ x w * inner ℝ v z - inner ℝ x z * inner ℝ v w)) :=
    fun x hx v w z => by
      have := apply_christoffel (hp x hx) v w z
      rw [fderiv_roundMetric, fderiv_roundMetric, fderiv_roundMetric] at this
      refine (show _ = roundMetric k x (christoffel (roundMetric k) x v w) z from rfl).trans (this.trans ?_)
      ring
  have hΓ0 : ∀ v w : E, christoffel (roundMetric k) 0 v w = 0 := fun v w => by
    refine ext_inner_right ℝ fun z => ?_
    have := hΓ 0 h0 v w z
    simpa using this
  have hd := ((contDiffOn_christoffel hU hg hp).contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)
  have hdΓ : ∀ u v w z : E, inner ℝ (fderiv ℝ (christoffel (roundMetric k)) 0 u v w) z =
      -(k / 2 * (inner ℝ u v * inner ℝ w z + inner ℝ u w * inner ℝ v z - inner ℝ u z * inner ℝ v w)) :=
    fun u v w z => by
      have h1 : HasFDerivAt (fun x : E => 1 - k / 2 * ‖x‖ ^ 2) (-((k / 2) • (2 • innerSL ℝ (0 : E)))) 0 :=
        (((hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.const_mul (k / 2)).const_sub 1)
      have h2 := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : E))).clm_apply
        (hasFDerivAt_const w (0 : E)))
      have h3 := h1.mul (((innerSL ℝ z).hasFDerivAt).comp (0 : E) h2)
      have h4 : HasFDerivAt (fun x : E => -(k / 2 * (innerSL ℝ v x * inner ℝ w z + innerSL ℝ w x * inner ℝ v z -
          innerSL ℝ z x * inner ℝ v w))) _ 0 :=
        (((((innerSL ℝ v).hasFDerivAt.mul_const (inner ℝ w z)).add
          ((innerSL ℝ w).hasFDerivAt.mul_const (inner ℝ v z))).sub
          ((innerSL ℝ z).hasFDerivAt.mul_const (inner ℝ v w))).const_mul (k / 2)).neg
      have h5 := h3.unique (h4.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds h0] with x hx
        have := hΓ x hx v w z
        simp only [innerSL_apply_apply, Function.comp_apply, Pi.mul_apply]
        rw [real_inner_comm, this, real_inner_comm x v, real_inner_comm x w, real_inner_comm x z]))
      have h6 := congrArg (fun T : E →L[ℝ] ℝ => T u) h5
      simp [hΓ0] at h6
      rw [real_inner_comm, h6, real_inner_comm u v, real_inner_comm u w, real_inner_comm u z]
      ring
  intro ζ ξ η
  refine ext_inner_right ℝ fun z => ?_
  simp only [curv, inner_add_left, inner_sub_left, hdΓ, hΓ0, inner_zero_left, inner_smul_left]
  have e : ∀ a b : E, roundMetric k 0 a b = inner ℝ a b := fun a b => by
    have k1 : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a b = inner ℝ a b := rfl
    simp [roundMetric, k1]
  simp only [e]
  rw [real_inner_comm ζ ξ]
  simp
  ring

end PhysicalMemory
