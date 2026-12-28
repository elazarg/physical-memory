module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hyperbolic squares near the origin

For a square with vertices at distance t from its centre, divide the
side by √2 R and write x = t/R. The resulting function f has derivative
1 at the origin. Rationalizing f′ − 1 reveals the cubic correction to f
and gives a global comparison with the Euclidean cutoff.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Filter Topology

private noncomputable def f (x : ℝ) := √2 * arsinh (sinh x / √2)

private noncomputable def b (x : ℝ) := √(1 + (sinh x / √2)^2)

private theorem f_zero : f 0 = 0 := by simp [f]

private theorem f_deriv (x : ℝ) : HasDerivAt f (cosh x / b x) x := by
  have h := (((hasDerivAt_sinh x).div_const (√2)).arsinh).const_mul (√2)
  rw [smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ (by positivity : (√2 : ℝ) ≠ 0),
    inv_mul_eq_div] at h
  exact h

private theorem excess_deriv (x : ℝ) : HasDerivAt (fun t => f t - t)
    (sinh x ^ 2 / (2*b x*(cosh x + b x))) x := by
  have hb : 0 < b x := by unfold b; positivity
  have h : b x ^ 2 = 1 + sinh x ^ 2 / 2 := by
    unfold b
    rw [sq_sqrt (by positivity), div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have e : cosh x / b x - 1 = sinh x ^ 2 / (2*b x*(cosh x + b x)) := by
    have hp := cosh_pos x
    field_simp
    linarith only [cosh_sq' x, h]
  rw [← e]
  exact (f_deriv x).sub (hasDerivAt_id' x)

private theorem excess_limit :
    Tendsto (fun x => (f x - x) / x^3) (𝓝[>] 0) (𝓝 (1/12)) := by
  have den (x : ℝ) : HasDerivAt (fun x : ℝ => x^3) (3*x^2) x := by
    simpa using hasDerivAt_pow 3 x
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall excess_deriv)
    (Eventually.of_forall den) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt ht))
  · simpa [f_zero] using (excess_deriv 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · simpa using (den 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · have hx : Tendsto (fun x : ℝ => sinh x / x) (𝓝[>] 0) (𝓝 1) := by
      simpa [smul_eq_mul, inv_mul_eq_div] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
    have hb : Continuous (fun x => 6*b x*(cosh x + b x)) := by unfold b; fun_prop
    have h₀ : Tendsto (fun x => 6*b x*(cosh x + b x)) (𝓝[>] 0) (𝓝 12) := by
      convert (hb.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))) using 2
      norm_num [b]
    have h := (hx.pow 2).div h₀ (by norm_num)
    rw [one_pow] at h
    refine h.congr fun x => ?_
    rw [Pi.div_apply, div_pow, div_div, div_div]
    ring

/-- The fourth-order term of the squared side is −K/3 for K = −1/R². -/
theorem hyperbolic_side_limit (R : ℝ) (hR : 0 < R) :
    Tendsto (fun t : ℝ => ((2*R*arsinh (sinh (t/R) / √2))^2 - 2*t^2) / t^4)
      (𝓝[>] 0) (𝓝 (- (-(1/R^2))/3)) := by
  have hx : Tendsto (fun t : ℝ => t/R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.div_const R
    · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hR
  have hf : Tendsto (fun x : ℝ => f x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, inv_mul_eq_div, b, f_zero] using (f_deriv 0).tendsto_slope_zero_right
  have h := ((excess_limit.mul (hf.add_const 1)).comp hx).const_mul (2/R^2)
  rw [show 2/R^2 * (1/12*(1+1)) = - (-(1/R^2))/3 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp_apply, f]
  field_simp
  ring_nf
  norm_num [sq_sqrt]
  ring

/-- At every nonnegative diameter the hyperbolic cutoff lies between
zero and the Euclidean cutoff. -/
theorem hyperbolic_cutoff_bounds {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D) :
    0 ≤ 2*D - 4*R*arsinh (sinh (D/(2*R))/√2) ∧
    2*D - 4*R*arsinh (sinh (D/(2*R))/√2) ≤ (2 - √2)*D := by
  let x := D/(2*R)
  have hx : 0 ≤ x := by unfold x; positivity
  have hxD : 2*R*x = D := mul_div_cancel₀ _ (by positivity)
  have h₁ : arsinh (sinh x/√2) ≤ x := by
    rw [← sinh_le_sinh, sinh_arsinh]
    exact div_le_self (sinh_nonneg_iff.mpr hx) ((le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
  have hm : Monotone (fun t => f t - t) :=
    monotone_of_hasDerivAt_nonneg excess_deriv fun t => by
      change 0 ≤ sinh t ^ 2 / (2*b t*(cosh t + b t))
      unfold b
      positivity
  have h₂ : x ≤ f x := by linarith only [hm hx, f_zero]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ √(2:ℝ) * (2*R) by positivity)
  unfold f at h₃
  rw [mul_mul_mul_comm, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_assoc, hxD] at h₃
  change 0 ≤ 2*D - 4*R*arsinh (sinh x/√2) ∧ 2*D - 4*R*arsinh (sinh x/√2) ≤ (2 - √2)*D
  constructor
  · linarith only [hxD, mul_le_mul_of_nonneg_left h₁ hR.le]
  · linarith only [h₃]

end PhysicalMemory.FourPoint
