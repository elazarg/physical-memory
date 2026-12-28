module

public import PhysicalMemory.Geometry.Trig
import Mathlib.Analysis.Calculus.LHopital

/-!
# A cubic lower bound on the side of a small square

For diagonal 2t in curvature K the comparison equation for the side s
is `2 * vs K s = vs K (2*t)`. Replacing K in the cubic approximation
to s by a larger k gives a strict lower bound for small positive t.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Filter Topology

/-- Integrating a leading term of degree n at zero divides its
coefficient by n+1. -/
private theorem next_order {n : ℕ} {f g : ℝ → ℝ} {c : ℝ}
    (hfg : ∀ t, HasDerivAt f (g t) t) (hf : f 0 = 0)
    (h : Tendsto (fun t => g t / t^n) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => f t / t^(n+1)) (𝓝[>] 0) (𝓝 (c / (n+1))) := by
  have den (t : ℝ) : HasDerivAt (fun x : ℝ => x^(n+1)) (((n:ℝ)+1) * t^n) t := by
    simpa using hasDerivAt_pow (n+1) t
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hfg)
    (Eventually.of_forall den) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (ne_of_gt ht))
  · simpa [hf] using (hfg 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · simpa using (den 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · exact (h.div_const ((n:ℝ)+1)).congr fun t => by rw [div_div, mul_comm]

private theorem vs_fourth (K : ℝ) :
    Tendsto (fun t => (vs K t - t^2 / 2) / t^4) (𝓝[>] 0) (𝓝 (-K / 24)) := by
  have hsn : Tendsto (fun t => sn K t / t^1) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using
      (hasDerivAt_sn (k := K) 0).tendsto_slope_zero_right
  have hvs : Tendsto (fun t => vs K t / t^2) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa [one_add_one_eq_two] using next_order hasDerivAt_vs vs_zero hsn
  have hcs : Tendsto (fun t => (cs K t - 1) / t^2) (𝓝[>] 0) (𝓝 (-K * (1/2))) := by
    refine (hvs.const_mul (-K)).congr fun t => ?_
    rw [cs_eq]
    ring
  have h₃ := next_order (f := fun t => sn K t - t)
    (fun t => (hasDerivAt_sn t).sub (hasDerivAt_id' t)) (by simp) hcs
  have hdiff (t : ℝ) : HasDerivAt (fun t => vs K t - t^2/2) (sn K t - t) t := by
    refine ((hasDerivAt_vs t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    simp
  convert next_order hdiff (by simp) h₃ using 2
  norm_num
  ring

private theorem vs_scaled (K : ℝ) {a : ℝ → ℝ} {c : ℝ}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun t => (vs K (a t * t) - (a t * t)^2/2) / t^4)
      (𝓝[>] 0) (𝓝 (-K/24 * c^4)) := by
  have hpos := ha.eventually (lt_mem_nhds hc)
  have hx : Tendsto (fun t => a t * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ha.mul ht
    · filter_upwards [self_mem_nhdsWithin, hpos] with t ht hp using mul_pos hp ht
  refine (((vs_fourth K).comp hx).mul (ha.pow 4)).congr' ?_
  filter_upwards [hpos] with t ht
  simp only [Function.comp_apply, mul_pow]
  rw [mul_comm (a t ^ 4) (t ^ 4), ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt ht))]

/-- The comparison equation has positive slack for every cubic
coefficient coming from a curvature strictly above K. -/
theorem cubic_side {K k : ℝ} (hk : K < k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * vs K (√2 * t - √2 / 12 * k * t^3) < vs K (2*t) := by
  let a (t : ℝ) := √2 - √2 / 12 * k * t^2
  let b (t : ℝ) := k/3 - k^2/72 * t^2
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto a (𝓝[>] 0) (𝓝 (√2)) := by
    simpa [a] using ((ht.pow 2).const_mul (√2 / 12 * k)).const_sub (√2)
  have hb : Tendsto b (𝓝[>] 0) (𝓝 (k/3)) := by
    simpa [b] using ((ht.pow 2).const_mul (k^2/72)).const_sub (k/3)
  have h := ((vs_scaled K (a := fun _ => 2) tendsto_const_nhds (by norm_num)).sub
    ((vs_scaled K ha (by positivity)).const_mul 2)).add hb
  have h₄ : √2 ^ 4 = 4 := by
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt (by norm_num)]
    norm_num
  rw [h₄, show -K/24 * 2^4 - 2 * (-K/24 * 4) + k/3 = (k-K)/3 by ring] at h
  filter_upwards [h.eventually (lt_mem_nhds (by linarith : 0 < (k-K)/3)),
    self_mem_nhdsWithin] with t hp ht'
  change 0 < t at ht'
  change 0 < (vs K (2*t) - (2*t)^2/2)/t^4 -
    2 * ((vs K (a t * t) - (a t * t)^2/2)/t^4) + b t at hp
  have he : 2*t^2 - (a t * t)^2 = b t * t^4 := by
    unfold a b
    ring_nf
    norm_num [sq_sqrt]
    ring
  rw [show √2 * t - √2 / 12 * k * t^3 = a t * t by unfold a; ring]
  have ht4 := pow_pos ht' 4
  have hp' := mul_pos hp ht4
  rw [add_mul, sub_mul, mul_assoc 2, div_mul_cancel₀ _ ht4.ne', div_mul_cancel₀ _ ht4.ne'] at hp'
  linarith only [hp', he]

end PhysicalMemory.FourPoint
