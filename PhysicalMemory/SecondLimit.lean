module

public import Mathlib.Analysis.Calculus.LHopital

/-!
# The quadratic coefficient at a stationary point

Only the derivative of the first derivative at the chosen point is needed.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology

theorem second_limit {f g : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g L 0) (h0 : g 0 = 0) :
    Tendsto (fun t : ℝ => (f t - f 0) / t^2) (𝓝[>] 0) (𝓝 (L/2)) := by
  have hnum : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt (fun t => f t - f 0) (g t) t :=
    (hf.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.sub_const _
  have hden (t : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*t) t := by
    simpa [sq, two_mul] using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  refine HasDerivAt.lhopital_zero_nhdsGT hnum (Eventually.of_forall hden) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero (ne_of_gt ht)
  · simpa using (hf.self_of_nhds.sub_const (f 0)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · simpa using (hden 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · have h := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE 0)
    refine (h.div_const 2).congr fun t => ?_
    rw [slope_def_field, h0, sub_zero, sub_zero, div_div, mul_comm t]

end PhysicalMemory
