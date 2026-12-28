module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay for the discrete heat inequality on a segment

The quadratic weight 1 + i(N−i) loses one under averaging at each
interior vertex. It is at most 1 + N², so multiplying the weight by
1 − 1/(1 + N²) still bounds the average of the neighboring weights.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology

/-- Nonnegative values with zero endpoints decay to zero when each
new interior value is bounded by the mean of its two old neighbors. -/
theorem heat_decay {N : ℕ} (d : ℕ → ℕ → ℝ) (hn : ∀ t i, i ≤ N → 0 ≤ d t i)
    (h0 : ∀ t, d t 0 = 0) (hN : ∀ t, d t N = 0)
    (hstep : ∀ t i, i + 2 ≤ N → d (t+1) (i+1) ≤ (d t i + d t (i+2))/2)
    (i : ℕ) (hi : i ≤ N) : Tendsto (fun t => d t i) atTop (𝓝 0) := by
  let w (j : ℕ) : ℝ := 1 + j * ((N : ℝ) - j)
  let Q := 1 + (N : ℝ)^2
  let θ := 1 - 1/Q
  have hQ : 0 < Q := by unfold Q; positivity
  have θ₀ : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hQ).mpr (le_add_of_nonneg_right (sq_nonneg _)))
  have θ₁ : θ < 1 := sub_lt_self _ (by positivity)
  have hw (j : ℕ) (hj : j ≤ N) : 1 ≤ w j := by
    have h : (j : ℝ) ≤ N := by exact_mod_cast hj
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  have hmax (j : ℕ) : w j ≤ Q := by
    unfold w Q
    nlinarith only [sq_nonneg ((N : ℝ) - j), sq_nonneg (N : ℝ), sq_nonneg (j : ℝ)]
  have mean (j : ℕ) : (w j + w (j+2))/2 ≤ θ * w (j+1) := by
    calc
      _ = w (j+1) - 1 := by simp only [w, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
      _ ≤ _ := by
        unfold θ
        rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
        exact sub_le_sub_left ((div_le_one hQ).mpr (hmax _)) _
  obtain ⟨C, hc⟩ := ((Set.finite_Iic N).image (d 0)).bddAbove
  have bound (j : ℕ) (hj : j ≤ N) : d 0 j ≤ C := hc ⟨j, hj, rfl⟩
  have hC : 0 ≤ C := (hn 0 i hi).trans (bound i hi)
  have decay (t j : ℕ) (hj : j ≤ N) : d t j ≤ C * θ^t * w j := by
    induction t generalizing j with
    | zero =>
      rw [pow_zero, mul_one]
      exact (bound j hj).trans (le_mul_of_one_le_right hC (hw j hj))
    | succ t ih =>
      have hw₀ := zero_le_one.trans (hw j hj)
      rcases hj.eq_or_lt with rfl | hj'
      · rw [hN]
        positivity
      cases j with
      | zero =>
        rw [h0]
        positivity
      | succ j =>
        have hj₂ : j + 2 ≤ N := hj'
        calc
          _ ≤ (d t j + d t (j+2))/2 := hstep t j hj₂
          _ ≤ (C * θ^t * w j + C * θ^t * w (j+2))/2 :=
            div_le_div_of_nonneg_right (add_le_add (ih j (by omega)) (ih _ hj₂)) zero_le_two
          _ = C * θ^t * ((w j + w (j+2))/2) := by ring
          _ ≤ C * θ^t * (θ * w (j+1)) := mul_le_mul_of_nonneg_left (mean j) (by positivity)
          _ = C * θ^(t+1) * w (j+1) := by rw [pow_succ]; ring
  refine squeeze_zero (fun t => hn t i hi) (fun t => decay t i hi) ?_
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ₀ θ₁).const_mul C).mul_const (w i)

end PhysicalMemory
