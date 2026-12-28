module

public import PhysicalMemory.CATMidpoint
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Sampling a homotopy and choosing midpoints continuously

Take equally spaced samples along every path in a continuous family.
Compactness gives one mesh on which all edges are short. Between
nearby vertices, local comparison determines the midpoint uniquely.
-/

@[expose] public section

namespace PhysicalMemory.LocalCATZero

open Metric Set

variable {X : Type} [MetricSpace X]

/-- A common subdivision of the paths, recording the exact positions on
both boundary paths and keeping every vertex in the homotopy image. -/
theorem initial_grid {p q : X} {L : ℝ} {γ δ : ℝ → X} (H : C(unitInterval × unitInterval, X))
    (h0 : ∀ t, H (t,0) = p) (h1 : ∀ t, H (t,1) = q)
    (ha : ∀ s : unitInterval, H (0,s) = γ (s*L)) (hb : ∀ s : unitInterval, H (1,s) = δ (s*L))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (n : ℕ) (P : unitInterval → ℕ → X), 0 < n ∧ (∀ t, P t 0 = p) ∧ (∀ t, P t n = q) ∧
      (∀ i ≤ n, Continuous (fun t => P t i)) ∧
      (∀ t, ∀ i < n, dist (P t i) (P t (i+1)) ≤ ρ) ∧
      (∀ i ≤ n, P 0 i = γ (i*L/n)) ∧ (∀ i ≤ n, P 1 i = δ (i*L/n)) ∧
      (∀ t, ∀ i ≤ n, P t i ∈ Set.range H) := by
  obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ρ hρ
  obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have small : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  let s (i : ℕ) : unitInterval := ⟨(min i n : ℕ) / (n : ℝ), by
    refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
    exact_mod_cast min_le_right i n⟩
  have val (i : ℕ) (hi : i ≤ n) : (s i : ℝ) = i / (n : ℝ) := by
    simp only [s, min_eq_left hi]
  have s₀ : s 0 = 0 := Subtype.ext (by simp [val 0 (Nat.zero_le n)])
  have s₁ : s n = 1 := Subtype.ext (by simp [val n le_rfl, hn'.ne'])
  refine ⟨n, fun t i => H (t, s i), by exact_mod_cast hn', ?_, ?_, ?_, ?_, ?_, ?_,
    fun t i _ => ⟨(t, s i), rfl⟩⟩
  · intro t; simp only [s₀, h0]
  · intro t; simp only [s₁, h1]
  · exact fun i _ => H.continuous.comp (continuous_id.prodMk continuous_const)
  · intro t i hi
    apply le_of_lt
    apply hu
    rw [Prod.dist_eq, dist_self]
    refine max_lt hε ?_
    change dist (s i : ℝ) (s (i+1) : ℝ) < ε
    rw [Real.dist_eq, val i hi.le, val (i+1) hi, Nat.cast_succ, abs_sub_comm,
      ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact small
  · intro i hi; simp only [ha, val i hi, div_mul_eq_mul_div]
  · intro i hi; simp only [hb, val i hi, div_mul_eq_mul_div]

/-- The unique midpoints of sufficiently close moving endpoints vary
continuously. The comparison ball may move with the first endpoint. -/
theorem midpoint [ProperSpace X] (hs : ShortestPaths X) {f g : unitInterval → X} {ρ : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hρ : 0 < ρ)
    (hc : ∀ t, CATOn (ball (f t) (2*ρ))) (hd : ∀ t, dist (f t) (g t) ≤ ρ) :
    ∃ m : unitInterval → X, Continuous m ∧ (∀ t, Divides (f t) (g t) (1/2) (m t)) ∧
      ∀ t z, Divides (f t) (g t) (1/2) z → m t = z := by
  choose m hm using fun t =>
    hs.exists_divides (f t) (g t) (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
  have uniq (t : unitInterval) (z : X) (hz : Divides (f t) (g t) (1/2) z) : m t = z :=
    (hc t).mid_unique hs (mem_ball_self (by positivity))
      (mem_ball'.mpr (by linarith [hd t])) (hm t) hz
  refine ⟨m, continuous_iff_continuousAt.mpr fun t => ?_, hm, uniq⟩
  exact tendsto_divides (x := f t) (y := g t) (s := 1/2)
    hf.continuousAt hg.continuousAt tendsto_const_nhds hm fun z hz => (uniq t z hz).symm

end PhysicalMemory.LocalCATZero
