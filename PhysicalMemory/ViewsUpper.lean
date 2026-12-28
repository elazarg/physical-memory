module

public import PhysicalMemory.ViewsBasic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine bounds on one-sided and two-sided views

The dimension obstructions from `notes/GEOMETRY.md`. A missed landing
might at first seem to lie in the observer's future. Shattering rules
this out as soon as the observer sees at least one landing. We can then
square the signal inequalities and use affine dependence in spacetime
for one-sided views, or in space alone for two-sided views.
-/

@[expose] public section

namespace PhysicalMemory.Views

open Finset

variable {d n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem relation {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (x : Fin n → E) (h : Module.finrank ℝ E + 1 < n) :
    ∃ c : Fin n → ℝ, ∑ i, c i = 0 ∧ ∑ i, c i • x i = 0 ∧ ∃ i ∈ univ, c i ≠ 0 := by
  have dep : ¬ LinearIndependent ℝ (fun i => ((1 : ℝ), x i)) := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨c, ?_, ?_, i, mem_univ i, hi⟩
  · simpa [Prod.fst_sum] using congrArg Prod.fst hc
  · simpa [Prod.snd_sum] using congrArg Prod.snd hc

private noncomputable def interval (s : ℝ) (x : V) (T : ℝ) (y : V) : ℝ :=
  dist x y ^ 2 - (T - s) ^ 2

private theorem separate {t : Fin n → ℝ} {x : Fin n → V} (h : Shattered t x)
    (S : Set (Fin n)) (hs : S.Nonempty) :
    ∃ (T : ℝ) (y : V), (∀ i ∈ S, t i < T) ∧ (∀ i ∈ S, interval (t i) (x i) T y < 0) ∧
      (∀ i ∉ S, 0 < interval (t i) (x i) T y) := by
  obtain ⟨T, y, hit, miss⟩ := h S
  refine ⟨T, y, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) (hit i hi)
  · exact sub_neg.mpr (pow_lt_pow_left₀ (lt_sub_iff_add_lt'.mpr (hit i hi)) dist_nonneg two_ne_zero)
  obtain ⟨j, hj⟩ := hs
  have hij : j ≠ i := by rintro rfl; exact hi hj
  -- A probe seeing i alone rules out any signal from j to i.
  obtain ⟨U, z, h₁, h₂⟩ := h {i}
  have apart : t i < t j + dist (x j) (x i) := by
    linarith only [h₁ i rfl, h₂ j hij, dist_triangle (x j) (x i) z]
  have hlt : |T - t i| < dist (x i) y := by
    rw [abs_lt]
    constructor <;>
      linarith only [hit j hj, miss i hi, apart, dist_triangle (x j) y (x i), dist_comm y (x i)]
  have sq := pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  rw [sq_abs] at sq
  exact sub_pos.mpr sq

/-- The weighted sum of intervals is affine in the probe time and
independent of its spatial position. -/
private noncomputable def weighted (t : Fin n → ℝ) (x : Fin n → V) (c : Fin n → ℝ)
    (T : ℝ) : ℝ :=
  ∑ i, c i * (‖x i‖ ^ 2 - t i ^ 2) + 2 * T * (∑ i, c i * t i)

private theorem invariant (t : Fin n → ℝ) (x : Fin n → V) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) (hx : ∑ i, c i • x i = 0)
    (T : ℝ) (y : V) :
    ∑ i, c i * interval (t i) (x i) T y = weighted t x c T := by
  have expand (i : Fin n) :
      c i * interval (t i) (x i) T y =
        c i * (‖x i‖ ^ 2 - t i ^ 2) + (‖y‖ ^ 2 - T ^ 2) * c i +
          2 * T * (c i * t i) - 2 * inner ℝ (c i • x i) y := by
    rw [interval, dist_eq_norm, norm_sub_sq_real, real_inner_smul_left]
    ring
  rw [sum_congr rfl fun i _ => expand i, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← sum_inner, hx, hc]
  simp [weighted]

/-- A view of the positive support and a view of the negative support
force opposite signs of the weighted sums. The two sets of event times
can be the same or time reversals of one another. -/
private theorem supports {t u : Fin n → ℝ} {x : Fin n → V}
    (h : Shattered t x) (h' : Shattered u x) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) (hx : ∑ i, c i • x i = 0) (hn : ∃ i ∈ univ, c i ≠ 0) :
    ∃ T U, (∀ i, 0 < c i → t i < T) ∧ (∀ i, c i < 0 → u i < U) ∧
      weighted t x c T < 0 ∧ 0 < weighted u x c U := by
  obtain ⟨p, hp, hpos⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hc hn
  obtain ⟨q, hq, hneg⟩ := exists_neg_of_sum_zero_of_exists_nonzero c hc hn
  obtain ⟨T, y, ht, hy, hy'⟩ := separate h {i | 0 < c i} ⟨p, hpos⟩
  obtain ⟨U, z, hu, hz, hz'⟩ := separate h' {i | c i < 0} ⟨q, hneg⟩
  refine ⟨T, U, ht, hu, ?_, ?_⟩
  · rw [← invariant t x hc hx T y]
    refine sum_neg' (fun i _ => ?_) ⟨p, hp, mul_neg_of_pos_of_neg hpos (hy p hpos)⟩
    by_cases hi : 0 < c i
    · exact (mul_neg_of_pos_of_neg hi (hy i hi)).le
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (hy' i hi).le
  · rw [← invariant u x hc hx U z]
    refine sum_pos' (fun i _ => ?_) ⟨q, hq, mul_pos_of_neg_of_neg hneg (hz q hneg)⟩
    by_cases hi : c i < 0
    · exact (mul_pos_of_neg_of_neg hi (hz i hi)).le
    · exact mul_nonneg (not_lt.mp hi) (hz' i hi).le

/-- Every collection of n landings admitting all one-sided views in
d-dimensional Euclidean space has at most d + 2 members. -/
theorem upper (t : Fin n → ℝ) (x : Fin n → V) (h : Shattered t x) : n ≤ d + 2 := by
  by_contra! hsize
  obtain ⟨c, hc, htx, hn⟩ := relation (fun i => (t i, x i)) (by simp; omega)
  have ht : ∑ i, c i * t i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst htx
  have hx : ∑ i, c i • x i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd htx
  obtain ⟨T, U, _, _, h₁, h₂⟩ := supports h h hc hx hn
  simp only [weighted, ht, mul_zero, add_zero] at h₁ h₂
  exact h₁.not_ge h₂.le

private theorem two_sided_aux {t : Fin n → ℝ} {x : Fin n → V}
    (h : Shattered t x) (h' : Shattered (fun i => -t i) x) {c : Fin n → ℝ}
    (hc : ∑ i, c i = 0) (hx : ∑ i, c i • x i = 0) (hn : ∃ i ∈ univ, c i ≠ 0)
    (ht : 0 ≤ ∑ i, c i * t i) : False := by
  obtain ⟨T, U, hT, hU, h₁, h₂⟩ := supports h h' hc hx hn
  -- If the two probes were ordered the other way, the positive
  -- support would be strictly earlier than the negative support.
  have hTU : -U ≤ T := by
    by_contra! hlt
    obtain ⟨p, hp, hpos⟩ := exists_pos_of_sum_zero_of_exists_nonzero c hc hn
    have hneg : ∑ i, c i * (t i - T) < 0 := by
      refine sum_neg' (fun i _ => ?_) ⟨p, hp, mul_neg_of_pos_of_neg hpos (sub_neg.mpr (hT p hpos))⟩
      rcases lt_trichotomy (c i) 0 with hi | hi | hi
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sub_nonneg.mpr (by linarith [hU i hi]))
      · simp [hi]
      · exact (mul_neg_of_pos_of_neg hi (sub_neg.mpr (hT i hi))).le
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hc, zero_mul, sub_zero] at hneg
    exact hneg.not_ge ht
  simp only [weighted, neg_sq, mul_neg, sum_neg_distrib] at h₁ h₂
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hTU ht]

/-- Seeing every subset in both directions lowers the bound by one.
The original events may have arbitrary times. -/
theorem two_sided_upper (t : Fin n → ℝ) (x : Fin n → V)
    (h : Shattered t x) (h' : Shattered (fun i => -t i) x) : n ≤ d + 1 := by
  by_contra! hsize
  obtain ⟨c, hc, hx, hn⟩ := relation x (by simpa using hsize)
  rcases le_total 0 (∑ i, c i * t i) with ht | ht
  · exact two_sided_aux h h' hc hx hn ht
  · apply two_sided_aux h' (by simpa using h) hc hx hn
    simpa [sum_neg_distrib] using ht

end PhysicalMemory.Views
