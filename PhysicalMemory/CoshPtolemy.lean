module

public import PhysicalMemory.CoshChord
import PhysicalMemory.CoshProducts

/-!
# Ptolemy's inequality for hyperbolic chord lengths

For each diagonal, choose a dividing point whose hyperbolic sine weights
are proportional to the prescribed positive weights. Apply comparison
first to one diagonal and then to the other. The hyperbolic cosine of
the distance between the dividing points is at least one, so the result
is a bound involving just the six pairwise distances.
-/

namespace PhysicalMemory

open Real Set

private theorem cosh_half (L : ℝ) : cosh L = 1 + 2*sinh (L/2)^2 := by
  conv => lhs; rw [show L = 2*(L/2) by ring, cosh_two_mul, cosh_sq]
  ring

private theorem sinh_sq_split (x y : ℝ) :
    sinh (x+y)^2 = sinh x^2 + sinh y^2 + 2*sinh x*sinh y*cosh (x+y) := by
  rw [sinh_add, cosh_add]
  linear_combination (sinh x)^2 * cosh_sq_sub_sinh_sq y + (sinh y)^2 * cosh_sq_sub_sinh_sq x

/-- Multiplying both sine weights by the same number realizes any
positive pair of weights. The third equality gives the normalizing factor. -/
private theorem chord_weights {L p q : ℝ} (hL : 0 < L) (hp : 0 < p) (hq : 0 < q) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ k > 0, k*sinh ((1-t)*L) = p ∧ k*sinh (t*L) = q ∧
      k*sinh L = √((p+q)^2 + 4*p*q*sinh (L/2)^2) := by
  let f := fun t : ℝ => p*sinh (t*L) - q*sinh ((1-t)*L)
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using mul_pos hq (sinh_pos_iff.mpr hL)
  have h₁ : 0 < f 1 := by simpa [f] using mul_pos hp (sinh_pos_iff.mpr hL)
  obtain ⟨t, ht, hbal⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn ⟨h₀, h₁⟩
  have hleft := sinh_pos_iff.mpr (mul_pos (sub_pos.mpr ht.2) hL)
  let k := p / sinh ((1-t)*L)
  have hk : 0 < k := div_pos hp hleft
  have hkp : k*sinh ((1-t)*L) = p := div_mul_cancel₀ p hleft.ne'
  have hkq : k*sinh (t*L) = q := by
    unfold k
    rw [div_mul_eq_mul_div, div_eq_iff hleft.ne']
    exact sub_eq_zero.mp hbal
  refine ⟨t, Ioo_subset_Icc_self ht, k, hk, hkp, hkq, ?_⟩
  have hsq := sinh_sq_split ((1-t)*L) (t*L)
  rw [show (1-t)*L+t*L = L by ring, cosh_half L] at hsq
  rw [← hkp, ← hkq, ← Real.sqrt_sq (mul_pos hk (sinh_pos_iff.mpr hL)).le, mul_pow, hsq]
  congr 1
  ring

variable {X : Type} [MetricSpace X]

private theorem weighted_diagonal {R : ℝ} (hR : 0 < R) (hs : ShortestPaths X)
    (hcat : CATZeroComparison X) (h : CoshOn R (univ : Set X))
    {a b : X} (hab : a ≠ b) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ m : X, ∀ w : X, √((p+q)^2 + 4*p*q*sinh (dist a b / (2*R))^2) * cosh (dist m w / R) ≤
      p*cosh (dist a w / R) + q*cosh (dist b w / R) := by
  obtain ⟨t, ht, k, hk, hkp, hkq, hks⟩ :=
    chord_weights (div_pos (dist_pos.mpr hab) hR) hp hq
  obtain ⟨m, hm⟩ := hs.exists_divides a b ht
  refine ⟨m, fun w => ?_⟩
  have hi := h.chord hR hs hcat (fun _ _ _ _ _ _ _ _ => mem_univ _)
    (mem_univ a) (mem_univ b) (mem_univ w) ht hm
  have hw := mul_le_mul_of_nonneg_left hi hk.le
  rw [mul_add, ← mul_assoc, ← mul_assoc k, ← mul_assoc k, hkp, hkq, hks] at hw
  rwa [show dist a b / R / 2 = dist a b / (2*R) by ring] at hw

/-- Hyperbolic Ptolemy inequality for the four vertices of a quadrilateral
in a geodesic space satisfying global hyperbolic midpoint comparison. -/
public theorem CoshOn.ptolemy {R : ℝ} (hR : 0 < R) (hs : ShortestPaths X)
    (hcat : CATZeroComparison X) (h : CoshOn R (univ : Set X)) (A B C x : X) :
    sinh (dist A B / (2*R)) * sinh (dist C x / (2*R)) ≤
      sinh (dist A C / (2*R)) * sinh (dist B x / (2*R)) +
      sinh (dist C B / (2*R)) * sinh (dist A x / (2*R)) := by
  have hnn (a b : X) := sinh_nonneg_iff.mpr
    (div_nonneg (dist_nonneg (x := a) (y := b)) (show 0 ≤ 2*R by positivity))
  have hpos {a b : X} (hab : a ≠ b) := sinh_pos_iff.mpr
    (div_pos (dist_pos.mpr hab) (show 0 < 2*R by positivity))
  by_cases hAB : A = B
  · rw [hAB, dist_self, zero_div, sinh_zero, zero_mul]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  by_cases hCx : C = x
  · rw [hCx, dist_self, zero_div, sinh_zero, mul_zero]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  by_cases hAC : A = C
  · simp [hAC]
  by_cases hAx : A = x
  · simp [hAx, dist_comm x B, dist_comm C x, mul_comm]
  by_cases hCB : C = B
  · simp [hCB]
  by_cases hBx : B = x
  · simp [hBx, mul_comm]
  rw [mul_comm (sinh (dist C B / (2*R)))]
  refine chord_products (hnn _ _) (hnn _ _) (hpos hAC) (hpos hAx) (hpos hCB) (hpos hBx) ?_
  intro p q u v hp hq hu hv
  obtain ⟨m, hm⟩ := weighted_diagonal hR hs hcat h hAB hp hq
  obtain ⟨n, hn⟩ := weighted_diagonal hR hs hcat h hCx hu hv
  have hmn := hm n
  rw [dist_comm m n, dist_comm A n, dist_comm B n] at hmn
  have hA := hn A
  have hB := hn B
  rw [dist_comm C A, dist_comm x A] at hA
  rw [dist_comm x B] at hB
  have hdouble (a b : X) : cosh (dist a b / R) = 1 + 2*sinh (dist a b / (2*R))^2 := by
    rw [cosh_half, show dist a b / R / 2 = dist a b / (2*R) by ring]
  rw [hdouble A C, hdouble A x] at hA
  rw [hdouble C B, hdouble B x] at hB
  let D := √((p+q)^2 + 4*p*q*sinh (dist A B / (2*R))^2)
  let E := √((u+v)^2 + 4*u*v*sinh (dist C x / (2*R))^2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hl := mul_le_mul_of_nonneg_left (one_le_cosh (dist n m / R)) (mul_nonneg hD hE)
  unfold D E at hl
  unfold E at hE
  linarith only [hl, mul_le_mul_of_nonneg_right hmn hE,
    mul_le_mul_of_nonneg_left hA hp.le, mul_le_mul_of_nonneg_left hB hq.le]

end PhysicalMemory
