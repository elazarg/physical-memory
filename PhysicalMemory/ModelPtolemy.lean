module

public import PhysicalMemory.ChordInterpolation
import PhysicalMemory.ChordProducts

/-!
# Ptolemy's inequality for model chord lengths

For each diagonal, choose a dividing point whose model sine weights are
proportional to the prescribed positive weights. Apply comparison first to
one diagonal and then to the other. The signed cosine of the distance
between the dividing points is at least −k, so the result is a bound
involving just the six pairwise distances.
-/

namespace PhysicalMemory

open Real Set

private theorem cs_half {k : ℝ} (L : ℝ) : cs k L = 1 - 2*k*sn k (L/2)^2 := by
  rw [cs_eq]
  conv => lhs; rw [show L = L/2 + L/2 by ring, vs_add]
  rw [← sq, sq_sn]
  ring

private theorem sn_sq_bound (k x : ℝ) : k*sn k x^2 ≤ 1 := by
  rw [sq_sn]
  linarith only [sq_nonneg (1 - k*vs k x)]

private theorem sn_sq_split (k x y : ℝ) :
    sn k (x+y)^2 = sn k x^2 + sn k y^2 + 2*sn k x*sn k y*cs k (x+y) := by
  rw [sn_add, cs_eq (x+y), vs_add, cs_eq x, cs_eq y]
  linear_combination k*(sn k x)^2 * sq_sn (k := k) y + k*(sn k y)^2 * sq_sn (k := k) x

/-- Multiplying both sine weights by the same number realizes any
positive pair of weights. The third equality gives the normalizing factor. -/
private theorem chord_weights {k L p q : ℝ} (hL : Short k L) (hp : 0 < p) (hq : 0 < q) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, r*sn k ((1-t)*L) = p ∧ r*sn k (t*L) = q ∧
      r*sn k L = √((p+q)^2 - 4*k*p*q*sn k (L/2)^2) := by
  let f := fun t : ℝ => p*sn k (t*L) - q*sn k ((1-t)*L)
  have hsn : Continuous (sn k) := contDiff_sn.continuous
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < 0 := by simpa [f] using mul_pos hq (sn_pos hL)
  have h₁ : 0 < f 1 := by simpa [f] using mul_pos hp (sn_pos hL)
  obtain ⟨t, ht, hbal⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn ⟨h₀, h₁⟩
  have hleft := sn_pos (hL.mono (mul_pos (sub_pos.mpr ht.2) hL.1)
    (mul_le_of_le_one_left hL.1.le (sub_le_self _ ht.1.le)))
  let r := p / sn k ((1-t)*L)
  have hr : 0 < r := div_pos hp hleft
  have hrp : r*sn k ((1-t)*L) = p := div_mul_cancel₀ p hleft.ne'
  have hrq : r*sn k (t*L) = q := by
    unfold r
    rw [div_mul_eq_mul_div, div_eq_iff hleft.ne']
    exact sub_eq_zero.mp hbal
  refine ⟨t, Ioo_subset_Icc_self ht, r, hr, hrp, hrq, ?_⟩
  have hsq := sn_sq_split k ((1-t)*L) (t*L)
  rw [show (1-t)*L+t*L = L by ring, cs_half L] at hsq
  rw [← hrp, ← hrq, ← Real.sqrt_sq (mul_pos hr (sn_pos hL)).le, mul_pow, hsq]
  congr 1
  ring

variable {X : Type} [MetricSpace X]

private theorem weighted_diagonal {k : ℝ} (hs : ShortestPaths X)
    {U : Set X} (h : ModelChordOn k U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    (hl : Short k (dist a b)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ m : X, (∃ t ∈ Icc (0 : ℝ) 1, Divides a b t m) ∧ ∀ w ∈ U,
      (-k)*(√((p+q)^2 - 4*k*p*q*sn k (dist a b / 2)^2) * cs k (dist m w)) ≤
      (-k)*(p*cs k (dist a w) + q*cs k (dist b w)) := by
  obtain ⟨t, ht, r, hr, hrp, hrq, hrs⟩ := chord_weights hl hp hq
  obtain ⟨m, hm⟩ := hs.exists_divides a b ht
  refine ⟨m, ⟨t, ht, hm⟩, fun w hw => ?_⟩
  have hi := mul_le_mul_of_nonneg_left (h a ha b hb w hw t ht m hm) hr.le
  rwa [mul_left_comm r (-k), mul_left_comm r (-k), mul_add r, ← mul_assoc r,
    ← mul_assoc r, ← mul_assoc r, hrp, hrq, hrs] at hi

/-- Model chord comparison on a set implies Ptolemy's inequality for
short distances. Only the diagonal from C to x must stay in the set. -/
public theorem ModelChordOn.ptolemy {k : ℝ} (hk : k ≠ 0) (hs : ShortestPaths X)
    {U : Set X} (h : ModelChordOn k U) {A B C x : X}
    (ha : A ∈ U) (hb : B ∈ U) (hc : C ∈ U) (hx : x ∈ U)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, Divides C x t m → m ∈ U)
    (hl : ∀ a ∈ U, ∀ b ∈ U, 0 < dist a b → Short k (dist a b)) :
    sn k (dist A B / 2) * sn k (dist C x / 2) ≤
      sn k (dist A C / 2) * sn k (dist B x / 2) +
      sn k (dist C B / 2) * sn k (dist A x / 2) := by
  have hpos {a b : X} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) : 0 < sn k (dist a b / 2) := by
    have hd := dist_pos.mpr hab
    exact sn_pos ((hl a ha b hb hd).mono (half_pos hd) (half_le_self hd.le))
  have hnn {a b : X} (ha : a ∈ U) (hb : b ∈ U) : 0 ≤ sn k (dist a b / 2) := by
    rcases eq_or_ne a b with rfl | hne
    · simp
    exact (hpos ha hb hne).le
  have rhs := add_nonneg (mul_nonneg (hnn ha hc) (hnn hb hx)) (mul_nonneg (hnn hc hb) (hnn ha hx))
  by_cases hAB : A = B
  · simpa [hAB] using rhs
  by_cases hCx : C = x
  · simpa [hCx] using rhs
  by_cases hAC : A = C
  · simp [hAC]
  by_cases hAx : A = x
  · simp [hAx, dist_comm x B, dist_comm C x, mul_comm]
  by_cases hCB : C = B
  · simp [hCB]
  by_cases hBx : B = x
  · simp [hBx, mul_comm]
  rw [mul_comm (sn k (dist C B / 2))]
  refine chord_products hk (hnn ha hb) (hnn hc hx) (sn_sq_bound _ _) (sn_sq_bound _ _)
    (hpos ha hc hAC) (hpos ha hx hAx) (hpos hc hb hCB) (hpos hb hx hBx) ?_
  intro p q u v hp hq hu hv
  obtain ⟨m, -, hm'⟩ := weighted_diagonal hs h ha hb (hl A ha B hb (dist_pos.mpr hAB)) hp hq
  obtain ⟨n, ⟨t, ht, ht'⟩, hn⟩ := weighted_diagonal hs h hc hx (hl C hc x hx (dist_pos.mpr hCx)) hu hv
  have hmn := hm' n (hm t ht n ht')
  rw [dist_comm m n, dist_comm A n, dist_comm B n] at hmn
  have hA := hn A ha
  have hB := hn B hb
  rw [dist_comm C A, dist_comm x A, cs_half (dist A C), cs_half (dist A x)] at hA
  rw [dist_comm x B, cs_half (dist C B), cs_half (dist B x)] at hB
  let D := √((p+q)^2 - 4*k*p*q*sn k (dist A B / 2)^2)
  let E := √((u+v)^2 - 4*k*u*v*sn k (dist C x / 2)^2)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hlo : -k ≤ (-k)*cs k (dist n m) := by
    rw [cs_eq]
    linarith only [mul_nonneg (sq_nonneg k) (vs_nonneg (k := k) (dist n m))]
  have hprod := mul_le_mul_of_nonneg_left hlo (mul_nonneg hD hE)
  unfold D E at hprod
  unfold E at hE
  linarith only [hprod, mul_le_mul_of_nonneg_right hmn hE,
    mul_le_mul_of_nonneg_left hA hp.le, mul_le_mul_of_nonneg_left hB hq.le]

/-- Hyperbolic Ptolemy inequality for the four vertices of a quadrilateral
in a geodesic space satisfying global hyperbolic midpoint comparison. -/
public theorem CoshOn.ptolemy {R : ℝ} (hR : 0 < R) (hs : ShortestPaths X)
    (h : CoshOn R (univ : Set X)) (A B C x : X) :
    sinh (dist A B / (2*R)) * sinh (dist C x / (2*R)) ≤
      sinh (dist A C / (2*R)) * sinh (dist B x / (2*R)) +
      sinh (dist C B / (2*R)) * sinh (dist A x / (2*R)) := by
  have hk : -(1/R^2) < 0 := neg_neg_of_pos (by positivity)
  have hmod := h.model_chord hR hs (fun _ _ _ _ _ _ _ _ => mem_univ _)
  have hp := hmod.ptolemy hk.ne hs (mem_univ A) (mem_univ B) (mem_univ C) (mem_univ x)
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ hd => ⟨hd, fun h' => (hk.not_ge h'.le).elim⟩)
  simp only [sn_hyperbolic hR, div_div] at hp
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hR)
  linarith only [hp]

end PhysicalMemory
