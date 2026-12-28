module

public import PhysicalMemory.LocalCAT
import PhysicalMemory.CATSelector

/-!
# Refining a homotopy of paths

Sample the homotopy on one sufficiently fine grid. Then bisect every edge
by its unique midpoint. The mesh halves at each refinement, so the bound
on the total length is independent of the final mesh. A vertex of the
new grid is within half the old mesh of an old vertex. This keeps the
whole construction inside a fixed compact ball.
-/

namespace PhysicalMemory.LocalCATZero

open Set Metric

variable {X : Type} [MetricSpace X]

public theorem divides_ray {L s u : ℝ} {γ : ℝ → X} (hγ : IsRay γ 0 L)
    (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ L) :
    Divides (γ s) (γ u) (1 / 2) (γ ((s + u) / 2)) := by
  have ha : s ∈ Icc 0 L := ⟨hs, hsu.trans hu⟩
  have hb : u ∈ Icc 0 L := ⟨hs.trans hsu, hu⟩
  have hm : (s + u) / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  rw [Divides, hγ _ ha _ hm, hγ _ hm _ hb, hγ _ ha _ hb, abs_of_nonneg (sub_nonneg.mpr hsu),
    abs_of_nonneg (by linarith : 0 ≤ (s + u) / 2 - s), abs_of_nonneg (by linarith : 0 ≤ u - (s + u) / 2)]
  constructor <;> ring

public structure Grid (p q : X) (L : ℝ) (γ δ : ℝ → X) (R : ℝ)
    (n : ℕ) (ε : ℝ) (P : unitInterval → ℕ → X) : Prop where
  start : ∀ t, P t 0 = p
  finish : ∀ t, P t n = q
  cont : ∀ i ≤ n, Continuous (fun t => P t i)
  step : ∀ t, ∀ i < n, dist (P t i) (P t (i+1)) ≤ ε
  left : ∀ i ≤ n, P 0 i = γ (i*L/n)
  right : ∀ i ≤ n, P 1 i = δ (i*L/n)
  bound : ∀ t, ∀ i ≤ n, dist (P t i) p ≤ R - ε

variable [ProperSpace X] {p q : X} {L : ℝ} {γ δ : ℝ → X}

private theorem Grid.refine (hs : ShortestPaths X) (hγ : IsRay γ 0 L) (hδ : IsRay δ 0 L) (hL : 0 ≤ L)
    {R : ℝ} {n : ℕ} {ε : ℝ} {P : unitInterval → ℕ → X} (G : Grid p q L γ δ R n ε P)
    (hn : 0 < n) (hε : 0 < ε) (hc : ∀ x ∈ closedBall p R, CATOn (ball x (2*ε))) :
    ∃ Q, Grid p q L γ δ R (n*2) (ε/2) Q := by
  have : Nonempty X := ⟨p⟩
  choose! M hM hdiv huniq using fun i (hi : i < n) =>
    midpoint hs (G.cont i hi.le) (G.cont (i+1) hi) hε
      (fun t => hc _ (mem_closedBall.mpr ((G.bound t i hi.le).trans (sub_le_self _ hε.le))))
      (fun t => G.step t i hi)
  let Q := fun (t : unitInterval) (i : ℕ) => if i % 2 = 0 then P t (i/2) else M (i/2) t
  have even (t i) : Q t (2*i) = P t i := by simp [Q]
  have odd (t i) : Q t (2*i+1) = M i t := by
    simp [Q, show (2*i+1) % 2 = 1 by omega, show (2*i+1) / 2 = i by omega]
  have parity (i : ℕ) : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
  have first (t i) (hi : i < n) : dist (P t i) (M i t) ≤ ε / 2 := by
    rw [(hdiv i hi t).1]
    linarith [G.step t i hi]
  have side (t : unitInterval) (σ : ℝ → X) (hσ : IsRay σ 0 L)
      (e : ∀ i ≤ n, P t i = σ (i*L/n)) : ∀ i ≤ n*2, Q t i = σ (i*L/(↑(n*2 : ℕ) : ℝ)) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    intro i hi
    obtain ⟨j, rfl | rfl⟩ := parity i
    · rw [even, e j (by omega)]
      congr 1
      push_cast
      field_simp
    · have hj : j < n := by omega
      rw [odd]
      apply huniq j hj t
      rw [e j hj.le, e (j+1) hj]
      have he : ↑(2*j+1 : ℕ) * L / (↑(n*2 : ℕ) : ℝ) = (j*L/n + ↑(j+1 : ℕ)*L/n)/2 := by
        push_cast
        field_simp
        ring
      rw [he]
      apply divides_ray hσ (by positivity)
      · gcongr
        omega
      · rw [div_le_iff₀ hn', mul_comm L]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hL
  refine ⟨Q, fun t => G.start t, ?_, ?_, ?_, side 0 γ hγ G.left, side 1 δ hδ G.right, ?_⟩
  · intro t
    rw [mul_comm n, even, G.finish]
  · intro i hi
    obtain ⟨j, rfl | rfl⟩ := parity i
    · simpa only [even] using G.cont j (by omega)
    · simpa only [odd] using hM j (by omega)
  · intro t i hi
    obtain ⟨j, rfl | rfl⟩ := parity i
    · rw [even, odd]
      exact first t j (by omega)
    · have hj : j < n := by omega
      rw [odd, show 2*j+1+1 = 2*(j+1) by omega, even, (hdiv j hj t).2]
      linarith [G.step t j hj]
  · intro t i hi
    obtain ⟨j, rfl | rfl⟩ := parity i
    · rw [even]
      linarith [G.bound t j (by omega)]
    · rw [odd]
      linarith [G.bound t j (by omega), first t j (by omega), dist_triangle_left (M j t) p (P t j)]

/-- Grids with arbitrarily small steps, continuous in the homotopy parameter
and with a uniform bound on the sum of step lengths. Both boundary rays
are sampled at equally spaced times. -/
public theorem grid (h : LocalCATZero X) (hs : ShortestPaths X)
    (hγ : IsRay γ 0 L) (hδ : IsRay δ 0 L) (H : C(unitInterval × unitInterval, X))
    (h0 : ∀ t, H (t,0) = p) (h1 : ∀ t, H (t,1) = q)
    (ha : ∀ s : unitInterval, H (0,s) = γ (s*L)) (hb : ∀ s : unitInterval, H (1,s) = δ (s*L))
    (hL : 0 ≤ L) :
    ∃ R B : ℝ, ∀ r > 0, ∃ (N : ℕ) (ε : ℝ) (P : unitInterval → ℕ → X),
      0 < N ∧ 0 < ε ∧ ε < r ∧ N*ε ≤ R ∧ Grid p q L γ δ B N ε P := by
  obtain ⟨B, hB⟩ := (isCompact_range H.continuous).isBounded.subset_closedBall p
  obtain ⟨d, hd, hcmp⟩ := h.uniform p (B+1)
  let ρ := min 1 (d/2)
  have hρ : 0 < ρ := lt_min one_pos (half_pos hd)
  obtain ⟨n, P, hn, s, f, c, e, a, b, hP⟩ := initial_grid H h0 h1 ha hb hρ
  have all (k : ℕ) : ∃ Q, Grid p q L γ δ (B+1) (n*2^k) (ρ/2^k) Q := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, div_one]
      refine ⟨P, s, f, c, e, a, b, fun t i hi => ?_⟩
      exact (mem_closedBall.mp (hB (hP t i hi))).trans (by linarith [show ρ ≤ 1 from min_le_left _ _])
    | succ k ih =>
      obtain ⟨Q, G⟩ := ih
      have hle : ρ/2^k ≤ d/2 := (div_le_self hρ.le (one_le_pow₀ (by norm_num))).trans (min_le_right _ _)
      rw [pow_succ, pow_succ, ← mul_assoc, ← div_div]
      exact G.refine hs hγ hδ hL (by positivity) (by positivity)
        fun x hx => (hcmp x hx).mono (ball_subset_ball (by linarith))
  refine ⟨n*ρ, B+1, fun r hr => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ρ/r) (by norm_num : 1 < (2 : ℝ))
  obtain ⟨Q, G⟩ := all k
  refine ⟨n*2^k, ρ/2^k, Q, by positivity, by positivity, ?_, ?_, G⟩
  · rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hr).mp hk
  · push_cast
    exact le_of_eq (by field_simp)

end PhysicalMemory.LocalCATZero
