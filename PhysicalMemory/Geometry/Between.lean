module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import PhysicalMemory.Free
public import PhysicalMemory.Geometry.Magnify

/-!
# Points between two points of a limit

The rest of Lemma 7.1 of the geometry paper. Between two causally related points of the limit there are points with
every value of `v` between theirs. They are limits of events on a shortest path between the places of two events. The
number of these events grows, and so the values of `v` of two consecutive ones become close to each other.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- If the product of two numbers is positive and a positive combination is not negative, then both are positive. -/
theorem pos_of_mul_pos_of_add {μ ν x y : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (h : 0 ≤ μ * x + ν * y) (hxy : 0 < x * y) :
    0 < x ∧ 0 < y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hxy with h1 | ⟨h1, h2⟩
  · exact h1
  · nlinarith [mul_neg_of_pos_of_neg hμ h1, mul_neg_of_pos_of_neg hν h2]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q : ℝ × ℝ × F} {n : ℕ}

theorem quarter_le {D D' : ℝ × ℝ × F} (h : N.args n D D' ∈ ball (C.base F v₀) ρ) :
    ‖D'.2.2‖ ^ 2 / 4 - 2 * ‖D.2.2‖ ^ 2 ≤ N.val n D D' ∧ ‖D.2.2‖ ^ 2 / 4 - 2 * ‖D'.2.2‖ ^ 2 ≤ N.val n D D' := by
  have h1 := (abs_le.1 (N.good.near _ h (D.2.2, D'.2.2))).1
  have h2 : (‖D.2.2‖ - ‖D'.2.2‖) ^ 2 ≤ ‖D.2.2 - D'.2.2‖ ^ 2 :=
    sq_le_sq.2 (by rw [abs_norm]; exact abs_norm_sub_norm_le _ _)
  change -((‖D.2.2‖ ^ 2 + ‖D'.2.2‖ ^ 2) / 8) ≤ N.val n D D' - ‖D.2.2 - D'.2.2‖ ^ 2 at h1
  constructor
  · nlinarith [sq_nonneg (‖D'.2.2‖ - 4 * ‖D.2.2‖), sq_nonneg (‖D'.2.2‖ - 2 * ‖D.2.2‖)]
  · nlinarith [sq_nonneg (‖D.2.2‖ - 4 * ‖D'.2.2‖), sq_nonneg (‖D.2.2‖ - 2 * ‖D'.2.2‖)]

/-- The events between two given ones have bounded coordinates. -/
theorem exists_bound (P Q : ℝ × ℝ × F) : ∃ L ≥ 0, ∀ n, ∀ D, N.args n P D ∈ ball (C.base F v₀) ρ →
    N.args n D Q ∈ ball (C.base F v₀) ρ → Causal (N.event n P) (N.event n D) → Causal (N.event n D) (N.event n Q) →
    |D.1| ≤ L ∧ |D.2.1| ≤ L ∧ ‖D.2.2‖ ≤ L := by
  obtain ⟨M, hM⟩ := N.tendsto_ν.bddAbove_range
  have hν : ∀ n, N.ν n ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (N.ν_pos 0).le.trans (hν 0)
  have hK := N.good.bound_nonneg
  set a := ‖P.2.2‖
  set b := ‖Q.2.2‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  set Z := 2 * (|Q.1 - P.1| * |Q.2.1 - P.2.1|) + 8 * (a ^ 2 + b ^ 2) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set B := a + b + Z + 1
  refine ⟨|P.1| + |Q.1| + |P.2.1| + |Q.2.1| + K * B ^ 2 * M + B, by positivity, fun n D m1 m2 h1 h2 => ?_⟩
  set c := ‖D.2.2‖
  have hc : 0 ≤ c := norm_nonneg _
  obtain ⟨e1, e2⟩ := (N.causal_iff m1).1 h1
  obtain ⟨e3, e4⟩ := (N.causal_iff m2).1 h2
  have f1 : c ^ 2 / 4 - 2 * a ^ 2 ≤ (D.1 - P.1) * (D.2.1 - P.2.1) := (N.quarter_le m1).1.trans e2
  have f2 : c ^ 2 / 4 - 2 * b ^ 2 ≤ (Q.1 - D.1) * (Q.2.1 - D.2.1) := (N.quarter_le m2).2.trans e4
  have hc1 : c ^ 2 ≤ Z := by
    by_contra k
    rw [not_le] at k
    have k0 : 0 ≤ |Q.1 - P.1| * |Q.2.1 - P.2.1| := by positivity
    obtain ⟨g1, g2⟩ := pos_of_mul_pos_of_add (N.μ_pos n) (N.ν_pos n) e1 (by nlinarith [sq_nonneg b])
    obtain ⟨g3, g4⟩ := pos_of_mul_pos_of_add (N.μ_pos n) (N.ν_pos n) e3 (by nlinarith [sq_nonneg a])
    have g5 : (Q.1 - P.1) * (Q.2.1 - P.2.1) ≤ |Q.1 - P.1| * |Q.2.1 - P.2.1| := by
      rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_pos g1 g4, mul_pos g3 g2, sq_nonneg a, sq_nonneg b]
  have hcB : c ≤ a + b + Z + 1 := by nlinarith [sq_nonneg (c - 1)]
  have hB : 0 ≤ B := by positivity
  have n1 : ‖(P.2.2, D.2.2)‖ ≤ B := max_le (by change a ≤ _; simp only [B]; linarith) hcB
  have n2 : ‖(D.2.2, Q.2.2)‖ ≤ B := max_le hcB (by change b ≤ _; simp only [B]; linarith)
  have key : ∀ {D D' : ℝ × ℝ × F}, N.args n D D' ∈ ball (C.base F v₀) ρ → Causal (N.event n D) (N.event n D') →
      ‖(D.2.2, D'.2.2)‖ ≤ B → -(K * B ^ 2 * M) ≤ D'.1 - D.1 ∧ -(K * B ^ 2 * M) ≤ D'.2.1 - D.2.1 := by
    intro D D' m h hB'
    have k1 : -(K * B ^ 2 * |N.s n D - N.s n D'|) ≤ N.val n D D' := by
      refine le_trans ?_ (N.lower m)
      rw [neg_le_neg_iff]
      gcongr
    obtain ⟨k2, k3⟩ := N.increments m h (by positivity) k1
    have k4 : K * B ^ 2 * N.ν n ≤ K * B ^ 2 * M := by gcongr; exact hν n
    have k5 : K * B ^ 2 * N.μ n ≤ K * B ^ 2 * M := by gcongr; exact (N.μ_le n).trans (hν n)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p1, p2⟩ := key m1 h1 n1
  obtain ⟨p3, p4⟩ := key m2 h2 n2
  have q1 := abs_le.1 (le_refl |P.1|)
  have q2 := abs_le.1 (le_refl |Q.1|)
  have q3 := abs_le.1 (le_refl |P.2.1|)
  have q4 := abs_le.1 (le_refl |Q.2.1|)
  have r1 := abs_nonneg P.1
  have r2 := abs_nonneg Q.1
  have r3 := abs_nonneg P.2.1
  have r4 := abs_nonneg Q.2.1
  have r5 : 0 ≤ K * B ^ 2 * M := by positivity
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- The value of `v` grows by at most a multiple of the time. -/
theorem increment_le {D D' : ℝ × ℝ × F} (h : N.args n D D' ∈ ball (C.base F v₀) ρ)
    (hc : Causal (N.event n D) (N.event n D')) {L : ℝ} (h1 : ‖D.2.2‖ ≤ L) (h2 : ‖D'.2.2‖ ≤ L) :
    D'.2.1 - D.2.1 ≤ 2 * (N.t n D' - N.t n D) / N.ν n + K * L ^ 2 * N.μ n := by
  have hK := N.good.bound_nonneg
  have hL : 0 ≤ L := (norm_nonneg _).trans h1
  have hν := N.ν_pos n
  have k1 : -(K * L ^ 2 * |N.s n D - N.s n D'|) ≤ N.val n D D' := by
    refine le_trans ?_ (N.lower h)
    rw [neg_le_neg_iff]
    gcongr
    exact max_le h1 h2
  have k2 := mul_le_mul_of_nonneg_left (N.increments h hc (by positivity) k1).1 (N.μ_pos n).le
  rw [← sub_le_iff_le_add, le_div_iff₀ hν]
  simp only [t]
  nlinarith

theorem mem_args (hθ : N.θ n ∈ ball (extChartAt 𝓘(ℝ, E) q q, v₀) ρ) {D D' : ℝ × ℝ × F} (h1 : |N.s n D| < ρ)
    (h2 : |N.s n D'| < ρ) (h3 : ‖N.a n • D.2.2‖ < ρ) (h4 : ‖N.a n • D'.2.2‖ < ρ) :
    N.args n D D' ∈ ball (C.base F v₀) ρ := by
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, args, Prod.smul_mk, dist_zero_right,
    Prod.norm_def] at hθ ⊢
  exact ⟨⟨hθ, h1, h2⟩, h3, h4⟩

theorem eventually_small (hP : P.2.1 ∈ N.dom) :
    ∀ᶠ n in atTop, |N.s n P| < ρ ∧ ‖N.a n • P.2.2‖ < ρ := by
  filter_upwards [N.eventually_mem le_rfl tendsto_const_nhds tendsto_const_nhds hP hP] with n h
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, args, Prod.smul_mk, dist_zero_right,
    Prod.norm_def] at h
  exact ⟨h.1.2.1, h.2.1⟩

/-- An event close to the geodesic has coordinates. -/
theorem exists_coordinates (t : ℝ) {x : X} {s : ℝ} {z : F} (hs : |s| < ρ) (hz : ‖z‖ < ρ)
    (h : (extChartAt 𝓘(ℝ, E) q).symm (C.point A (N.θ n) s z) = x) :
    ∃ D : ℝ × ℝ × F, N.event n D = (t, x) ∧ |N.s n D| < ρ ∧ ‖N.a n • D.2.2‖ < ρ := by
  have hμ := (N.μ_pos n).ne'
  have hν := (N.ν_pos n).ne'
  have ha := (N.a_pos n).ne'
  let D : ℝ × ℝ × F := ((t - s) / N.μ n, (t + s) / N.ν n, (N.a n)⁻¹ • z)
  have h1 : N.s n D = s := by simp only [Magnified.s, D]; field_simp; ring
  have h2 : N.t n D = t := by simp only [Magnified.t, D]; field_simp; ring
  have h3 : N.a n • D.2.2 = z := by simp only [D]; rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  refine ⟨D, ?_, by rwa [h1], by rwa [h3]⟩
  rw [event, h1, h2, h3, h]

theorem tendsto_t (P : ℝ × ℝ × F) : Tendsto (fun n => N.t n P) atTop (𝓝 (N.ν₀ * P.2.1 / 2)) := by
  have h := ((N.tendsto_μ.mul_const P.1).add (N.tendsto_ν.mul_const P.2.1)).div_const 2
  simpa [t] using h

theorem zero_mem_dom : (0 : ℝ) ∈ N.dom := by change |N.ν₀ * 0| < N.β; rw [mul_zero, abs_zero]; exact N.β_pos

/-- The places of fixed coordinates are not far from the geodesic. -/
theorem eventually_dist_lt (hP : P.2.1 ∈ N.dom) :
    ∀ᶠ n in atTop, dist ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) (N.event n P).2 < N.β := by
  let O : ℝ × ℝ × F := (0, 0, 0)
  have h0 : ∀ n, (N.event n O).2 = (extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0) := fun n => by
    simp [event, O, s, RayChart.point_zero]
  have hO : O.2.1 ∈ N.dom := N.zero_mem_dom
  have h1 := N.tendsto_val le_rfl (tendsto_const_nhds (x := O)) (tendsto_const_nhds (x := P)) hO hP
  have h2 : Tendsto (fun n => (N.t n P - N.t n O) ^ 2 - N.a n ^ 2 * ((P.1 - O.1) * (P.2.1 - O.2.1) - N.val n O P)) atTop
      (𝓝 ((N.ν₀ * P.2.1 / 2 - N.ν₀ * O.2.1 / 2) ^ 2 - 0 ^ 2 * ((P.1 - O.1) * (P.2.1 - O.2.1) -
        N.wave.form O.2.1 P.2.1 (O.2.2, P.2.2) (O.2.2, P.2.2)))) :=
    (((N.tendsto_t P).sub (N.tendsto_t O)).pow 2).sub ((N.tendsto_a.pow 2).mul (tendsto_const_nhds.sub h1))
  have h3 : (N.ν₀ * P.2.1 / 2 - N.ν₀ * O.2.1 / 2) ^ 2 - 0 ^ 2 * ((P.1 - O.1) * (P.2.1 - O.2.1) -
      N.wave.form O.2.1 P.2.1 (O.2.2, P.2.2) (O.2.2, P.2.2)) < N.β ^ 2 := by
    have k : |N.ν₀ * P.2.1| < N.β := hP
    simp only [O, mul_zero, zero_div, sub_zero, zero_pow two_ne_zero, zero_mul]
    refine sq_lt_sq' ?_ ?_ <;> linarith [(abs_lt.1 k).1, (abs_lt.1 k).2, N.β_pos]
  filter_upwards [h2.eventually_lt_const h3, N.eventually_mem le_rfl tendsto_const_nhds tendsto_const_nhds hO hP]
    with n k1 k2
  have k3 := N.sq_sub_sq k2
  rw [← h0]
  exact lt_of_pow_lt_pow_left₀ 2 N.β_pos.le (by linarith)

/-- All events between two given ones have coordinates, in one compact set of points of the limit. -/
theorem exists_compact [ProperSpace F] (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) :
    ∃ S : Set N.wave.Point, IsCompact S ∧ ∀ᶠ n in atTop, ∀ y : ℝ × X, Causal (N.event n P) y →
      Causal y (N.event n Q) → ∃ D ∈ S, N.event n D.1 = y := by
  obtain ⟨L, hL0, hL⟩ := N.exists_bound P Q
  have hdom : IsOpen N.dom := N.wave.isOpen_dom
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.1 hdom _ hP
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.1 hdom _ hQ
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < δ₁ := (half_lt_self (by positivity)).trans_le (min_le_left _ _)
  have hδ2 : δ < δ₂ := (half_lt_self (by positivity)).trans_le (min_le_right _ _)
  have hI : Icc (P.2.1 - δ) (Q.2.1 + δ) ⊆ N.dom := N.ordConnected_dom.out
    (h1 (by rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; exact hδ1))
    (h2 (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ2))
  set S : Set (ℝ × ℝ × F) := closedBall 0 L ∩ {D | D.2.1 ∈ Icc (P.2.1 - δ) (Q.2.1 + δ)}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage (by fun_prop))
  refine ⟨Subtype.val ⁻¹' S, WaveForm.isInducing_val.isCompact_preimage' hS fun D hD =>
    ⟨⟨D, hI hD.2⟩, rfl⟩, ?_⟩
  have hT : ∀ᶠ n in atTop, N.t n Q - N.t n P < N.β := by
    refine ((N.tendsto_t Q).sub (N.tendsto_t P)).eventually_lt_const ?_
    have k1 : |N.ν₀ * P.2.1| < N.β := hP
    have k2 : |N.ν₀ * Q.2.1| < N.β := hQ
    linarith [(abs_lt.1 k1).1, (abs_lt.1 k2).2]
  set B := max (max ‖P.2.2‖ ‖Q.2.2‖) L
  have hμ : ∀ᶠ n in atTop, K * B ^ 2 * N.μ n < δ :=
    (N.tendsto_μ.const_mul (K * B ^ 2)).eventually_lt_const (by rwa [mul_zero])
  filter_upwards [hT, hμ, N.cover, N.eventually_small hP, N.eventually_small hQ, N.eventually_dist_lt hP,
    N.tendsto_θ.eventually_mem (isOpen_ball.mem_nhds N.mem₀)] with n hT hμ hc ⟨sP, zP⟩ ⟨sQ, zQ⟩ hd hθ y hy hy'
  have k1 : dist (N.event n P).2 y.2 ≤ y.1 - N.t n P := hy
  have k2 : dist y.2 (N.event n Q).2 ≤ N.t n Q - y.1 := hy'
  have k3 := dist_triangle ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) (N.event n P).2 y.2
  have k4 : 0 ≤ dist y.2 (N.event n Q).2 := dist_nonneg
  obtain ⟨s, z, a1, a2, a3⟩ := hc y.2 (by linarith)
  obtain ⟨D, b1, b2, b3⟩ := N.exists_coordinates y.1 a1 a2 a3
  have m1 := N.mem_args hθ sP b2 zP b3
  have m2 := N.mem_args hθ b2 sQ b3 zQ
  have b1' : N.event n D = y := b1
  rw [← b1'] at hy hy'
  obtain ⟨c1, c2, c3⟩ := hL n D m1 m2 hy hy'
  have key : ∀ {D D' : ℝ × ℝ × F}, N.args n D D' ∈ ball (C.base F v₀) ρ → Causal (N.event n D) (N.event n D') →
      ‖D.2.2‖ ≤ B → ‖D'.2.2‖ ≤ B → -δ ≤ D'.2.1 - D.2.1 := fun {D D'} m h e1 e2 => by
    have hK := N.good.bound_nonneg
    refine LE.le.trans ?_ (N.increments m h (ε := K * B ^ 2) (by positivity) ?_).2
    · linarith
    · refine le_trans ?_ (N.lower m)
      rw [neg_le_neg_iff]
      gcongr
      exact max_le e1 e2
  have d0 : ‖D.2.2‖ ≤ B := c3.trans (le_max_right _ _)
  have d1 := key m1 hy ((le_max_left _ _).trans (le_max_left _ _)) d0
  have d2 := key m2 hy' d0 ((le_max_right _ _).trans (le_max_left _ _))
  have d3 : D.2.1 ∈ Icc (P.2.1 - δ) (Q.2.1 + δ) := ⟨by linarith, by linarith⟩
  exact ⟨⟨D, hI d3⟩, ⟨mem_closedBall_zero_iff.2 (max_le c1 (max_le c2 c3)), d3⟩, b1⟩

/-- An event between two given ones with nearly the given value of `v`. -/
theorem eventually_exists_between (hX : ShortestPaths X) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) {L : ℝ}
    (hL : ∀ n, ∀ D, N.args n P D ∈ ball (C.base F v₀) ρ →
      N.args n D Q ∈ ball (C.base F v₀) ρ → Causal (N.event n P) (N.event n D) → Causal (N.event n D) (N.event n Q) →
      |D.1| ≤ L ∧ |D.2.1| ≤ L ∧ ‖D.2.2‖ ≤ L)
    (h : ∀ᶠ n in atTop, Causal (N.event n P) (N.event n Q)) {v : ℝ} (hv : v ∈ Icc P.2.1 Q.2.1) :
    ∀ᶠ n in atTop, ∃ D, N.args n P D ∈ ball (C.base F v₀) ρ ∧ N.args n D Q ∈ ball (C.base F v₀) ρ ∧
      Causal (N.event n P) (N.event n D) ∧ Causal (N.event n D) (N.event n Q) ∧
      |D.2.1 - v| ≤ (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / (n + 1 : ℕ) + K * L ^ 2 * N.μ n := by
  have hT : ∀ᶠ n in atTop, N.t n Q - N.t n P < N.β := by
    refine ((N.tendsto_t Q).sub (N.tendsto_t P)).eventually_lt_const ?_
    have k1 : |N.ν₀ * P.2.1| < N.β := hP
    have k2 : |N.ν₀ * Q.2.1| < N.β := hQ
    linarith [(abs_lt.1 k1).1, (abs_lt.1 k2).2]
  filter_upwards [h, hT, N.cover, N.eventually_small hP, N.eventually_small hQ, N.eventually_dist_lt hP,
    N.tendsto_θ.eventually_mem (isOpen_ball.mem_nhds N.mem₀)] with n h hT hcov ⟨sP, zP⟩ ⟨sQ, zQ⟩ hdP hθ
  set T := N.t n Q - N.t n P
  set d := dist (N.event n P).2 (N.event n Q).2 with hd
  have hdT : d ≤ T := h
  have hd0 : 0 ≤ d := dist_nonneg
  have hT0 : 0 ≤ T := hd0.trans hdT
  obtain ⟨γ, γ0, γ1, γd⟩ := hX (N.event n P).2 (N.event n Q).2
  set m := n + 1
  have hm : (0 : ℝ) < (m : ℕ) := by positivity
  -- the events on the path
  let e (i : ℕ) : ℝ × X := (N.t n P + i / m * T, γ (i / m * d))
  have hfrac : ∀ {i : ℕ}, i ≤ m → (0 : ℝ) ≤ i / m ∧ (i : ℝ) / m ≤ 1 := fun {i} hi =>
    ⟨by positivity, (div_le_one hm).2 (by exact_mod_cast hi)⟩
  have hI : ∀ {i : ℕ}, i ≤ m → (i : ℝ) / m * d ∈ Icc 0 d := fun hi =>
    ⟨mul_nonneg (hfrac hi).1 hd0, mul_le_of_le_one_left hd0 (hfrac hi).2⟩
  have he : ∀ {i j : ℕ}, i ≤ j → j ≤ m → Causal (e i) (e j) := fun {i j} hij hj => by
    have k1 : (i : ℝ) / m ≤ j / m := by gcongr
    have k2 := γd _ (hI (hij.trans hj)) _ (hI hj)
    simp only [Causal, e]
    rw [k2, ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.2 k1) hd0)]
    nlinarith [mul_le_mul_of_nonneg_left hdT (sub_nonneg.2 k1)]
  have e0 : e 0 = N.event n P := by simp only [e, Nat.cast_zero, zero_div, zero_mul, add_zero, γ0]; rfl
  have em : e m = N.event n Q := by
    simp only [e]
    rw [div_self hm.ne', one_mul, one_mul, γ1]
    exact Prod.ext (by simp only [T]; rw [add_sub_cancel]; rfl) rfl
  -- their coordinates
  have hc : ∀ i : ℕ, ∃ D : ℝ × ℝ × F, i ≤ m → N.event n D = e i ∧ |N.s n D| < ρ ∧ ‖N.a n • D.2.2‖ < ρ ∧
      (i = 0 → D = P) ∧ (i = m → D = Q) := fun i => by
    by_cases hi : i ≤ m
    · rcases eq_or_ne i 0 with rfl | h0
      · exact ⟨P, fun _ => ⟨e0.symm, sP, zP, fun _ => rfl, fun k => absurd k.symm (Nat.succ_ne_zero n)⟩⟩
      · rcases eq_or_ne i m with rfl | h1
        · exact ⟨Q, fun _ => ⟨em.symm, sQ, zQ, fun k => absurd k h0, fun _ => rfl⟩⟩
        · have k1 : dist (N.event n P).2 (e i).2 ≤ T := by
            have := he (Nat.zero_le i) hi
            rw [e0] at this
            refine LE.le.trans (b := (e i).1 - (N.event n P).1) this ?_
            change N.t n P + i / m * T - N.t n P ≤ T
            rw [add_sub_cancel_left]
            exact mul_le_of_le_one_left hT0 (hfrac hi).2
          have k2 := dist_triangle ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) (N.event n P).2 (e i).2
          obtain ⟨s, z, a1, a2, a3⟩ := hcov (e i).2 (by linarith)
          obtain ⟨D, b1, b2, b3⟩ := N.exists_coordinates (e i).1 a1 a2 a3
          exact ⟨D, fun _ => ⟨b1, b2, b3, fun k => absurd k h0, fun k => absurd k h1⟩⟩
    · exact ⟨P, fun k => absurd k hi⟩
  choose c hc using hc
  have c0 : c 0 = P := (hc 0 (Nat.zero_le _)).2.2.2.1 rfl
  have cm : c m = Q := (hc m le_rfl).2.2.2.2 rfl
  have harg : ∀ {i j}, i ≤ m → j ≤ m → N.args n (c i) (c j) ∈ ball (C.base F v₀) ρ := fun hi hj =>
    N.mem_args hθ (hc _ hi).2.1 (hc _ hj).2.1 (hc _ hi).2.2.1 (hc _ hj).2.2.1
  have hcaus : ∀ {i j}, i ≤ j → j ≤ m → Causal (N.event n (c i)) (N.event n (c j)) := fun hij hj => by
    rw [(hc _ (hij.trans hj)).1, (hc _ hj).1]; exact he hij hj
  have hPc : ∀ {i}, i ≤ m → N.args n P (c i) ∈ ball (C.base F v₀) ρ ∧ Causal (N.event n P) (N.event n (c i)) :=
    fun {i} hi => by
      have k1 := harg (Nat.zero_le m) hi
      have k2 := hcaus (Nat.zero_le i) hi
      rw [c0] at k1 k2; exact ⟨k1, k2⟩
  have hcQ : ∀ {i}, i ≤ m → N.args n (c i) Q ∈ ball (C.base F v₀) ρ ∧ Causal (N.event n (c i)) (N.event n Q) :=
    fun {i} hi => by
      have k1 := harg hi le_rfl
      have k2 := hcaus hi le_rfl
      rw [cm] at k1 k2; exact ⟨k1, k2⟩
  have hcL : ∀ {i}, i ≤ m → ‖(c i).2.2‖ ≤ L := fun hi =>
    (hL n _ (hPc hi).1 (hcQ hi).1 (hPc hi).2 (hcQ hi).2).2.2
  have hstep : ∀ i, i + 1 ≤ m → (c (i + 1)).2.1 - (c i).2.1 ≤
      (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / m + K * L ^ 2 * N.μ n := fun i hi => by
    have hi' := (Nat.le_succ i).trans hi
    refine (N.increment_le (harg hi' hi) (hcaus (Nat.le_succ i) hi) (hcL hi') (hcL hi)).trans ?_
    gcongr ?_ + _
    have k1 : N.t n (c (i + 1)) - N.t n (c i) = T / m := by
      have a1 : N.t n (c (i + 1)) = (e (i + 1)).1 := congrArg Prod.fst (hc _ hi).1
      have a2 : N.t n (c i) = (e i).1 := congrArg Prod.fst (hc _ hi').1
      rw [a1, a2]; simp only [e]; push_cast; ring
    have k2 : 2 * T ≤ N.ν n * (|Q.1 - P.1| + |Q.2.1 - P.2.1|) := by
      have a1 : 2 * T = N.μ n * (Q.1 - P.1) + N.ν n * (Q.2.1 - P.2.1) := by simp only [T, t]; ring
      rw [a1, mul_add]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (N.ν_pos n).le)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (N.μ_pos n).le).trans
        (mul_le_mul_of_nonneg_right (N.μ_le n) (abs_nonneg _))
    rw [k1, div_le_div_iff₀ (N.ν_pos n) hm]
    have k3 : 2 * (T / m) * (m : ℕ) = 2 * T := by field_simp
    rw [k3, mul_comm _ (N.ν n)]; exact k2
  -- the first event whose value of `v` is at least the given one
  have hex : ∃ i, i ≤ m ∧ v ≤ (c i).2.1 := ⟨m, le_rfl, by rw [cm]; exact hv.2⟩
  classical
  obtain ⟨hi, hvi⟩ := Nat.find_spec hex
  have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
  set i := Nat.find hex
  refine ⟨c i, (hPc hi).1, (hcQ hi).1, (hPc hi).2, (hcQ hi).2, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.2 hvi)]
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · have hK := N.good.bound_nonneg
    have hμ := N.μ_pos n
    rw [h0, c0]
    have : (0 : ℝ) ≤ (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / m + K * L ^ 2 * N.μ n := by positivity
    linarith [hv.1]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have k1 : (c j).2.1 < v := by
      by_contra k
      exact hmin j (by omega) ⟨by omega, not_lt.1 k⟩
    have k2 := hstep j (by omega)
    rw [hj]
    change (c (j + 1)).2.1 - v ≤ _
    linarith

/-- Points between two strictly related points. -/
theorem exists_between_of_before [ProperSpace F] (hX : ShortestPaths X) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom)
    (h : N.wave.Before P Q) {v : ℝ} (hv : v ∈ Icc P.2.1 Q.2.1) :
    ∃ D : ℝ × ℝ × F, D.2.1 = v ∧ N.wave.Le P D ∧ N.wave.Le D Q := by
  obtain ⟨L, hL0, hL⟩ := N.exists_bound P Q
  have h1 : ∀ᶠ n in atTop, Causal (N.event n P) (N.event n Q) :=
    (N.eventually_before le_rfl tendsto_const_nhds tendsto_const_nhds hP hQ h).mono fun _ k => k.causal
  have h2 := N.eventually_exists_between hX hP hQ hL h1 hv
  have h3 : ∀ n, ∃ D, (N.args n P D ∈ ball (C.base F v₀) ρ ∧ N.args n D Q ∈ ball (C.base F v₀) ρ ∧
      Causal (N.event n P) (N.event n D) ∧ Causal (N.event n D) (N.event n Q) ∧
      |D.2.1 - v| ≤ (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / (n + 1 : ℕ) + K * L ^ 2 * N.μ n) ∨ ¬ ∃ D,
      N.args n P D ∈ ball (C.base F v₀) ρ ∧ N.args n D Q ∈ ball (C.base F v₀) ρ ∧
      Causal (N.event n P) (N.event n D) ∧ Causal (N.event n D) (N.event n Q) ∧
      |D.2.1 - v| ≤ (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / (n + 1 : ℕ) + K * L ^ 2 * N.μ n := fun n => by
    by_cases k : ∃ D, N.args n P D ∈ ball (C.base F v₀) ρ ∧ N.args n D Q ∈ ball (C.base F v₀) ρ ∧
      Causal (N.event n P) (N.event n D) ∧ Causal (N.event n D) (N.event n Q) ∧
      |D.2.1 - v| ≤ (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / (n + 1 : ℕ) + K * L ^ 2 * N.μ n
    · obtain ⟨D, k⟩ := k; exact ⟨D, .inl k⟩
    · exact ⟨P, .inr k⟩
  choose D hD using h3
  have h4 := h2.mono fun n k => (hD n).resolve_right (not_not_intro k)
  -- the limit along an ultrafilter
  let l : Filter ℕ := hyperfilter ℕ
  have hl : l ≤ atTop := Nat.hyperfilter_le_atTop
  let S : Set (ℝ × ℝ × F) := closedBall 0 L
  have h5 : ((hyperfilter ℕ).map D : Filter (ℝ × ℝ × F)) ≤ 𝓟 S := by
    rw [le_principal_iff]
    change ∀ᶠ n in l, D n ∈ S
    filter_upwards [hl h4] with n ⟨a1, a2, a3, a4, _⟩
    obtain ⟨b1, b2, b3⟩ := hL n _ a1 a2 a3 a4
    rw [mem_closedBall_zero_iff]
    exact max_le b1 (max_le b2 b3)
  obtain ⟨R, -, hR⟩ := (isCompact_closedBall (0 : ℝ × ℝ × F) L).ultrafilter_le_nhds _ h5
  have h6 : Tendsto D l (𝓝 R) := hR
  have h7 : R.2.1 = v := by
    have k1 : Tendsto (fun n : ℕ => (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / (n + 1 : ℕ) + K * L ^ 2 * N.μ n) l (𝓝 0) := by
      have a1 : Tendsto (fun n : ℕ => (|Q.1 - P.1| + |Q.2.1 - P.2.1|) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
      have a2 := N.tendsto_μ.const_mul (K * L ^ 2)
      rw [mul_zero] at a2
      simpa using (a1.add a2).mono_left hl
    have k2 : Tendsto (fun n => (D n).2.1 - v) l (𝓝 0) :=
      squeeze_zero_norm' (hl (h4.mono fun n k => k.2.2.2.2)) k1
    have k3 := tendsto_nhds_unique (h6.snd_nhds.fst_nhds.sub_const v) k2
    linarith
  have hRd : R.2.1 ∈ N.dom := by rw [h7]; exact N.ordConnected_dom.out hP hQ hv
  exact ⟨R, h7, N.le_of_causal hl tendsto_const_nhds h6 hP hRd (hl (h4.mono fun n k => k.2.2.1)),
    N.le_of_causal hl h6 tendsto_const_nhds hRd hQ (hl (h4.mono fun n k => k.2.2.2.1))⟩

/-- Points between two causally related points. -/
theorem exists_between [ProperSpace F] (hX : ShortestPaths X) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom)
    (h : N.wave.Le P Q) {v : ℝ} (hv : v ∈ Icc P.2.1 Q.2.1) :
    ∃ D : ℝ × ℝ × F, D.2.1 = v ∧ N.wave.Le P D ∧ N.wave.Le D Q := by
  rcases h.1.eq_or_lt with hv1 | hv1
  · refine ⟨P, le_antisymm hv.1 (hv1 ▸ hv.2), WaveForm.le_of_line hP rfl le_rfl, h⟩
  have hvd : v ∈ N.dom := N.ordConnected_dom.out hP hQ hv
  -- move `Q` a little to the future
  let Q' (k : ℕ) : ℝ × ℝ × F := (Q.1 + 1 / ((k : ℝ) + 1), Q.2)
  have hQ' : ∀ k, N.wave.Before P (Q' k) := fun k => by
    refine ⟨hv1, ?_⟩
    rw [WaveForm.sep_add_right]
    have k1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    nlinarith [h.2.1, mul_pos k1 (sub_pos.2 hv1)]
  choose D d1 d2 d3 using fun k => N.exists_between_of_before hX hP (Q := Q' k) hQ (hQ' k) hv
  let P₁ : N.wave.Point := ⟨P, hP⟩
  let Q₁ (k : ℕ) : N.wave.Point := ⟨Q' k, hQ⟩
  let D₁ (k : ℕ) : N.wave.Point := ⟨D k, by rw [d1]; exact hvd⟩
  have hD : ∀ k, N.wave.Le (D k) (Q' 0) := fun k => by
    refine N.trans (Q := Q' k) (by rw [d1]; exact hvd) hQ hQ (d3 k) (WaveForm.le_of_line (P := Q' k) hQ rfl ?_)
    simp only [Q', Nat.cast_zero, zero_add, div_one]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  let l : Filter ℕ := hyperfilter ℕ
  have hl : l ≤ atTop := Nat.hyperfilter_le_atTop
  have h5 : ((hyperfilter ℕ).map D₁ : Filter N.wave.Point) ≤ 𝓟 {C | N.wave.Le P₁.1 C.1 ∧ N.wave.Le C.1 (Q₁ 0).1} :=
    le_principal_iff.2 (Eventually.of_forall (f := l) fun k => ⟨d2 k, hD k⟩)
  obtain ⟨R, hR0, hR⟩ := (WaveForm.isCompact_diamond P₁ (Q₁ 0)).ultrafilter_le_nhds _ h5
  have h6 : Tendsto D₁ l (𝓝 R) := hR
  have h7 : Tendsto Q₁ l (𝓝 ⟨Q, hQ⟩) := by
    rw [WaveForm.isInducing_val.tendsto_nhds_iff]
    have k1 : Tendsto (fun k : ℕ => Q.1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (Q.1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at k1
    exact (k1.prodMk_nhds tendsto_const_nhds).mono_left hl
  refine ⟨R.1, ?_, hR0.1, ?_⟩
  · have k1 : Tendsto (fun k => (D k).2.1) l (𝓝 R.1.2.1) :=
      ((WaveForm.isInducing_val.tendsto_nhds_iff.1 h6).snd_nhds).fst_nhds
    simp only [d1] at k1
    exact tendsto_nhds_unique k1 tendsto_const_nhds
  · exact WaveForm.isClosed_le.mem_of_tendsto (h6.prodMk_nhds h7) (Eventually.of_forall d3)

/-- Lemma 7.1: the limit order has the properties of an order of a plane wave. -/
theorem isOrder [ProperSpace F] (hX : ShortestPaths X) : N.wave.IsOrder where
  trans _ _ _ hP hQ hR := N.trans hP hQ hR
  between _ _ hP hQ h _ hv := N.exists_between hX hP hQ h hv

/-- The limit order. -/
noncomputable def order [ProperSpace F] (hX : ShortestPaths X) : CausalOrder N.wave.Point :=
  WaveForm.order (N.isOrder hX)

end Magnified

end PhysicalMemory
