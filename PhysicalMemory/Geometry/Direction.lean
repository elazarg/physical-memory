module

public import PhysicalMemory.Geometry.Gradient
public import PhysicalMemory.Geometry.LightCone
public import PhysicalMemory.Geometry.Past

/-!
# The direction of a limit of pasts

This takes the place of the second part of Lemma 7.2 of the geometry paper, which has functions `H n` that converge in
`C¹` and whose sign says which events close to `P` are before `y n`. Let `J` be the limit of the pasts of events `y
n`, and let `P` be a point on its boundary to which `y n` does not converge. Then `J` has a direction at `P`: a linear
function `f`, not zero, such that `f (A - B)` is almost not negative if `A` is before `y n` and `B` is not, for `A`
and `B` close to `P`.

The coordinates of `y n` may be unbounded. We divide `S n` by the size `L n` of `u` and `v`. The derivatives then
converge along an ultrafilter by compactness, and the limit is not zero because the region is small.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- Bounded sequences converge along an ultrafilter. -/
theorem exists_tendsto_of_norm_le {G : Type*} [NormedAddCommGroup G] [ProperSpace G] {l : Ultrafilter ℕ} {f : ℕ → G}
    {B : ℝ} (h : ∀ᶠ n in (l : Filter ℕ), ‖f n‖ ≤ B) : ∃ x, ‖x‖ ≤ B ∧ Tendsto f l (𝓝 x) := by
  have h1 : ((l.map f : Ultrafilter G) : Filter G) ≤ 𝓟 (closedBall 0 B) := le_principal_iff.2 (by
    change ∀ᶠ n in (l : Filter ℕ), f n ∈ closedBall (0 : G) B
    exact h.mono fun n k => mem_closedBall_zero_iff.2 k)
  obtain ⟨x, hx, h2⟩ := (isCompact_closedBall (0 : G) B).ultrafilter_le_nhds _ h1
  exact ⟨x, mem_closedBall_zero_iff.1 hx, h2⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q D : ℝ × ℝ × F} {n : ℕ}

/-! ### Coordinates of events that are not close to the geodesic -/

/-- The event has a time and a place that are not far from those of the origin. -/
def Near (n : ℕ) (y : ℝ × X) : Prop :=
  |y.1| ≤ N.β / 3 ∧ dist ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) y.2 ≤ N.β / 3

/-- The same condition for the coordinates. -/
def NearCoord (n : ℕ) (D : ℝ × ℝ × F) : Prop :=
  |N.s n D| ≤ N.β / 3 ∧ |N.t n D| ≤ N.β / 3 ∧ ‖N.a n • D.2.2‖ ≤ N.β / 2

theorem eventually_nearCoord : ∀ᶠ n in atTop, ∀ y : ℝ × X, N.Near n y → ∃ D, N.event n D = y ∧ N.NearCoord n D := by
  filter_upwards [N.cover, N.tendsto_θ.eventually_mem (isOpen_ball.mem_nhds N.mem₀)] with n hc hθ y ⟨h1, h2⟩
  have hβ := N.β_pos
  obtain ⟨s, z, a1, a2, a3⟩ := hc y.2 (by linarith)
  obtain ⟨D, b1, b2, b3⟩ := N.exists_coordinates y.1 a1 a2 a3
  let O : ℝ × ℝ × F := (0, 0, 0)
  have hO : N.event n O = (0, (extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) := by
    simp [event, O, Magnified.s, t, RayChart.point_zero]
  have hm : N.args n O D ∈ ball (C.base F v₀) ρ := by
    refine N.mem_args hθ ?_ b2 ?_ b3
    · simpa [O, Magnified.s] using N.good.pos
    · simpa [O] using N.good.pos
  have e1 := N.sq_sub_sq hm
  have e2 := (abs_le.1 (N.good.near _ hm (O.2.2, D.2.2))).1
  change -((‖O.2.2‖ ^ 2 + ‖D.2.2‖ ^ 2) / 8) ≤ N.val n O D - ‖O.2.2 - D.2.2‖ ^ 2 at e2
  have e3 : N.t n D = y.1 := congrArg Prod.fst b1
  have e4 : N.t n O = 0 := by simp [t, O]
  have e5 : N.t n D ^ 2 - N.s n D ^ 2 = N.a n ^ 2 * (D.1 * D.2.1) := by rw [a_sq]; simp only [t, Magnified.s]; ring
  have e6 : dist (N.event n O).2 (N.event n D).2 ≤ N.β / 3 := by rw [hO, b1]; exact h2
  have e7 : 0 ≤ dist (N.event n O).2 (N.event n D).2 := dist_nonneg
  simp only [O, e4, sub_zero, zero_sub, norm_zero, norm_neg] at e1 e2 e6 e7
  have e8 : N.s n D ^ 2 + 7 / 8 * (N.a n ^ 2 * ‖D.2.2‖ ^ 2) ≤ (N.β / 3) ^ 2 := by
    have k1 := pow_le_pow_left₀ e7 e6 2
    have k2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg (N.a n))
    nlinarith
  have e9 : 0 ≤ N.a n ^ 2 * ‖D.2.2‖ ^ 2 := by positivity
  refine ⟨D, b1, abs_le_of_sq_le_sq (by linarith) (by linarith), by rw [e3]; exact h1, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (N.a_pos n).le]
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [mul_pow]
  nlinarith

variable {N} in
theorem NearCoord.abs_le (h : N.NearCoord n D) : |N.ν n * D.2.1| ≤ 2 * N.β / 3 := by
  have e : N.ν n * D.2.1 = N.s n D + N.t n D := by simp only [s, t]; ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith [h.1, h.2.1])

theorem eventually_args_mem (hP : P.2.1 ∈ N.dom) : ∀ᶠ n in atTop, ∀ D, N.NearCoord n D →
    N.args n P D ∈ ball (C.base F v₀) ρ ∧ N.args n D P ∈ ball (C.base F v₀) ρ := by
  filter_upwards [N.eventually_small hP, N.tendsto_θ.eventually_mem (isOpen_ball.mem_nhds N.mem₀)]
    with n ⟨h1, h2⟩ hθ D ⟨h3, _, h4⟩
  have hβ := N.β_pos
  have hβ' := N.β_le
  exact ⟨N.mem_args hθ h1 (by linarith) h2 (by linarith), N.mem_args hθ (by linarith) h1 (by linarith) h2⟩

variable {l : Ultrafilter ℕ} {Y : ℕ → ℝ × ℝ × F}

/-- Bounded coordinates converge to a point. -/
theorem exists_tendsto_of_bounded [ProperSpace F] (hl : (l : Filter ℕ) ≤ atTop)
    (hY : ∀ᶠ n in (l : Filter ℕ), N.NearCoord n (Y n)) {B : ℝ} (hB : ∀ᶠ n in (l : Filter ℕ), ‖Y n‖ ≤ B) :
    ∃ R : ℝ × ℝ × F, R.2.1 ∈ N.dom ∧ Tendsto Y l (𝓝 R) := by
  obtain ⟨R, -, hR⟩ := exists_tendsto_of_norm_le hB
  refine ⟨R, ?_, hR⟩
  have h1 := ((N.tendsto_ν.mono_left hl).mul hR.snd_nhds.fst_nhds).abs
  have h2 := le_of_tendsto h1 (hY.mono fun n h => h.abs_le)
  exact LE.le.trans_lt h2 (by linarith [N.β_pos])

/-- Events between two fixed ones converge. -/
theorem exists_tendsto_of_between [ProperSpace F] (hl : (l : Filter ℕ) ≤ atTop)
    (hY : ∀ᶠ n in (l : Filter ℕ), N.NearCoord n (Y n)) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom)
    (h1 : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P) (N.event n (Y n)))
    (h2 : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n (Y n)) (N.event n Q)) :
    ∃ R : ℝ × ℝ × F, R.2.1 ∈ N.dom ∧ Tendsto Y l (𝓝 R) := by
  obtain ⟨L, -, hL⟩ := N.exists_bound P Q
  refine N.exists_tendsto_of_bounded hl hY (B := L) ?_
  filter_upwards [hY, h1, h2, hl (N.eventually_args_mem hP), hl (N.eventually_args_mem hQ)] with n a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3⟩ := hL n _ (a4 _ a1).1 (a5 _ a1).2 a2 a3
  exact max_le b1 (max_le b2 b3)

/-- If the coordinates `u` and `v` of events after a fixed one are bounded, the events converge. -/
theorem exists_tendsto_of_uv_bounded [ProperSpace F] (hl : (l : Filter ℕ) ≤ atTop)
    (hY : ∀ᶠ n in (l : Filter ℕ), N.NearCoord n (Y n)) (hP : P.2.1 ∈ N.dom)
    (h : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P) (N.event n (Y n))) {B : ℝ}
    (hB : ∀ᶠ n in (l : Filter ℕ), 1 + |(Y n).1| + |(Y n).2.1| ≤ B) :
    ∃ R : ℝ × ℝ × F, R.2.1 ∈ N.dom ∧ Tendsto Y l (𝓝 R) := by
  refine N.exists_tendsto_of_bounded hl hY (B := B + (4 * ((B + |P.1|) * (B + |P.2.1|)) + 8 * ‖P.2.2‖ ^ 2 + 1)) ?_
  filter_upwards [hB, hY, h, hl (N.eventually_args_mem hP)] with n a1 a2 a3 a4
  have k1 := (N.quarter_le (a4 _ a2).1).1
  have k2 := ((N.causal_iff (a4 _ a2).1).1 a3).2
  have n1 := abs_nonneg (Y n).1
  have n2 := abs_nonneg (Y n).2.1
  have k3 : ((Y n).1 - P.1) * ((Y n).2.1 - P.2.1) ≤ (B + |P.1|) * (B + |P.2.1|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith)) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
      (by linarith [abs_nonneg P.1])
  have k4 : 0 ≤ (B + |P.1|) * (B + |P.2.1|) :=
    mul_nonneg (by linarith [abs_nonneg P.1]) (by linarith [abs_nonneg P.2.1])
  have k5 := sq_nonneg ‖P.2.2‖
  refine max_le ?_ (max_le ?_ ?_)
  · rw [Real.norm_eq_abs]; linarith
  · rw [Real.norm_eq_abs]; linarith
  · nlinarith [sq_nonneg (‖(Y n).2.2‖ - 1)]

/-! ### The limits of the derivatives -/

/-- The limit of the parameters of the derivative. -/
theorem tendsto_slopes {l : Filter ℕ} (hl : l ≤ atTop) {L : ℕ → ℝ} {σ κ r c u v : ℝ} {η w z : F}
    (h1 : Tendsto (fun n => N.s n (Y n)) l (𝓝 σ)) (h2 : Tendsto (fun n => N.a n • (Y n).2.2) l (𝓝 η))
    (h3 : Tendsto (fun n => √(N.μ n / N.ν n)) l (𝓝 κ)) (h4 : Tendsto (fun n => √(N.ν n / L n)) l (𝓝 r))
    (h5 : Tendsto (fun n => √(N.ν n / L n) • (Y n).2.2) l (𝓝 w)) (h6 : Tendsto (fun n => (L n)⁻¹) l (𝓝 c))
    (h7 : Tendsto (fun n => (L n)⁻¹ • (Y n).2.2) l (𝓝 z)) (h8 : Tendsto (fun n => (L n)⁻¹ * (Y n).1) l (𝓝 u))
    (h9 : Tendsto (fun n => (L n)⁻¹ * (Y n).2.1) l (𝓝 v)) :
    Tendsto (fun x : (ℝ × ℝ × F) × ℕ => N.slopes x.2 (L x.2) (Y x.2) x.1) (𝓝 P ×ˢ l)
      (𝓝 (((N.θ₀, (N.ν₀ * P.2.1 / 2, σ)), (0, η)), κ, (r • P.2.2, w), (c • P.2.2, z),
        (u - c * P.1, v - c * P.2.1))) := by
  have hD : Tendsto (fun x : (ℝ × ℝ × F) × ℕ => x.1) (𝓝 P ×ˢ l) (𝓝 P) := tendsto_fst
  have hn : Tendsto (fun x : (ℝ × ℝ × F) × ℕ => x.2) (𝓝 P ×ˢ l) l := tendsto_snd
  have hs : Tendsto (fun x : (ℝ × ℝ × F) × ℕ => N.s x.2 x.1) (𝓝 P ×ˢ l) (𝓝 (N.ν₀ * P.2.1 / 2)) := by
    have k := ((((N.tendsto_ν.mono_left hl).comp hn).mul hD.snd_nhds.fst_nhds).sub
      (((N.tendsto_μ.mono_left hl).comp hn).mul hD.fst_nhds)).div_const 2
    rw [zero_mul, sub_zero] at k
    exact k
  have ha : Tendsto (fun x : (ℝ × ℝ × F) × ℕ => N.a x.2 • x.1.2.2) (𝓝 P ×ˢ l) (𝓝 0) := by
    have k := ((N.tendsto_a.mono_left hl).comp hn).smul hD.snd_nhds.snd_nhds
    rw [zero_smul] at k
    exact k
  have k1 := (((N.tendsto_θ.mono_left hl).comp hn).prodMk_nhds (hs.prodMk_nhds (h1.comp hn))).prodMk_nhds
    (ha.prodMk_nhds (h2.comp hn))
  have k2 := ((h4.comp hn).smul hD.snd_nhds.snd_nhds).prodMk_nhds (h5.comp hn)
  have k3 := ((h6.comp hn).smul hD.snd_nhds.snd_nhds).prodMk_nhds (h7.comp hn)
  have k4 := ((h8.comp hn).sub ((h6.comp hn).mul hD.fst_nhds)).prodMk_nhds
    ((h9.comp hn).sub ((h6.comp hn).mul hD.snd_nhds.fst_nhds))
  refine (k1.prodMk_nhds ((h3.comp hn).prodMk_nhds (k2.prodMk_nhds (k3.prodMk_nhds k4)))).congr fun x => ?_
  simp only [slopes, args, Function.comp_apply, Prod.smul_mk, mul_sub]

theorem sqrt_div_le_one (n : ℕ) : ‖√(N.μ n / N.ν n)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff, one_pow]
  exact ⟨zero_le_one, (div_le_one (N.ν_pos n)).2 (N.μ_le n)⟩

/-- What we use about the limit `f` of the derivatives. -/
def Approx (l : Filter ℕ) (Y : ℕ → ℝ × ℝ × F) (P : ℝ × ℝ × F) (f : ℝ × ℝ × F →L[ℝ] ℝ) : Prop :=
  ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧ ∀ ε > 0, ∃ U ∈ 𝓝 P, ∀ᶠ n in l, ∀ D ∈ U, ∀ D' ∈ U,
    N.args n D (Y n) ∈ ball (C.base F v₀) ρ ∧
      |(L n)⁻¹ * N.sepTo n (Y n) D - (L n)⁻¹ * N.sepTo n (Y n) D' - f (D - D')| ≤ ε * ‖D - D'‖

variable [FiniteDimensional ℝ F]

/-- The case of events that converge to a point. -/
theorem exists_approx_of_tendsto (hl : (l : Filter ℕ) ≤ atTop) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom)
    (hY : Tendsto Y l (𝓝 Q)) (h : N.wave.Le P Q) (hne : P ≠ Q) :
    ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, f ≠ 0 ∧ N.Approx l Y P f := by
  have hν := N.tendsto_ν.mono_left hl
  have hμ := N.tendsto_μ.mono_left hl
  obtain ⟨κ, -, hκ⟩ := exists_tendsto_of_norm_le (l := l) (.of_forall N.sqrt_div_le_one)
  have h1 : Tendsto (fun n => N.s n (Y n)) l (𝓝 (N.ν₀ * Q.2.1 / 2)) := by
    simpa [s] using ((hν.mul hY.snd_nhds.fst_nhds).sub (hμ.mul hY.fst_nhds)).div_const 2
  have h2 : Tendsto (fun n => N.a n • (Y n).2.2) l (𝓝 0) := by
    have k := (N.tendsto_a.mono_left hl).smul hY.snd_nhds.snd_nhds
    rwa [zero_smul] at k
  have h4 : Tendsto (fun n => √(N.ν n / 1)) l (𝓝 √N.ν₀) := by simpa using hν.sqrt
  have h := N.tendsto_slopes (P := P) hl (L := fun _ => 1) h1 h2 hκ h4 (h4.smul hY.snd_nhds.snd_nhds) (c := 1)
    (by simp) (by simpa using hY.snd_nhds.snd_nhds) (by simpa using hY.fst_nhds) (by simpa using hY.snd_nhds.fst_nhds)
  have hκν : κ = 0 ∨ √N.ν₀ = 0 := by
    have k1 : Tendsto (fun n => √(N.μ n / N.ν n) ^ 2 * N.ν n) l (𝓝 (κ ^ 2 * N.ν₀)) := (hκ.pow 2).mul hν
    have k2 : ∀ n, √(N.μ n / N.ν n) ^ 2 * N.ν n = N.μ n := fun n => by
      rw [Real.sq_sqrt (div_pos (N.μ_pos n) (N.ν_pos n)).le, div_mul_cancel₀ _ (N.ν_pos n).ne']
    simp only [k2] at k1
    rcases mul_eq_zero.1 (tendsto_nhds_unique k1 hμ) with k | k
    · exact .inl (pow_eq_zero_iff two_ne_zero |>.1 k)
    · exact .inr (by rw [k, Real.sqrt_zero])
  have hp : (((N.θ₀, (N.ν₀ * P.2.1 / 2, N.ν₀ * Q.2.1 / 2)), ((0 : F), (0 : F))) : Args E F) ∈ ball (C.base F v₀) ρ :=
    N.args₀_mem hP hQ
  refine ⟨_, fun k => ?_, fun _ => 1, fun _ => one_pos, fun ε hε => N.exists_approx (fun _ => one_pos) h hp hε⟩
  have k1 := congrArg (fun f : ℝ × ℝ × F →L[ℝ] ℝ => f (1, 0, 0)) k
  have k2 := congrArg (fun f : ℝ × ℝ × F →L[ℝ] ℝ => f (0, 1, 0)) k
  simp only [RayChart.grad_apply, shift_apply, zero_apply] at k1 k2
  have hv : P.2.1 = Q.2.1 := by
    rcases hκν with k0 | k0
    · simp only [k0] at k1
      have e : (((0, ((0 - 0 ^ 2 * 1) / 2, 0)), (0 : ℝ) • (0, 0)) : Args E F) = 0 := by simp
      have e' : (((0 : F), (0 : F)) : F × F) = 0 := rfl
      rw [e, e'] at k1
      simp at k1
      linarith
    · simp only [k0, zero_smul] at k1
      have e : (((0 : F), (0 : F)) : F × F) = 0 := rfl
      rw [e] at k1
      simp at k1
      linarith
  obtain ⟨g1, g2⟩ := WaveForm.Le.eq_of_eq hP ‹N.wave.Le P Q› hv
  have hu : P.1 ≠ Q.1 := fun k => hne (Prod.ext k g1)
  have k3 := N.good.fderiv_diag (θ := N.θ₀) (s := N.ν₀ * P.2.1 / 2) (N.args₀_mem hP hP) N.unit₀ (√N.ν₀ • P.2.2)
    (1 / 2, 0)
  rw [← g1] at k2
  have e : (((0, ((1 - κ ^ 2 * 0) / 2, 0)), κ • (0, 0)) : Args E F) = ((0, (1 / 2, 0)), 0) := by simp
  have e' : (((0 : F), (0 : F)) : F × F) = 0 := rfl
  rw [e, e'] at k2
  rw [k3] at k2
  simp at k2
  exact hu (by linarith)

/-- The case of events whose coordinates `u` and `v` are not bounded. `P₀` is a point whose events are before them. The
limit of the derivatives at `P` depends only on the coordinate `v` of `P`, and it is constant if `ν₀ = 0`. -/
theorem exists_slopes_of_atTop (hl : (l : Filter ℕ) ≤ atTop) {P₀ : ℝ × ℝ × F}
    (hP₀ : P₀.2.1 ∈ N.dom) (hY : ∀ᶠ n in (l : Filter ℕ), N.NearCoord n (Y n))
    (h : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P₀) (N.event n (Y n)))
    (hL : Tendsto (fun n => 1 + |(Y n).1| + |(Y n).2.1|) l atTop) :
    ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧ ∃ p : ℝ → Slopes E F, (N.ν₀ = 0 → ∀ v, p v = p 0) ∧
      ∀ P : ℝ × ℝ × F, P.2.1 ∈ N.dom → (p P.2.1).1 ∈ ball (C.base F v₀) ρ ∧ C.grad A (p P.2.1) ≠ 0 ∧
        Tendsto (fun x : (ℝ × ℝ × F) × ℕ => N.slopes x.2 (L x.2) (Y x.2) x.1) (𝓝 P ×ˢ l) (𝓝 (p P.2.1)) := by
  have hβ := N.β_pos
  have hν := N.tendsto_ν.mono_left hl
  set L : ℕ → ℝ := fun n => 1 + |(Y n).1| + |(Y n).2.1| with hLdef
  have hL1 : ∀ n, 1 ≤ L n := fun n => by simp only [hLdef]; linarith [abs_nonneg (Y n).1, abs_nonneg (Y n).2.1]
  have hL0 : ∀ n, 0 < L n := fun n => one_pos.trans_le (hL1 n)
  have hc : Tendsto (fun n => (L n)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hr : Tendsto (fun n => √(N.ν n / L n)) l (𝓝 0) := by
    have k := (hν.mul hc).sqrt
    rw [mul_zero, Real.sqrt_zero] at k
    exact k
  -- the size of the displacement
  have hz : ∀ᶠ n in (l : Filter ℕ),
      ‖(Y n).2.2‖ ^ 2 ≤ 4 * (((Y n).1 - P₀.1) * ((Y n).2.1 - P₀.2.1)) + 8 * ‖P₀.2.2‖ ^ 2 := by
    filter_upwards [hY, h, hl (N.eventually_args_mem hP₀)] with n a1 a2 a3
    have k1 := (N.quarter_le (a3 _ a1).1).1
    have k2 := ((N.causal_iff (a3 _ a1).1).1 a2).2
    linarith
  -- the limits
  obtain ⟨κ, hκ1, hκ⟩ := exists_tendsto_of_norm_le (l := l) (.of_forall N.sqrt_div_le_one)
  obtain ⟨σ, hσ1, hσ⟩ := exists_tendsto_of_norm_le (l := l) (f := fun n => N.s n (Y n)) (hY.mono fun n k => k.1)
  obtain ⟨η, hη1, hη⟩ := exists_tendsto_of_norm_le (l := l) (f := fun n => N.a n • (Y n).2.2) (hY.mono fun n k => k.2.2)
  obtain ⟨τ, hτ1, hτ⟩ := exists_tendsto_of_norm_le (l := l) (f := fun n => N.ν n * (Y n).2.1)
    (hY.mono fun n k => k.abs_le)
  obtain ⟨u, -, hu⟩ := exists_tendsto_of_norm_le (l := l) (f := fun n => (L n)⁻¹ * (Y n).1) (B := 1)
    (.of_forall fun n => by
      rw [norm_mul, norm_inv, Real.norm_of_nonneg (hL0 n).le, Real.norm_eq_abs, inv_mul_le_one₀ (hL0 n)]
      simp only [hLdef]; linarith [abs_nonneg (Y n).2.1])
  obtain ⟨v, -, hv⟩ := exists_tendsto_of_norm_le (l := l) (f := fun n => (L n)⁻¹ * (Y n).2.1) (B := 1)
    (.of_forall fun n => by
      rw [norm_mul, norm_inv, Real.norm_of_nonneg (hL0 n).le, Real.norm_eq_abs, inv_mul_le_one₀ (hL0 n)]
      simp only [hLdef]; linarith [abs_nonneg (Y n).1])
  have huv : |u| + |v| = 1 := by
    have k : Tendsto (fun n => (L n)⁻¹ + |(L n)⁻¹ * (Y n).1| + |(L n)⁻¹ * (Y n).2.1|) l (𝓝 (0 + |u| + |v|)) :=
      (hc.add hu.abs).add hv.abs
    have k1 : ∀ n, (L n)⁻¹ + |(L n)⁻¹ * (Y n).1| + |(L n)⁻¹ * (Y n).2.1| = 1 := fun n => by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hL0 n))]
      have : (L n)⁻¹ * L n = 1 := inv_mul_cancel₀ (hL0 n).ne'
      calc _ = (L n)⁻¹ * L n := by simp only [hLdef]; ring
        _ = 1 := this
    simp only [k1, zero_add] at k
    exact tendsto_nhds_unique k tendsto_const_nhds
  -- two multiples of the displacement
  have hw0 : Tendsto (fun n => 4 * (((L n)⁻¹ * (Y n).1 - (L n)⁻¹ * P₀.1) * (N.ν n * (Y n).2.1 - N.ν n * P₀.2.1)) +
      8 * (N.ν n * (L n)⁻¹) * ‖P₀.2.2‖ ^ 2) l (𝓝 (4 * ((u - 0 * P₀.1) * (τ - N.ν₀ * P₀.2.1)) +
        8 * (N.ν₀ * 0) * ‖P₀.2.2‖ ^ 2)) :=
    (((hu.sub (hc.mul_const _)).mul (hτ.sub (hν.mul_const _))).const_mul 4).add
      (((hν.mul hc).const_mul 8).mul_const _)
  have hw1 : ∀ᶠ n in (l : Filter ℕ), ‖√(N.ν n / L n) • (Y n).2.2‖ ^ 2 ≤
      4 * (((L n)⁻¹ * (Y n).1 - (L n)⁻¹ * P₀.1) * (N.ν n * (Y n).2.1 - N.ν n * P₀.2.1)) +
      8 * (N.ν n * (L n)⁻¹) * ‖P₀.2.2‖ ^ 2 := by
    filter_upwards [hz] with n k
    have k1 : 0 ≤ N.ν n / L n := (div_pos (N.ν_pos n) (hL0 n)).le
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt k1]
    refine (mul_le_mul_of_nonneg_left k k1).trans_eq ?_
    rw [div_eq_mul_inv]; ring
  have hz0 : Tendsto (fun n => 4 * (((L n)⁻¹ * (Y n).1 - (L n)⁻¹ * P₀.1) * ((L n)⁻¹ * (Y n).2.1 - (L n)⁻¹ * P₀.2.1)) +
      8 * ((L n)⁻¹ * (L n)⁻¹) * ‖P₀.2.2‖ ^ 2) l (𝓝 (4 * ((u - 0 * P₀.1) * (v - 0 * P₀.2.1)) +
        8 * (0 * 0) * ‖P₀.2.2‖ ^ 2)) :=
    (((hu.sub (hc.mul_const _)).mul (hv.sub (hc.mul_const _))).const_mul 4).add
      (((hc.mul hc).const_mul 8).mul_const _)
  have hz1 : ∀ᶠ n in (l : Filter ℕ), ‖(L n)⁻¹ • (Y n).2.2‖ ^ 2 ≤
      4 * (((L n)⁻¹ * (Y n).1 - (L n)⁻¹ * P₀.1) * ((L n)⁻¹ * (Y n).2.1 - (L n)⁻¹ * P₀.2.1)) +
      8 * ((L n)⁻¹ * (L n)⁻¹) * ‖P₀.2.2‖ ^ 2 := by
    filter_upwards [hz] with n k
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_pos.2 (hL0 n)).le]
    refine (mul_le_mul_of_nonneg_left k (sq_nonneg _)).trans_eq ?_
    ring
  have bdd : ∀ {f : ℕ → F} {g : ℕ → ℝ} {x : ℝ}, (∀ᶠ n in (l : Filter ℕ), ‖f n‖ ^ 2 ≤ g n) → Tendsto g l (𝓝 x) →
      ∃ z, Tendsto f l (𝓝 z) ∧ ‖z‖ ^ 2 ≤ x := fun {f g x} k1 k2 => by
    obtain ⟨z, -, k3⟩ := exists_tendsto_of_norm_le (l := l) (f := f) (B := |x| + 2) (by
      filter_upwards [k1, k2.eventually_le_const (lt_add_one x)] with n a1 a2
      nlinarith [le_abs_self x, abs_nonneg x, norm_nonneg (f n)])
    exact ⟨z, k3, le_of_tendsto_of_tendsto (k3.norm.pow 2) k2 k1⟩
  obtain ⟨w, hw, hw2⟩ := bdd hw1 hw0
  obtain ⟨z, hz, -⟩ := bdd hz1 hz0
  have hw3 : ‖w‖ ^ 2 ≤ 8 * N.β * |u| := by
    have k1 : |τ - N.ν₀ * P₀.2.1| ≤ 2 * N.β := by
      have a1 : |N.ν₀ * P₀.2.1| < N.β := hP₀
      have a2 := abs_sub τ (N.ν₀ * P₀.2.1)
      rw [Real.norm_eq_abs] at hτ1
      linarith
    have k2 : (u - 0 * P₀.1) * (τ - N.ν₀ * P₀.2.1) ≤ |u| * (2 * N.β) := by
      rw [zero_mul, sub_zero]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
    simp only [mul_zero, zero_mul, add_zero] at hw2 k2
    linarith
  refine ⟨L, hL0, fun x => (((N.θ₀, (N.ν₀ * x / 2, σ)), (0, η)), κ, (0, w), (0, z), (u, v)),
    fun h0 x => by simp only [h0, zero_mul], fun P hP => ?_⟩
  have hlim := N.tendsto_slopes (P := P) hl hσ hη hκ hr hw hc hz hu hv
  simp only [zero_smul, zero_mul, sub_zero] at hlim
  have hp : (((N.θ₀, (N.ν₀ * P.2.1 / 2, σ)), ((0 : F), η)) : Args E F) ∈ ball (C.base F v₀) ρ := by
    have k1 := N.args₀_mem hP hP
    have k2 := N.β_le
    rw [Real.norm_eq_abs] at hσ1
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, args₀, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at k1 ⊢
    exact ⟨⟨k1.1.1, k1.1.2.1, by linarith⟩, by rw [norm_zero]; exact N.good.pos, by linarith⟩
  refine ⟨hp, fun k => ?_, hlim⟩
  -- the derivatives in `u` and `v`
  have hK := N.good.bound_nonneg
  have hKβ : K * N.β ≤ 1 / 100 := (mul_le_mul_of_nonneg_left N.β_le hK).trans N.good.small
  have hκ2 : κ ^ 2 ≤ 1 := by
    rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_one₀ (norm_nonneg _) hκ1
  have key : ∀ d : ℝ, |d| ≤ 1 / 2 → |fderiv ℝ (C.form A) (((N.θ₀, (N.ν₀ * P.2.1 / 2, σ)), ((0 : F), η)) : Args E F)
      ((0, (d, 0)), 0) (0, w) (0, w)| ≤ 1 / 25 := fun d hd => by
    set B := fderiv ℝ (C.form A) (((N.θ₀, (N.ν₀ * P.2.1 / 2, σ)), ((0 : F), η)) : Args E F)
    have k1 := (B ((0, (d, 0)), 0)).le_opNorm₂ (0, w) (0, w)
    have k2 := B.le_opNorm ((0, (d, 0)), 0)
    have k3 : ‖(((0, (d, 0)), 0) : Args E F)‖ = |d| := by simp [Prod.norm_def]
    have k4 : ‖((0, w) : F × F)‖ = ‖w‖ := by simp [Prod.norm_def]
    have k5 : ‖B‖ ≤ K := N.good.bound _ hp
    rw [k3] at k2
    rw [k4, Real.norm_eq_abs, mul_assoc, ← sq] at k1
    calc _ ≤ ‖B ((0, (d, 0)), 0)‖ * ‖w‖ ^ 2 := k1
      _ ≤ (K * (1 / 2)) * (8 * N.β * 1) := by
          refine mul_le_mul (k2.trans (mul_le_mul k5 hd (abs_nonneg _) hK)) (hw3.trans ?_) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v]) (by positivity)
      _ ≤ 1 / 25 := by linarith
  have k1 := congrArg (fun f : ℝ × ℝ × F →L[ℝ] ℝ => f (1, 0, 0)) k
  have k2 := congrArg (fun f : ℝ × ℝ × F →L[ℝ] ℝ => f (0, 1, 0)) k
  simp only [RayChart.grad_apply, shift_apply, zero_apply] at k1 k2
  have e : (((0 : F), (0 : F)) : F × F) = 0 := rfl
  simp only [e, map_zero, zero_apply, smul_zero, add_zero, mul_one, mul_zero, zero_add, sub_zero, zero_sub] at k1 k2
  have b1 := key (-κ ^ 2 / 2) (by rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg κ), abs_two]; linarith)
  have b2 := key (1 / 2) (by rw [abs_of_pos (by norm_num)])
  have c1 : |v| ≤ 1 / 25 := by rw [← abs_neg]; refine le_trans (le_of_eq ?_) b1; congr 1; linarith
  have c2 : |u| ≤ 1 / 25 := by rw [← abs_neg]; refine le_trans (le_of_eq ?_) b2; congr 1; linarith
  linarith

theorem exists_approx_of_atTop (hl : (l : Filter ℕ) ≤ atTop) (hP : P.2.1 ∈ N.dom) {P₀ : ℝ × ℝ × F}
    (hP₀ : P₀.2.1 ∈ N.dom) (hY : ∀ᶠ n in (l : Filter ℕ), N.NearCoord n (Y n))
    (h : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P₀) (N.event n (Y n)))
    (hL : Tendsto (fun n => 1 + |(Y n).1| + |(Y n).2.1|) l atTop) :
    ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, f ≠ 0 ∧ N.Approx l Y P f := by
  obtain ⟨L, hL0, p, -, hp⟩ := N.exists_slopes_of_atTop hl hP₀ hY h hL
  obtain ⟨h1, h2, h3⟩ := hp P hP
  exact ⟨_, h2, L, hL0, fun ε hε => N.exists_approx hL0 h3 h1 hε⟩

/-! ### Points close to `P` in the limit order -/

theorem wave_sep_eq (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) : N.wave.sep P Q = (Q.1 - P.1) * (Q.2.1 - P.2.1) -
    C.quad A (N.par₀ P, N.slope (Q - P)) (N.slope (Q - P)) (N.slope (Q - P)) := by
  have h1 : parArgs (N.par₀ P, N.slope (Q - P)) = N.args₀ P.2.1 Q.2.1 := by
    simp only [parArgs, par₀, args₀, slope_apply, zero_smul, Prod.snd_sub, Prod.fst_sub]
    congr 3; ring
  have h0 : parArgs (N.par₀ P, 0) ∈ ball (C.base F v₀) ρ := by rw [parArgs₀]; exact N.args₀_mem hP hP
  rw [← N.good.parForm_eq h0 (by rw [h1]; exact N.args₀_mem hP hQ) N.unit₀, RayChart.parForm, h1]
  simp only [par₀, slope_apply, Prod.snd_sub, add_sub_cancel]
  rfl

/-- Close to `P` the limit order is given by the quadratic form. -/
theorem tendsto_wave_sep {ι : Type*} {m : Filter ι} {D : ι → ℝ × ℝ × F} {τ : ι → ℝ} (hP : P.2.1 ∈ N.dom)
    (hD : Tendsto D m (𝓝 P)) (hτ : Tendsto τ m (𝓝 0)) (hτ0 : ∀ᶠ i in m, τ i ≠ 0) (w : ℝ × ℝ × F) :
    Tendsto (fun i => N.wave.sep (D i) (D i + τ i • w) / τ i ^ 2) m (𝓝 (N.cone P w)) := by
  have hdom : IsOpen N.dom := N.wave.isOpen_dom
  have h0 : parArgs (N.par₀ P, 0) ∈ ball (C.base F v₀) ρ := by rw [parArgs₀]; exact N.args₀_mem hP hP
  have hD' : Tendsto (fun i => D i + τ i • w) m (𝓝 P) := by
    have k := hD.add (hτ.smul_const w); rwa [zero_smul, add_zero] at k
  have h1 : Tendsto (fun i => (N.par₀ (D i), τ i • N.slope w)) m (𝓝 (N.par₀ P, 0)) := by
    have k1 : Continuous fun D : ℝ × ℝ × F => N.par₀ D := by unfold par₀; fun_prop
    have k2 := hτ.smul_const (N.slope w)
    rw [zero_smul] at k2
    exact ((k1.tendsto P).comp hD).prodMk_nhds k2
  have h2 := (N.good.continuousAt_quad h0 h0).tendsto.comp h1
  have h3 : Continuous fun B : ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ => w.1 * w.2.1 - B (N.slope w) (N.slope w) := by fun_prop
  refine ((h3.tendsto _).comp h2).congr' ?_
  filter_upwards [hτ0, hD.snd_nhds.fst_nhds.eventually_mem (hdom.mem_nhds hP),
    hD'.snd_nhds.fst_nhds.eventually_mem (hdom.mem_nhds hP)] with i k1 k2 k3
  rw [N.wave_sep_eq k2 k3, add_sub_cancel_left]
  simp only [Function.comp_apply, map_smul, smul_apply, smul_eq_mul, Prod.snd_add, Prod.fst_add, Prod.smul_fst,
    Prod.smul_snd, add_sub_cancel_left]
  field_simp

/-- The points in a timelike direction are strictly after and strictly before `P`. -/
theorem eventually_before_add (hP : P.2.1 ∈ N.dom) {w : ℝ × ℝ × F} (hv : 0 < w.2.1) (hw : 0 < N.cone P w) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, N.wave.Before P (P + τ • w) ∧ N.wave.Before (P - τ • w) P := by
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hτ0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≠ 0 := by filter_upwards [self_mem_nhdsWithin] with τ h using (ne_of_gt h)
  have h1 := N.tendsto_wave_sep (D := fun _ => P) hP tendsto_const_nhds hτ hτ0 w
  have h2 : Tendsto (fun τ : ℝ => P - τ • w) (𝓝[>] 0) (𝓝 P) := by
    have k := (tendsto_const_nhds (x := P)).sub (hτ.smul_const w); rwa [zero_smul, sub_zero] at k
  have h3 := N.tendsto_wave_sep hP h2 hτ hτ0 w
  filter_upwards [h1.eventually_const_lt hw, h3.eventually_const_lt hw, self_mem_nhdsWithin] with τ k1 k2 k3
  have k4 : (0 : ℝ) < τ := k3
  have k5 : 0 < τ * w.2.1 := mul_pos k4 hv
  rw [sub_add_cancel] at k2
  refine ⟨⟨?_, (div_pos_iff_of_pos_right (by positivity)).1 k1⟩, ⟨?_, (div_pos_iff_of_pos_right (by positivity)).1 k2⟩⟩
  · simpa using k5
  · simpa using k5

omit [FiniteDimensional ℝ F] in
theorem slope_line (u u' v : ℝ) : N.slope (u, v, 0) = N.slope (u', v, 0) := by simp only [slope_apply]

omit [FiniteDimensional ℝ F] in
/-- There is a timelike vector, and one that is not causal, with any `v` that is not zero. -/
theorem exists_cone_eq (P : ℝ × ℝ × F) {v : ℝ} (hv : v ≠ 0) (c : ℝ) : ∃ u, N.cone P (u, v, 0) = c := by
  refine ⟨(c + C.quad A (N.par₀ P, 0) (N.slope (0, v, 0)) (N.slope (0, v, 0))) / v, ?_⟩
  rw [cone, N.slope_line (_ / v) 0]
  simp only
  rw [div_mul_cancel₀ _ hv, add_sub_cancel_right]

omit [FiniteDimensional ℝ F] in
theorem exists_timelike (P : ℝ × ℝ × F) : ∃ w : ℝ × ℝ × F, 0 < w.2.1 ∧ 0 < N.cone P w :=
  let ⟨u, hu⟩ := N.exists_cone_eq P one_ne_zero 1
  ⟨(u, 1, 0), one_pos, by rw [hu]; exact one_pos⟩

/-! ### The direction -/

omit [FiniteDimensional ℝ F] in
/-- The form in which the direction is used in Lemma 8.7: the limit of rescaled differences. -/
theorem nonneg_of_rescaled {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter ℕ} [l.NeBot]
    {f : G →L[ℝ] ℝ} {a b : ℕ → G}
    (h : ∀ ε > 0, ∀ᶠ n in l, -(ε * ‖a n - b n‖) ≤ f (a n - b n)) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {w : G}
    (hw : Tendsto (fun n => (r n)⁻¹ • (a n - b n)) l (𝓝 w)) : 0 ≤ f w := by
  have h1 : ∀ ε > 0, -(ε * ‖w‖) ≤ f w := fun ε hε =>
    le_of_tendsto_of_tendsto (hw.norm.const_mul ε).neg ((f.continuous.tendsto w).comp hw) ((h ε hε).mono fun n k => by
      have k1 := mul_le_mul_of_nonneg_left k (inv_pos.2 (hr n)).le
      simp only [Function.comp_apply, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_pos.2 (hr n)).le]
      linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := h1 (ε / (‖w‖ + 1)) (by positivity)
  have h3 : ε / (‖w‖ + 1) * ‖w‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
  linarith

omit [FiniteDimensional ℝ F] in
theorem sepTo_nonneg {Y D : ℝ × ℝ × F} (h : N.args n D Y ∈ ball (C.base F v₀) ρ)
    (hc : Causal (N.event n D) (N.event n Y)) : 0 ≤ N.sepTo n Y D := sub_nonneg.2 ((N.causal_iff h).1 hc).2

omit [FiniteDimensional ℝ F] in
theorem sepTo_neg {Y D : ℝ × ℝ × F} (h : N.args n D Y ∈ ball (C.base F v₀) ρ)
    (hc : ¬ Causal (N.event n D) (N.event n Y)) (hc' : ¬ Causal (N.event n Y) (N.event n D)) : N.sepTo n Y D < 0 := by
  have h1 := N.sq_sub_sq h
  have h2 : N.t n Y - N.t n D < dist (N.event n D).2 (N.event n Y).2 := not_le.1 hc
  have h3 : N.t n D - N.t n Y < dist (N.event n D).2 (N.event n Y).2 := by rw [dist_comm]; exact not_le.1 hc'
  have h4 : (N.t n Y - N.t n D) ^ 2 < dist (N.event n D).2 (N.event n Y).2 ^ 2 := sq_lt_sq' (by linarith) h2
  have h5 : N.a n ^ 2 * N.sepTo n Y D < 0 := by simp only [sepTo]; linarith
  exact neg_of_mul_neg_right h5 (sq_nonneg _)

/-- `f` is the direction at `P` of the limit of the pasts of the events `y n`. If `a n` and `b n` converge to `P`, `a n`
is before `y n` and `b n` is not, then `f` is almost not negative on `a n - b n`. If `f w > 0`, then the points close to
`P` in the direction `w` are in the interior of the limit, and those in the direction `-w` are outside. -/
structure IsPastDirection (l : Filter ℕ) (y : ℕ → ℝ × X) (P : ℝ × ℝ × F) (f : ℝ × ℝ × F →L[ℝ] ℝ) : Prop where
  isDirection : N.IsDirection P f
  compare : ∀ a b : ℕ → ℝ × ℝ × F, Tendsto a l (𝓝 P) → Tendsto b l (𝓝 P) →
    (∀ᶠ n in l, Causal (N.event n (a n)) (y n)) → (∀ᶠ n in l, ¬ Causal (N.event n (b n)) (y n)) →
    ∀ ε > 0, ∀ᶠ n in l, -(ε * ‖a n - b n‖) ≤ f (a n - b n)
  inside : ∀ w, 0 < f w → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ n in l, Causal (N.event n (P + τ • w)) (y n)
  outside : ∀ w, f w < 0 → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ n in l, ¬ Causal (N.event n (P + τ • w)) (y n)

/-- The direction of the boundary, in place of the functions `H n` in Lemma 7.2. Let `P` be on the boundary of the
limit of the pasts of the events `y n`, which do not converge to `P`. Then the limit has a direction at `P`. -/
theorem exists_direction (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) {y : ℕ → ℝ × X}
    (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n)) {P : N.wave.Point}
    (hP : P ∈ OrderLimit.limitPast (N.order hX).before (fun n P => N.event n P.1) l y \
      OrderLimit.innerPast (N.order hX).before (fun n P => N.event n P.1) l y)
    (hne : ¬ ∃ b : ℕ → N.wave.Point, Tendsto b l (𝓝 P) ∧ ∀ᶠ n in (l : Filter ℕ), y n = N.event n (b n).1) :
    ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, N.IsPastDirection l y P f := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have O := N.orderLimit hX hl
  have hY0 : ∀ᶠ n in (l : Filter ℕ), ∃ D, N.event n D = y n ∧ N.NearCoord n D := by
    filter_upwards [hl N.eventually_nearCoord, hy] with n h1 h2 using h1 _ h2
  obtain ⟨Y, hY⟩ := hY0.choice
  have hYn := hY.mono fun n h => h.2
  have hdom : IsOpen N.dom := N.wave.isOpen_dom
  have hYP : ¬ Tendsto Y l (𝓝 P.1) := fun k => by
    classical
    have k1 := k.snd_nhds.fst_nhds.eventually_mem (hdom.mem_nhds P.2)
    refine hne ⟨fun n => if h : (Y n).2.1 ∈ N.dom then ⟨Y n, h⟩ else P, ?_, ?_⟩
    · refine WaveForm.isInducing_val.tendsto_nhds_iff.2 (k.congr' ?_)
      filter_upwards [k1] with n k1
      simp only [Function.comp_apply, dite_eq_left k1]
    · filter_upwards [k1, hY] with n k1 k2
      simp only [dite_eq_left k1, k2.1]
  -- points strictly before and strictly after `P`
  have hA : ∀ D : N.wave.Point, N.wave.Before D P → ∀ᶠ n in (l : Filter ℕ),
      Causal (N.event n D) (N.event n (Y n)) := fun D hD => by
    filter_upwards [O.eventually_before_of_mem tendsto_const_nhds (hP.1 D hD), hY] with n k1 k2
    rw [k2.1]; exact k1.causal
  have hB : ∀ D : N.wave.Point, N.wave.Before P D → ∀ᶠ n in (l : Filter ℕ),
      ¬ Causal (N.event n D) (N.event n (Y n)) := fun D hD => Ultrafilter.eventually_not.2 fun k =>
    hP.2 ⟨D, hD, by filter_upwards [k, hY] with n k1 k2; rw [← k2.1]; exact k1⟩
  obtain ⟨P₀, -, hP₀⟩ := mem_closure_iff.1 (O.mem_closure_past P) univ isOpen_univ (mem_univ _)
  obtain ⟨P₁, -, hP₁⟩ := mem_closure_iff.1 (O.mem_closure_future P) univ isOpen_univ (mem_univ _)
  have hPR : ∀ R : N.wave.Point, Tendsto Y l (𝓝 R.1) → N.wave.Le P R := fun R hR => by
    have k1 : {D : N.wave.Point | N.wave.Before D P} ⊆ {D | N.wave.Le D R} := fun D hD =>
      N.le_of_causal hl tendsto_const_nhds hR D.2 R.2 (hA D hD)
    exact closure_minimal k1 (O.isClosed_le.preimage (by fun_prop : Continuous fun D => (D, R))) (O.mem_closure_past P)
  obtain ⟨Q₀, hQ₀, hQ₀'⟩ : ∃ Q₀ : N.wave.Point, N.wave.Before P Q₀ ∧ ∀ᶠ n in (l : Filter ℕ),
      ¬ Causal (N.event n (Y n)) (N.event n Q₀) := by
    by_contra k
    have k0 : ∀ Q : N.wave.Point, N.wave.Before P Q → ∀ᶠ n in (l : Filter ℕ),
        Causal (N.event n (Y n)) (N.event n Q) := fun Q hQ => by
      by_contra k1
      exact k ⟨Q, hQ, Ultrafilter.eventually_not.2 k1⟩
    obtain ⟨R, hR, hR'⟩ := N.exists_tendsto_of_between hl hYn P₀.2 P₁.2 (hA _ hP₀) (k0 _ hP₁)
    have k2 := hPR ⟨R, hR⟩ hR'
    have k3 : N.wave.Le R P := by
      have k1 : {D : N.wave.Point | N.wave.Before P D} ⊆ {D | N.wave.Le R D} := fun D hD =>
        N.le_of_causal hl hR' tendsto_const_nhds hR D.2 (k0 D hD)
      have k4 : Continuous fun D : N.wave.Point => ((⟨R, hR⟩ : N.wave.Point), D) := by fun_prop
      exact closure_minimal k1 (O.isClosed_le.preimage k4) (O.mem_closure_future P)
    exact hYP (by rw [WaveForm.Le.antisymm P.2 k2 k3]; exact hR')
  -- the limit of the derivatives
  obtain ⟨f, hf0, L, hL, hf⟩ : ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, f ≠ 0 ∧ N.Approx l Y P f := by
    by_cases hb : ∃ B, ∀ᶠ n in (l : Filter ℕ), 1 + |(Y n).1| + |(Y n).2.1| ≤ B
    · obtain ⟨B, hB'⟩ := hb
      obtain ⟨R, hR, hR'⟩ := N.exists_tendsto_of_uv_bounded hl hYn P₀.2 (hA _ hP₀) hB'
      exact N.exists_approx_of_tendsto hl P.2 hR hR' (hPR ⟨R, hR⟩ hR') fun k => hYP (k ▸ hR')
    · refine N.exists_approx_of_atTop hl P.2 P₀.2 hYn (hA _ hP₀) (tendsto_atTop.2 fun B => ?_)
      by_contra k
      exact hb ⟨B, (Ultrafilter.eventually_not.2 k).mono fun n k => (not_le.1 k).le⟩
  -- the comparison of two events
  have key : ∀ ε > 0, ∃ U ∈ 𝓝 P.1, ∀ᶠ n in (l : Filter ℕ), ∀ D ∈ U, ∀ D' ∈ U,
      Causal (N.event n D) (N.event n (Y n)) → ¬ Causal (N.event n D') (N.event n (Y n)) →
      Causal (N.event n D') (N.event n Q₀) → -(ε * ‖D - D'‖) ≤ f (D - D') := fun ε hε => by
    obtain ⟨U, hU, h⟩ := hf ε hε
    refine ⟨U, hU, ?_⟩
    filter_upwards [h, hQ₀'] with n h h' D hD D' hD' k1 k2 k3
    obtain ⟨m1, m2⟩ := h D hD D' hD'
    obtain ⟨m3, -⟩ := h D' hD' D hD
    have n1 := N.sepTo_nonneg m1 k1
    have n2 := N.sepTo_neg m3 k2 fun k => h' (k.trans k3)
    have n3 := inv_pos.2 (hL n)
    have n4 := mul_nonneg n3.le n1
    have n5 := mul_neg_of_pos_of_neg n3 n2
    linarith [(abs_le.1 m2).2]
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : ∀ w : ℝ × ℝ × F, Tendsto (fun τ : ℝ => P.1 + τ • w) (𝓝[>] 0) (𝓝 P.1) := fun w => by
    have k := (tendsto_const_nhds (x := P.1)).add (hτ.smul_const w); rwa [zero_smul, add_zero] at k
  have t4 := hdom.mem_nhds P.2
  -- the difference of two values is almost linear
  have hray : ∀ w x : ℝ × ℝ × F, f w ≠ 0 → ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ n in (l : Filter ℕ),
      N.args n (P.1 + τ • w) (Y n) ∈ ball (C.base F v₀) ρ ∧ N.args n (P.1 + δ • x) (Y n) ∈ ball (C.base F v₀) ρ ∧
      (0 < f w → N.sepTo n (Y n) (P.1 + δ • x) < N.sepTo n (Y n) (P.1 + τ • w)) ∧
      (f w < 0 → N.sepTo n (Y n) (P.1 + τ • w) < N.sepTo n (Y n) (P.1 + δ • x)) := fun w x hw => by
    have hc : 0 < |f w| := abs_pos.2 hw
    set ε := |f w| / (4 * (‖w‖ + 1))
    have hε : 0 < ε := by positivity
    have hεw : ε * ‖w‖ ≤ |f w| / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg w]
    obtain ⟨U, hU, h⟩ := hf ε hε
    filter_upwards [(ht w).eventually_mem hU, self_mem_nhdsWithin] with τ k1 k2
    have k2 : (0 : ℝ) < τ := k2
    have k3 : Tendsto (fun δ : ℝ => δ * (|f x| + ε * ‖x‖)) (𝓝[>] 0) (𝓝 0) := by
      have k := hτ.mul_const (|f x| + ε * ‖x‖); rwa [zero_mul] at k
    filter_upwards [(ht x).eventually_mem hU, self_mem_nhdsWithin,
      k3.eventually_lt_const (show 0 < τ * |f w| / 4 by positivity)] with δ k4 k5 k6
    have k5 : (0 : ℝ) < δ := k5
    filter_upwards [h] with n h
    obtain ⟨m1, m2⟩ := h _ k1 _ k4
    refine ⟨m1, (h _ k4 _ k1).1, ?_⟩
    have e1 : P.1 + τ • w - (P.1 + δ • x) = τ • w - δ • x := by abel
    have e2 : ‖τ • w - δ • x‖ ≤ τ * ‖w‖ + δ * ‖x‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg k2.le, Real.norm_of_nonneg k5.le]
    have e3 := mul_le_mul_of_nonneg_left e2 hε.le
    have e4 := mul_le_mul_of_nonneg_left hεw k2.le
    have e5 := mul_le_mul_of_nonneg_left (le_abs_self (f x)) k5.le
    have e6 := mul_le_mul_of_nonneg_left (neg_abs_le (f x)) k5.le
    rw [e1, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at m2
    obtain ⟨m3, m4⟩ := abs_le.1 m2
    have n3 := inv_pos.2 (hL n)
    have n4 : 0 < τ * |f w| := by positivity
    constructor
    · intro hp
      rw [abs_of_pos hp] at *
      exact lt_of_mul_lt_mul_left (by linarith) n3.le
    · intro hp
      rw [abs_of_neg hp] at *
      exact lt_of_mul_lt_mul_left (by linarith) n3.le
  obtain ⟨x₀, hx₀, hx₀'⟩ := N.exists_timelike P.1
  -- the points close to `P` are before `Q₀`
  have t3 : ∀ᶠ D in 𝓝 P.1, ∀ h : D.2.1 ∈ N.dom, N.wave.Before (⟨D, h⟩ : N.wave.Point).1 Q₀ := by
    have k := (O.isOpen_past Q₀).mem_nhds hQ₀
    rw [WaveForm.isInducing_val.nhds_eq_comap, mem_comap] at k
    obtain ⟨V, hV, hV'⟩ := k
    filter_upwards [hV] with D hD h using hV' (a := ⟨D, h⟩) hD
  refine ⟨f, ⟨hf0, fun w hv hw => ?_⟩, fun a b ha hb h1 h2 ε hε => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨U, hU, h⟩ := key (ε / (‖w‖ + 1)) (by positivity)
    have t1 : Tendsto (fun τ : ℝ => P.1 - τ • w) (𝓝[>] 0) (𝓝 P.1) := by
      have k := (tendsto_const_nhds (x := P.1)).sub (hτ.smul_const w); rwa [zero_smul, sub_zero] at k
    have t2 := ht w
    obtain ⟨τ, ⟨c1, c2⟩, c3, c4, c5, c6, c7, c8⟩ := ((N.eventually_before_add P.2 hv hw).and
      ((t1.eventually_mem hU).and ((t2.eventually_mem hU).and ((t2.eventually t3).and
      ((t1.snd_nhds.fst_nhds.eventually_mem t4).and ((t2.snd_nhds.fst_nhds.eventually_mem t4).and
        self_mem_nhdsWithin)))))).exists
    have c9 : (0 : ℝ) < τ := c8
    obtain ⟨n, d1, d2, d3, d4⟩ := (h.and ((hA ⟨_, c6⟩ c2).and ((hB ⟨_, c7⟩ c1).and
      (N.eventually_before hl tendsto_const_nhds tendsto_const_nhds c7 Q₀.2 (c5 c7))))).exists
    have e := d1 _ c3 _ c4 d2 d3 d4.causal
    have e1 : P.1 - τ • w - (P.1 + τ • w) = (-(2 * τ)) • w := by module
    rw [e1, map_smul, norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at e
    have e2 : ε / (‖w‖ + 1) * ‖w‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
    have e3 : 2 * τ * f w ≤ 2 * τ * (ε / (‖w‖ + 1) * ‖w‖) := by linarith
    exact (le_of_mul_le_mul_left e3 (by positivity)).trans e2
  · obtain ⟨U, hU, h⟩ := key ε hε
    filter_upwards [h, h1, h2, hY, ha.eventually_mem hU, hb.eventually_mem hU,
      N.eventually_before hl hb tendsto_const_nhds P.2 Q₀.2 hQ₀] with n k1 k2 k3 k4 k5 k6 k7
    rw [← k4.1] at k2 k3
    exact k1 _ k5 _ k6 k2 k3 k7.causal
  · filter_upwards [hray w (-x₀) hw.ne', (ht w).eventually t3, (ht w).snd_nhds.fst_nhds.eventually_mem t4]
      with τ h c1 c2
    obtain ⟨δ, h, ⟨-, c3⟩, c4⟩ := (h.and ((N.eventually_before_add P.2 hx₀ hx₀').and
      ((ht (-x₀)).snd_nhds.fst_nhds.eventually_mem t4))).exists
    rw [sub_eq_add_neg, ← smul_neg] at c3
    filter_upwards [h, hA ⟨_, c4⟩ c3, hQ₀', hY,
      N.eventually_before hl tendsto_const_nhds tendsto_const_nhds c2 Q₀.2 (c1 c2)] with n d1 d2 d3 d4 d5
    by_contra k
    rw [← d4.1] at k
    have n1 := N.sepTo_nonneg d1.2.1 d2
    have n2 := N.sepTo_neg d1.1 k fun k' => d3 (k'.trans d5.causal)
    linarith [d1.2.2.1 hw]
  · filter_upwards [hray w x₀ hw.ne] with τ h
    obtain ⟨δ, h, ⟨c3, -⟩, c4, c1⟩ := (h.and ((N.eventually_before_add P.2 hx₀ hx₀').and
      (((ht x₀).snd_nhds.fst_nhds.eventually_mem t4).and ((ht x₀).eventually t3)))).exists
    filter_upwards [h, hB ⟨_, c4⟩ c3, hQ₀', hY,
      N.eventually_before hl tendsto_const_nhds tendsto_const_nhds c4 Q₀.2 (c1 c4)] with n d1 d2 d3 d4 d5 k
    rw [← d4.1] at k
    have n1 := N.sepTo_nonneg d1.1 k
    have n2 := N.sepTo_neg d1.2.1 d2 fun k' => d3 (k'.trans d5.causal)
    linarith [d1.2.2.2 hw]

end Magnified

end PhysicalMemory
