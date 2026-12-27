module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import PhysicalMemory.Geometry.Estimate
public import PhysicalMemory.Geometry.Paths
public import PhysicalMemory.Geometry.Wave

/-!
# The geometry near a light ray

Lemma 7.1 of the geometry paper. Two numbers `μ n ≤ ν n` and a geodesic for every `n` give coordinates `(u, v, ζ)` of
the events close to a light ray along the geodesic. If `μ n` tends to zero, then the orders in these coordinates
converge to the order of a plane wave. The properties of the limit are derived from those of the orders, and no
variational problem has to be solved.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- The differences of the coordinates of two causally related events are almost not negative. -/
theorem increments_ge {μ ν x y f ε : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (ht : 0 ≤ μ * x + ν * y) (hf : f ≤ x * y)
    (hε : -(ε * |(ν * y - μ * x) / 2|) ≤ f) (hε0 : 0 ≤ ε) : -(ε * ν) ≤ x ∧ -(ε * μ) ≤ y := by
  constructor
  · by_contra h
    rw [not_le] at h
    have hx : x < 0 := h.trans_le (by simpa using mul_nonneg hε0 hν.le)
    have h1 : 0 < ν * y := by nlinarith
    have hy : 0 < y := pos_of_mul_pos_right h1 hν.le
    have h2 : |(ν * y - μ * x) / 2| ≤ ν * y := by rw [abs_le]; constructor <;> nlinarith
    have h3 : ε * |(ν * y - μ * x) / 2| ≤ ε * (ν * y) := by gcongr
    nlinarith
  · by_contra h
    rw [not_le] at h
    have hy : y < 0 := h.trans_le (by simpa using mul_nonneg hε0 hμ.le)
    have h1 : 0 < μ * x := by nlinarith
    have hx : 0 < x := pos_of_mul_pos_right h1 hμ.le
    have h2 : |(ν * y - μ * x) / 2| ≤ μ * x := by rw [abs_le]; constructor <;> nlinarith
    have h3 : ε * |(ν * y - μ * x) / 2| ≤ ε * (μ * x) := by gcongr
    nlinarith

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

/-- A sequence of geodesics, with the numbers that give the size of a region around each. -/
structure Magnified (C : RayChart E q) (A : F →L[ℝ] E) (v₀ : E) (ρ K : ℝ) where
  good : C.Good A v₀ ρ K
  θ : ℕ → E × E
  θ₀ : E × E
  μ : ℕ → ℝ
  ν : ℕ → ℝ
  ν₀ : ℝ
  β : ℝ
  tendsto_θ : Tendsto θ atTop (𝓝 θ₀)
  unit : ∀ n, C.g (θ n).1 (θ n).2 (θ n).2 = 1
  unit₀ : C.g θ₀.1 θ₀.2 θ₀.2 = 1
  mem₀ : θ₀ ∈ ball (extChartAt 𝓘(ℝ, E) q q, v₀) ρ
  μ_pos : ∀ n, 0 < μ n
  μ_le : ∀ n, μ n ≤ ν n
  tendsto_μ : Tendsto μ atTop (𝓝 0)
  tendsto_ν : Tendsto ν atTop (𝓝 ν₀)
  β_pos : 0 < β
  β_le : β ≤ ρ
  /-- The points that are not far from the geodesic have coordinates. -/
  cover : ∀ᶠ n in atTop, ∀ x : X, dist ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (θ n) 0)) x < 2 * β →
    ∃ s z, |s| < ρ ∧ ‖z‖ < ρ ∧ (extChartAt 𝓘(ℝ, E) q).symm (C.point A (θ n) s z) = x

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q R : ℝ × ℝ × F} {n : ℕ}

theorem ν_pos (n : ℕ) : 0 < N.ν n := (N.μ_pos n).trans_le (N.μ_le n)

/-- The unit for the displacements. -/
noncomputable def a (n : ℕ) : ℝ := √(N.μ n * N.ν n)

theorem a_pos (n : ℕ) : 0 < N.a n := Real.sqrt_pos.2 (mul_pos (N.μ_pos n) (N.ν_pos n))

theorem a_sq (n : ℕ) : N.a n ^ 2 = N.μ n * N.ν n := Real.sq_sqrt (mul_pos (N.μ_pos n) (N.ν_pos n)).le

theorem tendsto_a : Tendsto N.a atTop (𝓝 0) := by
  have h := (N.tendsto_μ.mul N.tendsto_ν).sqrt
  rwa [zero_mul, Real.sqrt_zero] at h

theorem ν₀_nonneg : 0 ≤ N.ν₀ := ge_of_tendsto N.tendsto_ν (.of_forall fun n => (N.ν_pos n).le)

/-- The time on the geodesic. -/
noncomputable def s (n : ℕ) (P : ℝ × ℝ × F) : ℝ := (N.ν n * P.2.1 - N.μ n * P.1) / 2

/-- The time. -/
noncomputable def t (n : ℕ) (P : ℝ × ℝ × F) : ℝ := (N.μ n * P.1 + N.ν n * P.2.1) / 2

/-- The event with the coordinates `(u, v, ζ)`, with the time counted from a common one. -/
noncomputable def event (n : ℕ) (P : ℝ × ℝ × F) : ℝ × X :=
  (N.t n P, (extChartAt 𝓘(ℝ, E) q).symm (C.point A (N.θ n) (N.s n P) (N.a n • P.2.2)))

/-- The arguments of the form for two events. -/
noncomputable def args (n : ℕ) (P Q : ℝ × ℝ × F) : Args E F :=
  ((N.θ n, (N.s n P, N.s n Q)), N.a n • (P.2.2, Q.2.2))

/-- The value of the form for two events. -/
noncomputable def val (n : ℕ) (P Q : ℝ × ℝ × F) : ℝ := C.form A (N.args n P Q) (P.2.2, Q.2.2) (P.2.2, Q.2.2)

/-- The function `S` of the paper. -/
theorem sq_sub_sq (h : N.args n P Q ∈ ball (C.base F v₀) ρ) :
    (N.t n Q - N.t n P) ^ 2 - dist (N.event n P).2 (N.event n Q).2 ^ 2 =
      N.a n ^ 2 * ((Q.1 - P.1) * (Q.2.1 - P.2.1) - N.val n P Q) := by
  have h1 : dist (N.event n P).2 (N.event n Q).2 ^ 2 = C.sqDist (C.points A (N.args n P Q)) := rfl
  have h2 := N.good.sq_mul h (N.unit n)
  have h3 : N.a n ^ 2 * N.val n P Q = C.sqDist (C.points A (N.args n P Q)) - (N.s n P - N.s n Q) ^ 2 := h2
  rw [h1, mul_sub, h3, a_sq]
  simp only [t, s]; ring

theorem causal_iff (h : N.args n P Q ∈ ball (C.base F v₀) ρ) : Causal (N.event n P) (N.event n Q) ↔
    0 ≤ N.μ n * (Q.1 - P.1) + N.ν n * (Q.2.1 - P.2.1) ∧ N.val n P Q ≤ (Q.1 - P.1) * (Q.2.1 - P.2.1) := by
  have h1 := N.sq_sub_sq h
  have h2 : (N.event n Q).1 - (N.event n P).1 = (N.μ n * (Q.1 - P.1) + N.ν n * (Q.2.1 - P.2.1)) / 2 := by
    simp only [event, t]; ring
  have h3 : N.t n Q - N.t n P = (N.event n Q).1 - (N.event n P).1 := rfl
  have h4 := pow_pos (N.a_pos n) 2
  have hd := dist_nonneg (x := (N.event n P).2) (y := (N.event n Q).2)
  rw [h3] at h1
  unfold Causal
  constructor
  · intro h
    refine ⟨by linarith, ?_⟩
    have : 0 ≤ N.a n ^ 2 * ((Q.1 - P.1) * (Q.2.1 - P.2.1) - N.val n P Q) := by rw [← h1]; nlinarith
    linarith [nonneg_of_mul_nonneg_right this h4]
  · rintro ⟨k1, k2⟩
    have : 0 ≤ N.a n ^ 2 * ((Q.1 - P.1) * (Q.2.1 - P.2.1) - N.val n P Q) := mul_nonneg h4.le (by linarith)
    exact abs_le_of_sq_le_sq' (by linarith) (by linarith) |>.2

theorem before_of (h : N.args n P Q ∈ ball (C.base F v₀) ρ) (ht : N.t n P ≤ N.t n Q)
    (hS : N.val n P Q < (Q.1 - P.1) * (Q.2.1 - P.2.1)) : Before (N.event n P) (N.event n Q) := by
  have h1 := N.sq_sub_sq h
  have h2 : 0 < N.a n ^ 2 * ((Q.1 - P.1) * (Q.2.1 - P.2.1) - N.val n P Q) :=
    mul_pos (pow_pos (N.a_pos n) 2) (by linarith)
  exact lt_of_pow_lt_pow_left₀ 2 (sub_nonneg.2 ht) (by change _ < (N.t n Q - N.t n P) ^ 2; linarith)

/-- The estimate for causally related events. -/
theorem increments (h : N.args n P Q ∈ ball (C.base F v₀) ρ) (hc : Causal (N.event n P) (N.event n Q)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : -(ε * |N.s n P - N.s n Q|) ≤ N.val n P Q) :
    -(ε * N.ν n) ≤ Q.1 - P.1 ∧ -(ε * N.μ n) ≤ Q.2.1 - P.2.1 := by
  obtain ⟨h1, h2⟩ := (N.causal_iff h).1 hc
  refine increments_ge (N.μ_pos n) (N.ν_pos n) h1 h2 ?_ hε0
  rw [abs_sub_comm] at hε
  convert hε using 4
  simp only [s]; ring

theorem lower (h : N.args n P Q ∈ ball (C.base F v₀) ρ) :
    -(K * ‖(P.2.2, Q.2.2)‖ ^ 2 * |N.s n P - N.s n Q|) ≤ N.val n P Q :=
  N.good.lower h (N.unit n) rfl

/-! ### The limit -/

/-- The domain of the coordinate `v` in the limit. -/
def dom : Set ℝ := {v | |N.ν₀ * v| < N.β}

/-- The arguments of the form in the limit. -/
noncomputable def args₀ (v v' : ℝ) : Args E F := ((N.θ₀, (N.ν₀ * v / 2, N.ν₀ * v' / 2)), 0)

theorem args₀_mem {v v' : ℝ} (hv : v ∈ N.dom) (hv' : v' ∈ N.dom) : N.args₀ v v' ∈ ball (C.base F v₀) ρ := by
  have h1 : ∀ {v}, v ∈ N.dom → |N.ν₀ * v / 2| < ρ := fun {v} hv => by
    rw [abs_div, abs_two]; have : |N.ν₀ * v| < N.β := hv; linarith [N.β_le, abs_nonneg (N.ν₀ * v)]
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, args₀, Real.dist_0_eq_abs, dist_self]
  refine ⟨⟨?_, h1 hv, h1 hv'⟩, N.good.pos⟩
  have := N.mem₀
  rwa [mem_ball, Prod.dist_eq, max_lt_iff] at this

theorem tendsto_args {l : Filter ℕ} (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 Q)) : Tendsto (fun n => N.args n (p n) (p' n)) l (𝓝 (N.args₀ P.2.1 Q.2.1)) := by
  have lim : ∀ {p : ℕ → ℝ × ℝ × F} {P}, Tendsto p l (𝓝 P) →
      Tendsto (fun n => N.s n (p n)) l (𝓝 (N.ν₀ * P.2.1 / 2)) := by
    intro p P hp
    have h1 := (((N.tendsto_ν.mono_left hl).mul (hp.snd_nhds.fst_nhds)).sub
      ((N.tendsto_μ.mono_left hl).mul hp.fst_nhds)).div_const 2
    simpa [s] using h1
  have h2 := (N.tendsto_a.mono_left hl).smul (hp.snd_nhds.snd_nhds.prodMk_nhds hp'.snd_nhds.snd_nhds)
  rw [zero_smul] at h2
  exact ((N.tendsto_θ.mono_left hl).prodMk_nhds ((lim hp).prodMk_nhds (lim hp'))).prodMk_nhds h2

theorem flat_aux {v : ℝ} (hv : v ∈ N.dom) (z : F) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : (ℝ × ℝ) × (F × F) in
    𝓝 ((v, v), (z, z)), N.args₀ x.1.1 x.1.2 ∈ ball (C.base F v₀) ρ ∧ x.1.1 ∈ N.dom ∧
      |C.form A (N.args₀ x.1.1 x.1.2) x.2 x.2 - C.form A (N.args₀ x.1.1 x.1.1) x.2 x.2| ≤ ε * |x.1.1 - x.1.2| := by
  have hν := N.ν₀_nonneg
  have h1 := N.good.slow (N.args₀_mem hv hv) N.unit₀ z (ε := ε / (N.ν₀ + 1)) (by positivity)
  have h2 : Tendsto (fun x : (ℝ × ℝ) × (F × F) => (N.args₀ x.1.1 x.1.2, x.2)) (𝓝 ((v, v), (z, z)))
      (𝓝 (N.args₀ v v, (z, z))) := by
    have k : Continuous fun x : (ℝ × ℝ) × (F × F) => (N.args₀ x.1.1 x.1.2, x.2) := by unfold args₀; fun_prop
    exact k.tendsto _
  have h3 : ∀ᶠ x : (ℝ × ℝ) × (F × F) in 𝓝 ((v, v), (z, z)), x.1.1 ∈ N.dom :=
    (isOpen_lt (by fun_prop : Continuous fun x : (ℝ × ℝ) × (F × F) => |N.ν₀ * x.1.1|) continuous_const).mem_nhds hv
  filter_upwards [h2.eventually h1, h3] with x hx hx'
  refine ⟨hx.1, hx', hx.2.trans ?_⟩
  have k1 : N.ν₀ * x.1.1 / 2 - N.ν₀ * x.1.2 / 2 = N.ν₀ / 2 * (x.1.1 - x.1.2) := by ring
  have k2 : (0 : ℝ) < N.ν₀ + 1 := by linarith
  simp only [args₀, k1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ N.ν₀ / 2)]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ k2]
  nlinarith

theorem diag_nonneg {v : ℝ} (h : N.args₀ v v ∈ ball (C.base F v₀) ρ) (w : F × F) : 0 ≤ C.form A (N.args₀ v v) w w := by
  have := N.good.diag_nonneg (a := 0) (w := w) (by rw [zero_smul]; exact h) N.unit₀
  rwa [zero_smul] at this

theorem ordConnected_dom : N.dom.OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have h1 := abs_lt.1 (show |N.ν₀ * x| < N.β from hx)
  have h2 := abs_lt.1 (show |N.ν₀ * y| < N.β from hy)
  have h3 := mul_le_mul_of_nonneg_left hz.1 N.ν₀_nonneg
  have h4 := mul_le_mul_of_nonneg_left hz.2 N.ν₀_nonneg
  change |N.ν₀ * z| < N.β
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The limits of the forms. -/
noncomputable def wave : WaveForm F where
  dom := N.dom
  form v v' := C.form A (N.args₀ v v')
  isOpen_dom := isOpen_lt (by fun_prop) continuous_const
  ordConnected := N.ordConnected_dom
  continuousOn x hx := by
    have h1 : Continuous fun x : ℝ × ℝ => N.args₀ x.1 x.2 := by unfold args₀; fun_prop
    exact (ContinuousAt.comp (g := C.form A) (f := fun x : ℝ × ℝ => N.args₀ x.1 x.2)
      (N.good.contDiffAt _ (N.args₀_mem hx.1 hx.2)).continuousAt h1.continuousAt).continuousWithinAt
  near v hv v' hv' := N.good.near _ (N.args₀_mem hv hv')
  diag_nonneg v hv := N.diag_nonneg (N.args₀_mem hv hv)
  diag_eq_zero v hv z := by
    have := N.good.diag_eq_zero (a := 0) (z := z) (by rw [zero_smul]; exact N.args₀_mem hv hv) N.unit₀
    rwa [zero_smul] at this
  flat v hv z ε hε := by
    filter_upwards [N.flat_aux hv z hε] with x ⟨_, h2, h3⟩
    linarith [(abs_le.1 h3).1, N.diag_nonneg (N.args₀_mem h2 h2) x.2]
  flat_diag v hv z ε hε := by
    have k : Tendsto (fun x : ℝ × ℝ => (x, (z, z))) (𝓝 (v, v)) (𝓝 ((v, v), (z, z))) :=
      (by fun_prop : Continuous _).tendsto _
    filter_upwards [k.eventually (N.flat_aux hv z hε)] with x ⟨_, h2, h3⟩
    have h4 := N.good.diag_eq_zero (a := 0) (z := z) (by rw [zero_smul]; exact N.args₀_mem h2 h2) N.unit₀
    rw [zero_smul] at h4
    change C.form A (N.args₀ x.1 x.1) _ _ = 0 at h4
    simp only [h4, sub_zero] at h3
    exact (abs_le.1 h3).2
  lower a ha b hb B := by
    have hK := N.good.bound_nonneg
    have hν := N.ν₀_nonneg
    refine ⟨K * B ^ 2 * (N.ν₀ / 2), by positivity, fun v hv v' hv' w hw => ?_⟩
    have ho := N.ordConnected_dom
    have h1 := N.good.lower (N.args₀_mem (ho.out ha hb hv) (ho.out ha hb hv')) N.unit₀ (a := 0) (w := w)
      (by rw [zero_smul]; rfl)
    refine le_trans ?_ h1
    have k1 : N.ν₀ * v / 2 - N.ν₀ * v' / 2 = N.ν₀ / 2 * (v - v') := by ring
    simp only [args₀, k1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ N.ν₀ / 2)]
    rw [neg_le_neg_iff, ← mul_assoc]
    gcongr

theorem tendsto_val {l : Filter ℕ} (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 Q)) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) :
    Tendsto (fun n => N.val n (p n) (p' n)) l (𝓝 (N.wave.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (P.2.2, Q.2.2))) := by
  have h1 := (N.good.contDiffAt _ (N.args₀_mem hP hQ)).continuousAt.tendsto.comp (N.tendsto_args hl hp hp')
  have h2 := hp.snd_nhds.snd_nhds.prodMk_nhds hp'.snd_nhds.snd_nhds
  have h3 : Continuous fun x : (F × F →L[ℝ] F × F →L[ℝ] ℝ) × (F × F) => x.1 x.2 x.2 :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  exact (h3.tendsto _).comp (h1.prodMk_nhds h2)

theorem eventually_mem {l : Filter ℕ} (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 Q)) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) :
    ∀ᶠ n in l, N.args n (p n) (p' n) ∈ ball (C.base F v₀) ρ :=
  (N.tendsto_args hl hp hp').eventually_mem (isOpen_ball.mem_nhds (N.args₀_mem hP hQ))

/-- Limits of causally related events are causally related. -/
theorem le_of_causal {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 Q)) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom)
    (h : ∀ᶠ n in l, Causal (N.event n (p n)) (N.event n (p' n))) : N.wave.Le P Q := by
  have hm := N.eventually_mem hl hp hp' hP hQ
  have hμ := N.tendsto_μ.mono_left hl
  have hν := N.tendsto_ν.mono_left hl
  have hu := hp'.fst_nhds.sub hp.fst_nhds
  have hv := hp'.snd_nhds.fst_nhds.sub hp.snd_nhds.fst_nhds
  have hw : Tendsto (fun n => ((p n).2.2, (p' n).2.2)) l (𝓝 (P.2.2, Q.2.2)) :=
    hp.snd_nhds.snd_nhds.prodMk_nhds hp'.snd_nhds.snd_nhds
  have h1 : P.2.1 ≤ Q.2.1 := by
    have k1 : Tendsto (fun n => -(K * ‖((p n).2.2, (p' n).2.2)‖ ^ 2 * N.μ n)) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := K)).mul (hw.norm.pow 2)).mul hμ |>.neg
    refine sub_nonneg.1 (le_of_tendsto_of_tendsto k1 hv ?_)
    filter_upwards [hm, h] with n a1 a2
    exact (N.increments a1 a2 (by have := N.good.bound_nonneg; positivity) (N.lower a1)).2
  have h2 : 0 ≤ N.wave.sep P Q := by
    refine ge_of_tendsto ((hu.mul hv).sub (N.tendsto_val hl hp hp' hP hQ)) ?_
    filter_upwards [hm, h] with n a1 a2
    linarith [((N.causal_iff a1).1 a2).2]
  refine ⟨h1, h2, fun hv0 => ?_⟩
  have hz : P.2.2 = Q.2.2 := by
    have k1 := h2
    rw [WaveForm.sep, ← hv0, sub_self, mul_zero, zero_sub] at k1
    have k2 := N.wave.le_diag (v := P.2.1) hP (P.2.2, Q.2.2)
    have k3 : ‖P.2.2 - Q.2.2‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k3))
  have key : ∀ ε > 0, -(ε * N.ν₀) ≤ Q.1 - P.1 := fun ε hε => by
    have k1 := (N.tendsto_args hl hp hp').prodMk_nhds hw
    rw [← hv0, ← hz] at k1
    refine le_of_tendsto_of_tendsto (hν.const_mul ε).neg hu ?_
    filter_upwards [hm, h, k1.eventually (N.good.slow (N.args₀_mem hP hP) N.unit₀ P.2.2 hε)] with n a1 a2 a3
    refine (N.increments a1 a2 hε.le ?_).1
    have b1 := N.good.diag_nonneg (RayChart.Good.mem_diag a1) (N.unit n)
    have b2 := (abs_le.1 a3.2).1
    change 0 ≤ C.form A ((N.θ n, (N.s n (p n), N.s n (p n))), N.a n • ((p n).2.2, (p' n).2.2)) _ _ at b1
    change -(ε * |N.s n (p n) - N.s n (p' n)|) ≤ N.val n (p n) (p' n) - C.form A
      ((N.θ n, (N.s n (p n), N.s n (p n))), N.a n • ((p n).2.2, (p' n).2.2)) ((p n).2.2, (p' n).2.2)
      ((p n).2.2, (p' n).2.2) at b2
    linarith
  by_contra k
  have k1 := key ((P.1 - Q.1) / (2 * (N.ν₀ + 1))) (div_pos (by linarith) (by linarith [N.ν₀_nonneg]))
  have k2 : (P.1 - Q.1) / (2 * (N.ν₀ + 1)) * N.ν₀ ≤ (P.1 - Q.1) / 2 := by
    have := N.ν₀_nonneg
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  linarith

/-- Strictly related points are limits of strictly related events. -/
theorem eventually_before {l : Filter ℕ} (hl : l ≤ atTop) {p p' : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P))
    (hp' : Tendsto p' l (𝓝 Q)) (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) (h : N.wave.Before P Q) :
    ∀ᶠ n in l, Before (N.event n (p n)) (N.event n (p' n)) := by
  have hm := N.eventually_mem hl hp hp' hP hQ
  have hm' := N.eventually_mem hl hp' hp hQ hP
  have h1 : ∀ᶠ n in l, 0 < ((p' n).1 - (p n).1) * ((p' n).2.1 - (p n).2.1) - N.val n (p n) (p' n) :=
    (((hp'.fst_nhds.sub hp.fst_nhds).mul (hp'.snd_nhds.fst_nhds.sub hp.snd_nhds.fst_nhds)).sub
      (N.tendsto_val hl hp hp' hP hQ)).eventually_const_lt h.2
  by_contra hcon
  -- otherwise the times are in the wrong order infinitely often
  let S : Set ℕ := {n | N.t n (p' n) < N.t n (p n)}
  have h2 : ∃ᶠ n in l, n ∈ S := fun k => hcon (by
    filter_upwards [hm, h1, k] with n a1 a2 a3
    exact N.before_of a1 (not_lt.1 a3) (by linarith))
  have h3 : (l ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 h2
  have h4 : ∀ᶠ n in l ⊓ 𝓟 S, Causal (N.event n (p' n)) (N.event n (p n)) := by
    filter_upwards [mem_inf_of_left hm, mem_inf_of_left h1, mem_inf_of_right (mem_principal_self S)] with n a1 a2 a3
    have b1 := N.sq_sub_sq a1
    have b2 : 0 < N.a n ^ 2 * (((p' n).1 - (p n).1) * ((p' n).2.1 - (p n).2.1) - N.val n (p n) (p' n)) :=
      mul_pos (pow_pos (N.a_pos n) 2) a2
    have b3 : N.t n (p' n) < N.t n (p n) := a3
    unfold Causal
    rw [dist_comm]
    change _ ≤ N.t n (p n) - N.t n (p' n)
    exact (lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)).le
  have h5 := N.le_of_causal (inf_le_left.trans hl) (hp'.mono_left inf_le_left) (hp.mono_left inf_le_left) hQ hP h4
  exact absurd h5.1 (not_le.2 h.1)

theorem trans (hP : P.2.1 ∈ N.dom) (hQ : Q.2.1 ∈ N.dom) (hR : R.2.1 ∈ N.dom) (h : N.wave.Le P Q)
    (h' : N.wave.Le Q R) : N.wave.Le P R := by
  let P' : N.wave.Point := ⟨P, hP⟩
  let R' : N.wave.Point := ⟨R, hR⟩
  suffices (P', R') ∈ {x : N.wave.Point × N.wave.Point | N.wave.Le x.1 x.2} from this
  refine WaveForm.isClosed_le.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  rw [nhds_prod_eq, mem_prod_iff] at hU
  obtain ⟨U₁, h1, U₂, h2, h12⟩ := hU
  rw [WaveForm.isInducing_val.nhds_eq_comap] at h1 h2
  obtain ⟨V₁, h1, h1'⟩ := mem_comap.1 h1
  obtain ⟨V₂, h2, h2'⟩ := mem_comap.1 h2
  obtain ⟨P₁, a1, a2, a3⟩ := h.exists_before_left hP h1
  obtain ⟨R₁, b1, b2, b3⟩ := h'.exists_before_right hQ hR h2
  refine ⟨(⟨P₁, a2⟩, ⟨R₁, b2⟩), h12 ⟨h1' a1, h2' b1⟩, ?_⟩
  refine N.le_of_causal le_rfl (tendsto_const_nhds (x := P₁)) (tendsto_const_nhds (x := R₁)) a2 b2 ?_
  filter_upwards [N.eventually_before le_rfl tendsto_const_nhds tendsto_const_nhds a2 hQ a3,
    N.eventually_before le_rfl tendsto_const_nhds tendsto_const_nhds hQ b2 b3] with n c1 c2
  exact (c1.trans c2).causal

end Magnified

end PhysicalMemory
