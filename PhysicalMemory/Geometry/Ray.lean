module

public import PhysicalMemory.Geometry.LocalMax
public import PhysicalMemory.Geometry.Noncut

/-!
# Probes of a collapse to a light ray

Proposition 3 of `notes/CUTPOINTS.md`. Suppose that a region of events collapses to a light ray and not to a point. At
each event `z` of the region one light ray is sent to a line on which only the coordinate `u` changes. If `y` is an
event at which two light rays from `z` meet again, then this ray also leads to `y`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Module Bundle

section Second

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {b : V}

/-- The error of the linear approximation is at most quadratic, uniformly in the point. -/
theorem exists_taylor_bound (h : ContDiffAt ℝ 2 f b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : V × V in 𝓝 (b, b),
    |f x.2 - f x.1 - fderiv ℝ f x.1 (x.2 - x.1)| ≤ C * ‖x.2 - x.1‖ ^ 2 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) b := h.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (h.eventually (by simp)))
  refine ⟨K, K.2, ?_⟩
  filter_upwards [prod_mem_nhds (ball_mem_nhds b hr) (ball_mem_nhds b hr)] with x hx
  have hs : segment ℝ x.1 x.2 ⊆ ball b r := (convex_ball b r).segment_subset hx.1 hx.2
  have k := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f x.1)
    (C := K * ‖x.2 - x.1‖) (s := segment ℝ x.1 x.2)
    (fun y hy => by
      have k1 : ContDiffAt ℝ 2 f y := (hr' (hs hy)).2
      exact k1.differentiableAt (by norm_num)) (fun y hy => by
      have k1 := hK.norm_sub_le (hr' (hs hy)).1 (hr' hx.1).1
      refine k1.trans ?_
      gcongr
      obtain ⟨c, hc, rfl⟩ := (segment_eq_image' ℝ x.1 x.2).subset hy
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hc.2)
    (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs] at k
  exact k.trans_eq (by ring)

/-- Three points close to `b` whose second difference is a multiple `-(μ * B)` of a direction in which `f` does not
increase. If the second difference of `f` is at most `-(μ * B)`, then `B` is small compared with the squares of the
distances between the points. -/
theorem exists_second_difference (h : ContDiffAt ℝ 2 f b) {e : V} (he : fderiv ℝ f b e ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Filter ℕ) [l.NeBot] (p₀ p₁ p₂ : ℕ → V) (μ : ℕ → ℝ) (B D : ℝ), Tendsto p₀ l (𝓝 b) →
      Tendsto p₁ l (𝓝 b) → Tendsto p₂ l (𝓝 b) → (∀ n, 0 < μ n) → 0 ≤ B →
      (∀ n, (p₁ n - p₀ n) + (p₂ n - p₀ n) = -(μ n * B) • e) →
      (∀ᶠ n in l, ‖p₁ n - p₀ n‖ ^ 2 ≤ D * μ n ∧ ‖p₂ n - p₀ n‖ ^ 2 ≤ D * μ n) →
      (∀ᶠ n in l, μ n * B + f (p₁ n) + f (p₂ n) - 2 * f (p₀ n) ≤ 0) → B ≤ C * D := by
  obtain ⟨C, hC, h1⟩ := exists_taylor_bound h
  refine ⟨4 * C, by positivity, fun l _ p₀ p₁ p₂ μ B D a₀ a₁ a₂ hμ hB hsum hD hle => ?_⟩
  have h2 : Tendsto (fun n => fderiv ℝ f (p₀ n) e) l (𝓝 (fderiv ℝ f b e)) :=
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.tendsto _).comp
      (((h.fderiv_right (m := 1) (by norm_num)).continuousAt.tendsto).comp a₀)
  obtain ⟨n, k1, k2, k3, k4, k5⟩ := ((a₀.prodMk_nhds a₁).eventually h1 |>.and <|
    (a₀.prodMk_nhds a₂).eventually h1 |>.and <| hD.and <| hle.and <|
    h2.eventually_lt_const (he.trans_lt (by norm_num : (0 : ℝ) < 1 / 2))).exists
  simp only at k1 k2
  have e1 : fderiv ℝ f (p₀ n) (p₁ n - p₀ n) + fderiv ℝ f (p₀ n) (p₂ n - p₀ n) =
      -(μ n * B) * fderiv ℝ f (p₀ n) e := by
    rw [← map_add, hsum, map_smul, smul_eq_mul]
  have m1 := mul_le_mul_of_nonneg_left k3.1 hC
  have m2 := mul_le_mul_of_nonneg_left k3.2 hC
  have m3 : μ n * B * fderiv ℝ f (p₀ n) e ≤ μ n * B * (1 / 2) :=
    mul_le_mul_of_nonneg_left k5.le (mul_nonneg (hμ n).le hB)
  have k1 := (abs_le.1 k1).1
  have k2 := (abs_le.1 k2).1
  have k6 : μ n * (B - 4 * C * D) ≤ 0 := by nlinarith
  linarith [nonpos_of_mul_nonpos_right k6 (hμ n)]

end Second

/-- Two null lines from `P` in different directions. Close to `P` there are points strictly before one point on each of
them that are displaced in opposite directions, and the sum of their first coordinates is larger than that of `P` by an
amount of first order. -/
theorem WaveForm.exists_corner {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WaveForm F}
    {P Q Q' : ℝ × ℝ × F}
    (hP : P.2.1 ∈ m.dom) (hQ : Q.2.1 ∈ m.dom) (hv : P.2.1 < Q.2.1) (he : Q'.2.1 = Q.2.1) (hne : Q ≠ Q')
    (h : m.sep P Q = 0) (h' : m.sep P Q' = 0) : ∃ (ξ : F) (κ M : ℝ), 0 < κ ∧ 0 ≤ M ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ a a' : ℝ,
      |a| ≤ M * r ∧ |a'| ≤ M * r ∧ κ * r - M * r ^ 2 ≤ a + a' ∧ m.Before (P.1 + a, P.2.1, P.2.2 + r • ξ) Q ∧
      m.Before (P.1 + a', P.2.1, P.2.2 + -(r • ξ)) Q' := by
  set Δ := Q.2.1 - P.2.1 with hΔ
  have hΔ0 : 0 < Δ := sub_pos.2 hv
  have hη : Q'.2.2 - Q.2.2 ≠ 0 := fun k => hne (by
    have k1 : Q'.2 = Q.2 := Prod.ext he (sub_eq_zero.1 k)
    have k2 : (Q.1 - P.1) * Δ = (Q'.1 - P.1) * Δ := by
      simp only [WaveForm.sep, k1] at h h'; rw [hΔ]; linarith
    exact Prod.ext (by linarith [mul_right_cancel₀ hΔ0.ne' k2]) k1.symm)
  set η := Q'.2.2 - Q.2.2 with hηd
  set q := m.form P.2.1 Q.2.1 (-η, 0) (-η, 0) with hq
  set L := m.lin₁ P Q (-η) with hL
  set L' := m.lin₁ P Q' (-η) with hL'
  have hκ : 0 < L' - L := by
    have k1 := mixed_le hP hQ η
    have k2 : 0 < ‖η‖ ^ 2 := pow_pos (norm_pos_iff.2 hη) 2
    have k3 : L' - L = -(m.form P.2.1 Q.2.1 (η, 0) (0, η) + m.form P.2.1 Q.2.1 (0, η) (η, 0)) := by
      have e1 : (P.2.2, Q'.2.2) = (P.2.2, Q.2.2) + ((0 : F), η) := by simp [hηd]
      have e2 : ((-η, 0) : F × F) = -(η, 0) := by simp
      simp only [hL, hL', lin₁, he, e1, e2, map_add, map_neg, add_apply, neg_apply]; ring
    linarith
  have lin_smul : ∀ (R : ℝ × ℝ × F) (c : ℝ) (w : F), m.lin₁ P R (c • w) = c * m.lin₁ P R w := fun R c w => by
    have e : ((c • w, 0) : F × F) = c • (w, 0) := by simp
    simp only [lin₁, e, map_smul, smul_apply, smul_eq_mul]; ring
  have q_smul : ∀ (c : ℝ), m.form P.2.1 Q.2.1 (c • -η, 0) (c • -η, 0) = c ^ 2 * q := fun c => by
    have e : ((c • -η, 0) : F × F) = c • (-η, 0) := by simp
    simp only [hq, e, map_smul, smul_apply, smul_eq_mul]; ring
  have key : ∀ R : ℝ × ℝ × F, R.2.1 = Q.2.1 → m.sep P R = 0 → ∀ r c : ℝ, 0 < r →
      m.Before (P.1 + ((-(c * m.lin₁ P R (-η)) - c ^ 2 * q) / Δ - r ^ 2), P.2.1, P.2.2 + c • -η) R := by
    intro R hR hs r c hr
    refine ⟨by change P.2.1 < R.2.1; rw [hR]; exact hv, ?_⟩
    rw [m.sep_move₁, hs, hR, lin_smul, q_smul, ← hΔ]
    have e : (P.1 + ((-(c * m.lin₁ P R (-η)) - c ^ 2 * q) / Δ - r ^ 2) - P.1) * Δ =
        -(c * m.lin₁ P R (-η)) - c ^ 2 * q - r ^ 2 * Δ := by field_simp; ring
    rw [e]
    have := mul_pos (pow_pos hr 2) hΔ0
    linarith
  refine ⟨-η, (L' - L) / Δ, |L| / Δ + |L'| / Δ + 2 * (|q| / Δ) + 2, div_pos hκ hΔ0, by positivity, fun r hr => ?_⟩
  have r1 : r ^ 2 ≤ r := by nlinarith [hr.1, hr.2]
  have b1 : ∀ x y : ℝ, |x| / Δ ≤ y → |x / Δ| ≤ y := fun x y k => by rwa [abs_div, abs_of_pos hΔ0]
  have bd : ∀ x : ℝ, |x| ≤ |L| ∨ |x| ≤ |L'| → |(r * x - r ^ 2 * q) / Δ - r ^ 2| ≤
      (|L| / Δ + |L'| / Δ + 2 * (|q| / Δ) + 2) * r := fun x hx => by
    have e : (r * x - r ^ 2 * q) / Δ - r ^ 2 = r * (x / Δ) - r ^ 2 * (q / Δ) - r ^ 2 := by ring
    have c0 : |x / Δ| ≤ |L| / Δ + |L'| / Δ := b1 _ _ (by
      rw [← add_div]; gcongr
      rcases hx with k | k <;> linarith [abs_nonneg L, abs_nonneg L'])
    have c1 : |q / Δ| = |q| / Δ := by rw [abs_div, abs_of_pos hΔ0]
    have c2 : (0 : ℝ) ≤ |q| / Δ := by positivity
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_pos hr.1, abs_of_pos (pow_pos hr.1 2), c1]
    nlinarith [mul_le_mul_of_nonneg_left c0 hr.1.le, mul_le_mul_of_nonneg_right r1 c2, mul_nonneg hr.1.le c2]
  refine ⟨_, (r * L' - r ^ 2 * q) / Δ - r ^ 2, ?_, ?_, ?_, key Q rfl h r r hr.1, ?_⟩
  · have := bd (-L) (.inl (abs_neg L).le)
    rwa [mul_neg] at this
  · exact bd L' (.inr le_rfl)
  · have c2 : -(|q| / Δ) ≤ -(q / Δ) := neg_le_neg (div_le_div_of_nonneg_right (le_abs_self q) hΔ0.le)
    have c3 : (0 : ℝ) ≤ |L| / Δ := by positivity
    have c4 : (0 : ℝ) ≤ |L'| / Δ := by positivity
    have e : (-(r * L) - r ^ 2 * q) / Δ - r ^ 2 + ((r * L' - r ^ 2 * q) / Δ - r ^ 2) =
        (L' - L) / Δ * r + 2 * r ^ 2 * (-(q / Δ)) - 2 * r ^ 2 := by ring
    change _ ≤ (-(r * L) - r ^ 2 * q) / Δ - r ^ 2 + ((r * L' - r ^ 2 * q) / Δ - r ^ 2)
    rw [e]
    have r2 : 0 < r ^ 2 := pow_pos hr.1 2
    nlinarith [mul_le_mul_of_nonneg_left c2 r2.le, mul_nonneg c3 r2.le, mul_nonneg c4 r2.le]
  · have k := key Q' he h' r (-r) hr.1
    simpa only [neg_mul, neg_neg, neg_sq, neg_smul, ← hL'] using k

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X W : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace W]
  [ChartedSpace E' W] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {l : Ultrafilter ℕ} {P : ℝ × ℝ × F}

/-- The limit geodesic. -/
noncomputable def place (s : ℝ) : X := (extChartAt 𝓘(ℝ, E) q).symm (C.axis N.θ₀ s)

/-- The limit of the events with the coordinate `v`. -/
noncomputable def limit (v : ℝ) : ℝ × X := (N.ν₀ * v / 2, N.place (N.ν₀ * v / 2))

theorem abs_lt_of_mem_dom {v : ℝ} (hv : v ∈ N.dom) : |N.ν₀ * v / 2| < ρ := by
  rw [abs_div, abs_two]; have : |N.ν₀ * v| < N.β := hv; linarith [N.β_le, abs_nonneg (N.ν₀ * v)]

theorem mem_point {s : ℝ} (hs : |s| < ρ) :
    (N.θ₀, (s, (0 : F))) ∈ ball (((extChartAt 𝓘(ℝ, E) q q, v₀), 0) : (E × E) × (ℝ × F)) ρ := by
  have := N.mem₀
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, Prod.fst_zero, Prod.snd_zero, dist_self, Real.dist_0_eq_abs] at this ⊢
  exact ⟨this, hs, N.good.pos⟩

theorem dist_place {s s' : ℝ} (hs : |s| < ρ) (hs' : |s'| < ρ) : dist (N.place s) (N.place s') = |s - s'| := by
  have hm : (((N.θ₀, (s, s')), 0) : Args E F) ∈ ball (C.base F v₀) ρ := by
    have := N.mem₀
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, dist_self] at this ⊢
    exact ⟨⟨this, hs, hs'⟩, N.good.pos⟩
  have k := N.good.sqDist_eq _ hm N.unit₀
  simp only [map_zero, add_zero] at k
  have e : C.sqDist (C.points A ((N.θ₀, (s, s')), 0)) = dist (N.place s) (N.place s') ^ 2 := by
    simp only [RayChart.sqDist, RayChart.points, Prod.fst_zero, Prod.snd_zero, RayChart.point_zero, place]
  rw [e] at k
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 (by rw [k, sq_abs])

theorem tendsto_event (hl : (l : Filter ℕ) ≤ atTop) {p : ℕ → ℝ × ℝ × F} (hp : Tendsto p l (𝓝 P)) (hP : P.2.1 ∈ N.dom) :
    Tendsto (fun n => (N.θ n, (N.s n (p n), N.a n • (p n).2.2))) l (𝓝 (N.θ₀, (N.ν₀ * P.2.1 / 2, 0))) ∧
      Tendsto (fun n => N.event n (p n)) l (𝓝 (N.limit P.2.1)) := by
  have k1 := (N.tendsto_ν.mono_left hl).mul hp.snd_nhds.fst_nhds
  have k2 := (N.tendsto_μ.mono_left hl).mul hp.fst_nhds
  have k3 := (N.tendsto_a.mono_left hl).smul hp.snd_nhds.snd_nhds
  rw [zero_mul] at k2
  rw [zero_smul] at k3
  have hs : Tendsto (fun n => N.s n (p n)) l (𝓝 (N.ν₀ * P.2.1 / 2)) := by simpa [s] using (k1.sub k2).div_const 2
  have ht : Tendsto (fun n => N.t n (p n)) l (𝓝 (N.ν₀ * P.2.1 / 2)) := by simpa [t] using (k2.add k1).div_const 2
  have h1 := (N.tendsto_θ.mono_left hl).prodMk_nhds (hs.prodMk_nhds k3)
  refine ⟨h1, ht.prodMk_nhds ?_⟩
  obtain ⟨h2, h3⟩ := N.good.point _ (N.mem_point (N.abs_lt_of_mem_dom hP))
  have h4 := (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) q).continuousAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds (C.subset h3))
  have h5 := h4.tendsto.comp (h2.continuousAt.tendsto.comp h1)
  simp only [RayChart.point_zero] at h5
  exact h5

/-- The distance to a place that the limit geodesic reaches by a shortest path, close to an interior point of this path,
in the coordinates of the magnified region. -/
theorem exists_distance [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] (hS : ShortestPaths X)
    (hN : NonBranching X) {s₁ s₀ τ : ℝ} {w : X} (h1 : |s₁| < ρ) (h0 : |s₀| < ρ) (hs : s₁ < s₀) (hτ : s₀ < τ)
    (e1 : dist (N.place s₁) w = τ - s₁) (e0 : dist (N.place s₀) w = τ - s₀) :
    ∃ f : ((E × E) × (ℝ × F)) × E → ℝ, ContDiffAt ℝ 2 f ((N.θ₀, (s₀, 0)), extChartAt 𝓘(ℝ, E) w w) ∧
      fderiv ℝ f ((N.θ₀, (s₀, 0)), extChartAt 𝓘(ℝ, E) w w) ((0, (1, 0)), 0) ≤ 0 ∧
      ∀ θ s z, ∀ w' ∈ (extChartAt 𝓘(ℝ, E) w).source, f ((θ, (s, z)), extChartAt 𝓘(ℝ, E) w w') =
        dist ((extChartAt 𝓘(ℝ, E) q).symm (C.point A θ s z)) w' := by
  have : IsManifold 𝓘(ℝ, E) 2 X := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have d10 : dist (N.place s₁) (N.place s₀) = s₀ - s₁ := by
    rw [N.dist_place h1 h0, abs_sub_comm, abs_of_pos (sub_pos.2 hs)]
  have hsm : SmoothDist E (N.place s₀) w := smoothDist_of_between hS hN (a := N.place s₁)
    (dist_pos.1 (by rw [d10]; linarith)) (dist_pos.1 (by rw [e0]; linarith)) (by rw [e1, d10, e0]; ring)
  obtain ⟨p1, p2⟩ := N.good.point _ (N.mem_point h0)
  simp only [RayChart.point_zero] at p2
  have hsrc : N.place s₀ ∈ (extChartAt 𝓘(ℝ, E) q).source := (extChartAt 𝓘(ℝ, E) q).map_target (C.subset p2)
  have hco : extChartAt 𝓘(ℝ, E) q (N.place s₀) = C.axis N.θ₀ s₀ := (extChartAt 𝓘(ℝ, E) q).right_inv (C.subset p2)
  have g1 := (smoothDist_iff hsrc (mem_extChartAt_source (I := 𝓘(ℝ, E)) w)).1 hsm
  rw [hco] at g1
  set b : ((E × E) × (ℝ × F)) × E := ((N.θ₀, (s₀, 0)), extChartAt 𝓘(ℝ, E) w w) with hb
  let P (x : ((E × E) × (ℝ × F)) × E) : E × E := (C.point A x.1.1 x.1.2.1 x.1.2.2, x.2)
  let f (x : ((E × E) × (ℝ × F)) × E) : ℝ := √(chartSq E q w (P x))
  have hP : ContDiffAt ℝ 2 P b := by
    refine ContDiffAt.prodMk ?_ contDiffAt_snd
    exact ContDiffAt.comp (g := fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2)
      (f := fun x : ((E × E) × (ℝ × F)) × E => x.1) b p1 contDiffAt_fst
  have hPb : P b = (C.axis N.θ₀ s₀, extChartAt 𝓘(ℝ, E) w w) := by simp only [P, hb, RayChart.point_zero]
  have ew : (extChartAt 𝓘(ℝ, E) w).symm (extChartAt 𝓘(ℝ, E) w w) = w := extChartAt_to_inv (I := 𝓘(ℝ, E)) w
  have hval : ∀ θ s z, ∀ w' ∈ (extChartAt 𝓘(ℝ, E) w).source, f ((θ, (s, z)), extChartAt 𝓘(ℝ, E) w w') =
      dist ((extChartAt 𝓘(ℝ, E) q).symm (C.point A θ s z)) w' := fun θ s z w' hw' => by
    simp only [f, P, chartSq, (extChartAt 𝓘(ℝ, E) w).left_inv hw']
    exact Real.sqrt_sq dist_nonneg
  have hf : ContDiffAt ℝ 2 f b := by
    refine ContDiffAt.sqrt (ContDiffAt.comp (g := chartSq E q w) (f := P) b (by rw [hPb]; exact g1) hP) ?_
    rw [hPb]
    simp only [chartSq, ew]
    change dist (N.place s₀) w ^ 2 ≠ 0
    rw [e0]; exact pow_ne_zero 2 (by linarith)
  refine ⟨f, hf, ?_, hval⟩
  -- along the axis the distance decreases
  have hline : HasDerivAt (fun s : ℝ => (((N.θ₀, (s, (0 : F))), extChartAt 𝓘(ℝ, E) w w) : ((E × E) × (ℝ × F)) × E))
      ((0, (1, 0)), 0) s₀ :=
    ((hasDerivAt_const s₀ N.θ₀).prodMk ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : F)))).prodMk
      (hasDerivAt_const s₀ _)
  have k1 : HasDerivAt (fun s : ℝ => f ((N.θ₀, (s, 0)), extChartAt 𝓘(ℝ, E) w w))
      (fderiv ℝ f b ((0, (1, 0)), 0)) s₀ :=
    HasFDerivAt.comp_hasDerivAt (l := f) s₀ (hf.differentiableAt (by norm_num)).hasFDerivAt hline
  have k2 : ∀ s ∈ Icc s₁ s₀, f ((N.θ₀, (s, 0)), extChartAt 𝓘(ℝ, E) w w) = τ - s := fun s hs' => by
    have hsρ : |s| < ρ := abs_lt.2 ⟨by linarith [(abs_lt.1 h1).1, hs'.1], by linarith [(abs_lt.1 h0).2, hs'.2]⟩
    rw [hval _ _ _ _ (mem_extChartAt_source (I := 𝓘(ℝ, E)) w), RayChart.point_zero]
    change dist (N.place s) w = τ - s
    have t1 := dist_triangle (N.place s) (N.place s₀) w
    have t2 := dist_triangle (N.place s₁) (N.place s) w
    rw [N.dist_place hsρ h0, e0, abs_sub_comm, abs_of_nonneg (by linarith [hs'.2])] at t1
    rw [N.dist_place h1 hsρ, e1, abs_sub_comm, abs_of_nonneg (by linarith [hs'.1])] at t2
    linarith
  have k3 : HasDerivWithinAt (fun s : ℝ => τ - s) (-1) (Icc s₁ s₀) s₀ := by
    simpa using ((hasDerivAt_id s₀).const_sub τ).hasDerivWithinAt
  have k4 := (k1.hasDerivWithinAt (s := Icc s₁ s₀)).congr (fun s hs' => (k2 s hs').symm)
    (k2 s₀ ⟨hs.le, le_rfl⟩).symm
  have k5 := (uniqueDiffOn_Icc hs s₀ ⟨hs.le, le_rfl⟩).eq_deriv _ k4 k3
  rw [k5]; norm_num

variable {N} {O : Set (ℝ × W)} {Ψ : ℝ × W → ℝ × ℝ × F} {y z : ℝ × W} {η : ℕ → ℝ × X}

/-- A light ray from `z` to `y`, up to the parameter `s₀`. -/
def ShortRay (z y : ℝ × W) (s₀ : ℝ) (c : ℝ → ℝ × W) : Prop :=
  ContinuousOn c (Icc 0 s₀) ∧ c 0 = z ∧ ∀ s ∈ Ioc 0 s₀, c s ≠ z ∧ Causal z (c s) ∧ Causal (c s) y

section Limit

/-- The probes have a limit, which is related to the limits of the events in the region. -/
theorem Probe.exists_limit [CompactSpace X] (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ)
    (hη : N.Probe l O Ψ y η) (hz : z ∈ O) (hzy : Causal z y) (hzy' : ¬ Before z y) (hlt : z.1 < y.1) :
    ∃ y' : ℝ × X, Tendsto η l (𝓝 y') ∧ (∀ e ∈ O, Causal e y → Causal (N.limit (Ψ e).2.1) y') ∧
      ¬ Before (N.limit (Ψ z).2.1) y' := by
  have hO := h.isOpen.mem_nhds hz
  obtain ⟨e₁, k1, k2⟩ := exists_before hO
  obtain ⟨e₂, k3, k4⟩ := exists_spacelike_near hzy' hlt hO
  have lim : ∀ e ∈ O, Tendsto (fun n => N.event n (Ψ e)) l (𝓝 (N.limit (Ψ e).2.1)) := fun e he =>
    (N.tendsto_event hl tendsto_const_nhds (h.mem e he)).2
  obtain ⟨D, hD⟩ := isBounded_iff.1 (isCompact_univ (X := X)).isBounded
  have b : ∀ᶠ n in (l : Filter ℕ), η n ∈ Icc ((N.limit (Ψ e₁).2.1).1 - 1) ((N.limit (Ψ e₂).2.1).1 + 1 + D) ×ˢ univ := by
    filter_upwards [hη.before e₁ k1 (k2.trans_causal hzy), hη.spacelike e₂ k3 k4,
      (lim e₁ k1).fst_nhds.eventually_const_lt (sub_one_lt _),
      (lim e₂ k3).fst_nhds.eventually_lt_const (lt_add_one _)] with n c1 c2 c3 c4
    have c1 : dist _ _ ≤ (η n).1 - (N.event n (Ψ e₁)).1 := c1
    have c2 : (η n).1 - (N.event n (Ψ e₂)).1 < dist _ _ := not_le.1 c2
    have c5 := hD (mem_univ (N.event n (Ψ e₂)).2) (mem_univ (η n).2)
    exact ⟨⟨by linarith [dist_nonneg.trans c1], by linarith⟩, mem_univ _⟩
  obtain ⟨y', -, hy'⟩ := (isCompact_Icc.prod isCompact_univ).ultrafilter_le_nhds (l.map η) (le_principal_iff.2 b)
  have hy' : Tendsto η l (𝓝 y') := hy'
  refine ⟨y', hy', fun e he hey => ?_, fun hb => ?_⟩
  · obtain ⟨a, a1, a2⟩ := hη.exists_seq hl h he hey
    exact isClosed_causal.mem_of_tendsto ((N.tendsto_event hl a1 (h.mem e he)).2.prodMk_nhds hy') a2
  · obtain ⟨a, a1, a2⟩ := hη.exists_seq' hl h hz hzy' hlt
    obtain ⟨n, c1, c2⟩ := ((((N.tendsto_event hl a1 (h.mem z hz)).2.prodMk_nhds hy').eventually
      (isOpen_before.mem_nhds hb)).and a2).exists
    exact c2 (Before.causal c1)

/-- The first case of Proposition 3. If the limits of the events with a smaller coordinate `v` are strictly before that
of the probes, all events on the line are before `y`. -/
theorem Probe.causal_of_limit [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F]
    (hd : finrank ℝ E' = finrank ℝ F + 1) (hl : (l : Filter ℕ) ≤ atTop)
    (h : WaveMap N.wave O Ψ) (hη : N.Probe l O Ψ y η) {y' : ℝ × X} (hy' : Tendsto η l (𝓝 y')) {v : ℝ}
    (hB : ∀ v' ∈ N.dom, v' < v → Before (N.limit v') y') {r : ℝ × W} (hr : r ∈ O) (hrv : (Ψ r).2.1 = v)
    (hlt : r.1 < y.1) : Causal r y := by
  by_contra hn
  have hU : {x | ¬ Causal x y} ∩ O ∩ {x | x.1 < y.1} ∈ 𝓝 r :=
    inter_mem (inter_mem
      ((isClosed_causal.preimage (by fun_prop : Continuous fun x => (x, y))).isOpen_compl.mem_nhds hn)
      (h.isOpen.mem_nhds hr)) ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)
  have k1 : Tendsto (fun ε : ℝ => ((Ψ r).1, (Ψ r).2.1 - ε, (Ψ r).2.2)) (𝓝[>] 0) (𝓝 (Ψ r)) :=
    ((by fun_prop : Continuous fun ε : ℝ => ((Ψ r).1, (Ψ r).2.1 - ε, (Ψ r).2.2)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨ε, ⟨e, ⟨⟨a1, a2⟩, a3⟩, a4⟩, hε⟩ :=
    ((k1.eventually (h.image_mem_nhds hd hr hU)).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have a5 : (Ψ e).2.1 < v := by rw [a4, ← hrv]; exact sub_lt_self _ hε
  have a6 := ((N.tendsto_event hl (tendsto_const_nhds (x := Ψ e)) (h.mem e a2)).2.prodMk_nhds hy').eventually
    (isOpen_before.mem_nhds (hB _ (h.mem e a2) a5))
  have a7 : ¬ Spacelike e y := fun k => by
    obtain ⟨n, c1, c2⟩ := (a6.and (hη.spacelike e a2 k)).exists
    exact c2 (Before.causal c1)
  have a8 : dist e.2 y.2 ≤ |y.1 - e.1| := not_lt.1 a7
  rw [abs_of_pos (sub_pos.2 a3)] at a8
  exact a1 a8

theorem size_fst {μ a r M D : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1) (hr : 0 < r) (hr' : r ^ 2 ≤ r) (ha : |a| ≤ M * r)
    (hD : (M + 1) ^ 2 ≤ D) : (μ * (a - r ^ 2) / 2) ^ 2 ≤ D * r ^ 2 * μ := by
  have r3 : 0 < r ^ 2 := pow_pos hr 2
  have c1 : |a - r ^ 2| ≤ (M + 1) * r := (abs_sub _ _).trans (by rw [abs_of_pos r3]; linarith)
  have c2 : (a - r ^ 2) ^ 2 ≤ ((M + 1) * r) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) c1 2
  have c3 : μ ^ 2 ≤ μ := by nlinarith
  calc (μ * (a - r ^ 2) / 2) ^ 2 = μ ^ 2 * (a - r ^ 2) ^ 2 / 4 := by ring
    _ ≤ μ * ((M + 1) * r) ^ 2 / 4 := by gcongr
    _ ≤ μ * ((M + 1) * r) ^ 2 := by linarith [mul_nonneg hμ0.le (sq_nonneg ((M + 1) * r))]
    _ = (M + 1) ^ 2 * (r ^ 2 * μ) := by ring
    _ ≤ D * (r ^ 2 * μ) := by gcongr
    _ = D * r ^ 2 * μ := by ring

variable (N) in
theorem size_snd {r D : ℝ} {n : ℕ} {ξ w : F} (hν : N.ν n ≤ N.ν₀ + 1) (hw : ‖w‖ = r * ‖ξ‖)
    (hD : (N.ν₀ + 1) * ‖ξ‖ ^ 2 ≤ D) : ‖N.a n • w‖ ^ 2 ≤ D * r ^ 2 * N.μ n := by
  have m0 := N.μ_pos n
  calc ‖N.a n • w‖ ^ 2 = N.μ n * N.ν n * (r * ‖ξ‖) ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, N.a_sq, hw]
    _ ≤ N.μ n * (N.ν₀ + 1) * (r * ‖ξ‖) ^ 2 := by gcongr
    _ = (N.ν₀ + 1) * ‖ξ‖ ^ 2 * (r ^ 2 * N.μ n) := by ring
    _ ≤ D * (r ^ 2 * N.μ n) := by gcongr
    _ = D * r ^ 2 * N.μ n := by ring

/-- A comparison of three events with the probes. The second one and the third one are displaced in opposite directions
from the first one. If they are before the probes and the first one is not, then the sum of their first coordinates is
larger only by an amount of second order. -/
theorem exists_compare (hl : (l : Filter ℕ) ≤ atTop) (hP : P.2.1 ∈ N.dom) {y' : ℝ × X} (hy' : Tendsto η l (𝓝 y'))
    {f : ((E × E) × (ℝ × F)) × E → ℝ}
    (f1 : ContDiffAt ℝ 2 f ((N.θ₀, (N.ν₀ * P.2.1 / 2, 0)), extChartAt 𝓘(ℝ, E) y'.2 y'.2))
    (f2 : fderiv ℝ f ((N.θ₀, (N.ν₀ * P.2.1 / 2, 0)), extChartAt 𝓘(ℝ, E) y'.2 y'.2) ((0, (1, 0)), 0) ≤ 0)
    (f3 : ∀ θ s z, ∀ w' ∈ (extChartAt 𝓘(ℝ, E) y'.2).source, f ((θ, (s, z)), extChartAt 𝓘(ℝ, E) y'.2 w') =
      dist ((extChartAt 𝓘(ℝ, E) q).symm (C.point A θ s z)) w') :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (M : ℝ), 0 ≤ M → ∀ (ξ : F), ∀ r ∈ Ioo (0 : ℝ) 1, ∀ (a a' : ℝ) (w w' : F), |a| ≤ M * r →
      |a'| ≤ M * r → ‖w‖ = r * ‖ξ‖ → ‖w'‖ = r * ‖ξ‖ → w + w' = 0 →
      (∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n (P.1 + r ^ 2, P.2.1, P.2.2)) (η n)) →
      (∀ᶠ n in (l : Filter ℕ), Causal (N.event n (P.1 + a, P.2.1, P.2.2 + w)) (η n)) →
      (∀ᶠ n in (l : Filter ℕ), Causal (N.event n (P.1 + a', P.2.1, P.2.2 + w')) (η n)) →
      a + a' - 2 * r ^ 2 ≤ 2 * C₂ * ((M + 1) ^ 2 + (N.ν₀ + 1) * ‖ξ‖ ^ 2) * r ^ 2 := by
  obtain ⟨C₂, hC₂, second⟩ := exists_second_difference f1 f2
  refine ⟨C₂, hC₂, fun M hM ξ r hr1 a a' w w' ha ha' hw hw' hww E₀ E₁ E₂ => ?_⟩
  have r2 : r ^ 2 ≤ r := by nlinarith [hr1.1, hr1.2]
  set D₀ : ℝ := (M + 1) ^ 2 + (N.ν₀ + 1) * ‖ξ‖ ^ 2 with hD₀
  have hν₀ := N.ν₀_nonneg
  have hD₀0 : 0 ≤ D₀ := by positivity
  set B : ℝ := (a + a' - 2 * r ^ 2) / 2 with hBd
  have hCD : 0 ≤ C₂ * (D₀ * r ^ 2) := by positivity
  rcases lt_or_ge B 0 with hB0 | hB0
  · linarith
  let p (a : ℝ) (w : F) (n : ℕ) : ((E × E) × (ℝ × F)) × E :=
    ((N.θ n, (N.s n (P.1 + a, P.2.1, P.2.2 + w), N.a n • (P.2.2 + w))),
      extChartAt 𝓘(ℝ, E) y'.2 (η n).2)
  have hp : ∀ a w, Tendsto (p a w) l
      (𝓝 ((N.θ₀, (N.ν₀ * P.2.1 / 2, 0)), extChartAt 𝓘(ℝ, E) y'.2 y'.2)) := fun a w =>
    (N.tendsto_event hl (tendsto_const_nhds (x := (P.1 + a, P.2.1, P.2.2 + w))) hP).1.prodMk_nhds
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) y'.2).tendsto.comp hy'.snd_nhds)
  have hsub : ∀ a w n, p a w n - p (r ^ 2) 0 n = ((0, (-(N.μ n * (a - r ^ 2) / 2), N.a n • w)), 0) := fun a w n => by
    simp only [p, s, Prod.mk_sub_mk, sub_self, ← smul_sub, add_zero, add_sub_cancel_left]
    congr 3; ring
  have hsize : ∀ a w, |a| ≤ M * r → ‖w‖ = r * ‖ξ‖ → ∀ n, N.μ n ≤ 1 → N.ν n ≤ N.ν₀ + 1 →
      ‖p a w n - p (r ^ 2) 0 n‖ ^ 2 ≤ D₀ * r ^ 2 * N.μ n := fun a w ha hw n hμ hν' => by
    have c1 : (M + 1) ^ 2 ≤ D₀ := le_add_of_nonneg_right (by have := N.ν₀_nonneg; positivity)
    have c2 : (N.ν₀ + 1) * ‖ξ‖ ^ 2 ≤ D₀ := le_add_of_nonneg_left (sq_nonneg _)
    have m1 := size_fst (N.μ_pos n) hμ hr1.1 r2 ha c1
    have m2 := N.size_snd hν' hw c2
    rw [hsub]
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_neg]
    rw [max_eq_left (by positivity), max_eq_right (by positivity)]
    rcases max_cases |N.μ n * (a - r ^ 2) / 2| ‖N.a n • w‖ with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k]
    · rwa [sq_abs]
    · exact m2
  have hle := second l (p (r ^ 2) 0) (p a w) (p a' w') N.μ B (D₀ * r ^ 2) (hp _ _) (hp _ _) (hp _ _)
    N.μ_pos hB0 (fun n => by
      rw [hsub, hsub]
      simp only [Prod.mk_add_mk, Prod.smul_mk, ← smul_add, hww, smul_zero, smul_eq_mul, add_zero, mul_one, hBd]
      congr 3; ring) (by
      filter_upwards [hl (N.tendsto_μ.eventually_le_const one_pos),
        hl (N.tendsto_ν.eventually_le_const (lt_add_one _))]
        with n c1 c2
      exact ⟨hsize _ _ ha hw n c1 c2, hsize _ _ ha' hw' n c1 c2⟩) (by
      filter_upwards [E₀, E₁, E₂, hy'.snd_nhds.eventually_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) y'.2)]
        with n c0 c1 c2 c3
      simp only [p]
      rw [f3 _ _ _ _ c3, f3 _ _ _ _ c3, f3 _ _ _ _ c3, add_zero]
      have c0 := not_le.1 c0
      have c1 : dist _ _ ≤ _ := c1
      have c2 : dist _ _ ≤ _ := c2
      simp only [event, t] at c0 c1 c2
      rw [hBd]; linarith)
  linarith

/-- On two light rays from `z` to `y` there are events with the same coordinate `v`, larger than that of `z`. -/
theorem exists_two_points [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] (hd : finrank ℝ E' = finrank ℝ F + 1)
    (h : WaveMap N.wave O Ψ) (hz : z ∈ O) (hzy' : ¬ Before z y)
    (hline : ∀ e ∈ O, (Ψ e).2 = (Ψ z).2 → (Ψ z).1 < (Ψ e).1 → ¬ Causal e y) {s₀ : ℝ} (hs₀ : 0 < s₀) {c c' : ℝ → ℝ × W}
    (hc : ShortRay z y s₀ c) (hc' : ShortRay z y s₀ c') (hcc : ∀ s ∈ Ioc 0 s₀, ∀ s' ∈ Ioc 0 s₀, c s ≠ c' s') :
    ∃ Q Q' : ℝ × ℝ × F, ∃ r₁ r₂ : ℝ × W, r₁ ∈ O ∧ r₂ ∈ O ∧ Ψ r₁ = Q ∧ Ψ r₂ = Q' ∧ Q ≠ Q' ∧ Q'.2.1 = Q.2.1 ∧
      (Ψ z).2.1 < Q.2.1 ∧ N.wave.sep (Ψ z) Q = 0 ∧ N.wave.sep (Ψ z) Q' = 0 ∧ Causal r₁ y ∧ Causal r₂ y := by
  have hO := h.isOpen.mem_nhds hz
  have hdz := h.mem z hz
  -- the coordinate `v` grows on the two light rays
  have hup : ∀ c, ShortRay z y s₀ c → ∀ s ∈ Ioc 0 s₀, c s ∈ O →
      (Ψ z).2.1 < (Ψ (c s)).2.1 ∧ N.wave.sep (Ψ z) (Ψ (c s)) = 0 :=
    fun c hc s hs hcs => by
      obtain ⟨k1, k2, k3⟩ := hc.2.2 s hs
      have k4 := (h.causal hd hz hcs).1 k2
      have k5 : ¬ N.wave.Before (Ψ z) (Ψ (c s)) := fun k => hzy' (((h.before z hz _ hcs).2 k).trans_causal k3)
      have k6 : (Ψ z).2.1 < (Ψ (c s)).2.1 := by
        refine lt_of_le_of_ne k4.1 fun k => ?_
        obtain ⟨k6, k7⟩ := k4.eq_of_eq hdz k
        refine hline _ hcs k6.symm (lt_of_le_of_ne k7 fun k8 => k1 (h.injOn hcs hz (Prod.ext k8.symm k6.symm))) k3
      exact ⟨k6, (WaveForm.null_of_le k4 k5).sep_eq k6⟩
  have hsmall : ∀ c, ShortRay z y s₀ c → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ s' ∈ Icc 0 s, c s' ∈ O := fun c hc => by
    have k := (hc.1 0 ⟨le_rfl, hs₀.le⟩).preimage_mem_nhdsWithin (by rw [hc.2.1]; exact hO)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 k
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hs₀)] with s hs s' hs'
    refine hδ' ⟨?_, hs'.1, (hs'.2.trans hs.2.le).trans (min_le_right _ _)⟩
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs'.1]
    exact (hs'.2.trans_lt hs.2).trans_le (min_le_left _ _)
  obtain ⟨s₁, a1, a2, a3⟩ := ((hsmall c hc).and ((hsmall c' hc').and (Ioo_mem_nhdsGT hs₀))).exists
  have m1 : s₁ ∈ Ioc 0 s₀ := ⟨a3.1, a3.2.le⟩
  have m2 : s₁ ∈ Icc 0 s₁ := ⟨a3.1.le, le_rfl⟩
  have hv : ∀ c, ShortRay z y s₀ c → (∀ s' ∈ Icc 0 s₁, c s' ∈ O) → ∀ v ∈ Ioc (Ψ z).2.1 (Ψ (c s₁)).2.1,
      ∃ s ∈ Ioc 0 s₁, (Ψ (c s)).2.1 = v := fun c hc a v hv => by
    have k1 : ContinuousOn (fun s => (Ψ (c s)).2.1) (Icc 0 s₁) :=
      (continuous_fst.comp continuous_snd).comp_continuousOn
        (h.continuousOn.comp (hc.1.mono (Icc_subset_Icc_right a3.2.le)) a)
    have k2 := intermediate_value_Icc a3.1.le k1
    simp only [hc.2.1] at k2
    obtain ⟨s, k3, k4⟩ := k2 ⟨hv.1.le, hv.2⟩
    refine ⟨s, ⟨lt_of_le_of_ne k3.1 fun k => ?_, k3.2⟩, k4⟩
    simp only [← k, hc.2.1] at k4
    exact hv.1.ne k4
  have b1 := (hup c hc s₁ m1 (a1 s₁ m2)).1
  have b2 := (hup c' hc' s₁ m1 (a2 s₁ m2)).1
  obtain ⟨s, d1, d2⟩ := hv c hc a1 _ ⟨lt_min b1 b2, min_le_left _ _⟩
  obtain ⟨s', d1', d2'⟩ := hv c' hc' a2 _ ⟨lt_min b1 b2, min_le_right _ _⟩
  have n1 : s ∈ Ioc 0 s₀ := ⟨d1.1, d1.2.trans a3.2.le⟩
  have n2 : s' ∈ Ioc 0 s₀ := ⟨d1'.1, d1'.2.trans a3.2.le⟩
  have o1 := a1 s ⟨d1.1.le, d1.2⟩
  have o2 := a2 s' ⟨d1'.1.le, d1'.2⟩
  exact ⟨_, _, _, _, o1, o2, rfl, rfl, fun k => hcc s n1 s' n2 (h.injOn o1 o2 k), d2'.trans d2.symm,
    (hup c hc s n1 o1).1, (hup c hc s n1 o1).2, (hup c' hc' s' n2 o2).2, (hc.2.2 s n1).2.2, (hc'.2.2 s' n2).2.2⟩

/-- Points close to the image of `z` are images of events that are not later than `y`. -/
theorem exists_event_near [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] (hd : finrank ℝ E' = finrank ℝ F + 1)
    (h : WaveMap N.wave O Ψ) (hz : z ∈ O) (hlt : z.1 < y.1) {M : ℝ} (hM : 0 ≤ M) (ξ : F) : ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) 1,
      r < δ → ∀ (a : ℝ) (w : F), |a| ≤ (M + 1) * r → ‖w‖ ≤ r * ‖ξ‖ →
        ∃ e ∈ O, e.1 < y.1 ∧ Ψ e = ((Ψ z).1 + a, (Ψ z).2.1, (Ψ z).2.2 + w) := by
  have hS := h.image_mem_nhds hd hz (inter_mem (h.isOpen.mem_nhds hz)
    ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt :
    {x : ℝ × W | x.1 < y.1} ∈ 𝓝 z))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨δ / (M + 1 + ‖ξ‖), by positivity, fun r hr hr' a w ha hw => ?_⟩
  have hpos : 0 < M + 1 + ‖ξ‖ := by positivity
  rw [lt_div_iff₀ hpos] at hr'
  obtain ⟨e, he, he'⟩ := hball (show ((Ψ z).1 + a, (Ψ z).2.1, (Ψ z).2.2 + w) ∈ ball (Ψ z) δ by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, max_lt_iff, max_lt_iff, Real.dist_eq, add_sub_cancel_left,
      dist_eq_norm, add_sub_cancel_left]
    have n1 := norm_nonneg ξ
    have n2 := mul_nonneg hr.1.le n1
    have n3 := mul_nonneg (by linarith : 0 ≤ M + 1) hr.1.le
    exact ⟨by nlinarith, hδ, by nlinarith⟩)
  exact ⟨e, he.1, he.2, he'⟩

/-- Proposition 3. If two light rays from `z` meet again at `y`, the events close to `z` on the line on which only `u`
grows are before `y`. -/
theorem Probe.eventually_causal [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [FiniteDimensional ℝ E']
    [FiniteDimensional ℝ F] (hd : finrank ℝ E' = finrank ℝ F + 1) (hS : ShortestPaths X) (hN : NonBranching X)
    (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ) (hν : 0 < N.ν₀) (hη : N.Probe l O Ψ y η) (hz : z ∈ O)
    (hzy : Causal z y) (hzy' : ¬ Before z y) (hlt : z.1 < y.1) {s₀ : ℝ} (hs₀ : 0 < s₀) {c c' : ℝ → ℝ × W}
    (hc : ShortRay z y s₀ c) (hc' : ShortRay z y s₀ c') (hcc : ∀ s ∈ Ioc 0 s₀, ∀ s' ∈ Ioc 0 s₀, c s ≠ c' s') :
    ∀ᶠ r in 𝓝 z, (Ψ r).2 = (Ψ z).2 → (Ψ z).1 ≤ (Ψ r).1 → Causal r y := by
  have hO := h.isOpen.mem_nhds hz
  have hcont := h.continuousOn.continuousAt hO
  obtain ⟨y', hy', L1, L2⟩ := hη.exists_limit hl h hz hzy hzy' hlt
  by_cases hB : ∀ v' ∈ N.dom, v' < (Ψ z).2.1 → Before (N.limit v') y'
  · filter_upwards [hO, (isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with r h1 h2 h3 _
    exact hη.causal_of_limit hd hl h hy' hB h1 (by rw [h3]) h2
  by_contra hcon
  push Not at hB
  obtain ⟨v₁, hv₁, hv, hB⟩ := hB
  have hdz := h.mem z hz
  -- no event of the line is before `y`
  have hline : ∀ e ∈ O, (Ψ e).2 = (Ψ z).2 → (Ψ z).1 < (Ψ e).1 → ¬ Causal e y := fun e he e1 e2 e3 => by
    refine hcon ?_
    filter_upwards [hO, (continuous_fst.continuousAt.comp hcont).eventually_lt_const e2] with r k1 k2 k3 _
    exact ((h.causal hd k1 he).2 (WaveForm.le_of_line (h.mem r k1) (k3.trans e1.symm) (le_of_lt k2))).trans e3
  obtain ⟨Q, Q', r₁, r₂, hr₁, hr₂, hQ, hQ', hQQ, hQv, hvQ, sQ, sQ', yQ, yQ'⟩ :=
    exists_two_points hd h hz hzy' hline hs₀ hc hc' hcc
  have hdQ : Q.2.1 ∈ N.dom := hQ ▸ h.mem _ hr₁
  obtain ⟨ξ, κ, M, hκ, hM, corner⟩ := WaveForm.exists_corner hdz hdQ hvQ hQv hQQ sQ sQ'
  -- the distance from the limit of the probes
  have l1 := N.abs_lt_of_mem_dom hv₁
  have l0 := N.abs_lt_of_mem_dom hdz
  have lQ := N.abs_lt_of_mem_dom hdQ
  have o1 : N.ν₀ * v₁ / 2 < N.ν₀ * (Ψ z).2.1 / 2 := by have := mul_lt_mul_of_pos_left hv hν; linarith
  have o2 : N.ν₀ * (Ψ z).2.1 / 2 < N.ν₀ * Q.2.1 / 2 := by have := mul_lt_mul_of_pos_left hvQ hν; linarith
  have t0 : dist (N.place (N.ν₀ * (Ψ z).2.1 / 2)) y'.2 ≤ y'.1 - N.ν₀ * (Ψ z).2.1 / 2 := L1 z hz hzy
  have t0' : y'.1 - N.ν₀ * (Ψ z).2.1 / 2 ≤ dist (N.place (N.ν₀ * (Ψ z).2.1 / 2)) y'.2 := not_lt.1 L2
  have t1' : y'.1 - N.ν₀ * v₁ / 2 ≤ dist (N.place (N.ν₀ * v₁ / 2)) y'.2 := not_lt.1 hB
  have tQ : dist (N.place (N.ν₀ * Q.2.1 / 2)) y'.2 ≤ y'.1 - N.ν₀ * Q.2.1 / 2 := by
    have := L1 r₁ hr₁ yQ; rwa [hQ] at this
  have t1 := dist_triangle (N.place (N.ν₀ * v₁ / 2)) (N.place (N.ν₀ * (Ψ z).2.1 / 2)) y'.2
  rw [N.dist_place l1 l0, abs_sub_comm, abs_of_pos (sub_pos.2 o1)] at t1
  obtain ⟨f, f1, f2, f3⟩ := N.exists_distance hS hN (w := y'.2) (τ := y'.1) l1 l0 o1
    (by linarith [dist_nonneg.trans tQ]) (by linarith) (by linarith)
  obtain ⟨C₂, hC₂, compare⟩ := N.exists_compare hl hdz hy' f1 f2 f3
  -- the size of the three points
  set D₀ : ℝ := (M + 1) ^ 2 + (N.ν₀ + 1) * ‖ξ‖ ^ 2 with hD₀
  have hD₀0 : 0 ≤ D₀ := by have := N.ν₀_nonneg; positivity
  -- the main estimate
  have main : ∀ᶠ r : ℝ in 𝓝[>] 0, κ * r - M * r ^ 2 - 2 * r ^ 2 ≤ 2 * C₂ * D₀ * r ^ 2 := by
    obtain ⟨δ, hδ', hpt⟩ := exists_event_near hd h hz hlt hM ξ
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hδ')] with r hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hr2 := hr.2.trans_le (min_le_right _ _)
    have r2 : r ^ 2 ≤ r := by nlinarith [hr1.1, hr1.2]
    have r3 : 0 < r ^ 2 := pow_pos hr1.1 2
    obtain ⟨a, a', ha, ha', hsum, hb, hb'⟩ := corner r hr1
    have hw : ‖r • ξ‖ = r * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hr1.1.le]
    obtain ⟨e₁, he₁, -, he₁'⟩ := hpt r hr1 hr2 a (r • ξ) (by nlinarith [hr1.1]) hw.le
    obtain ⟨e₂, he₂, -, he₂'⟩ := hpt r hr1 hr2 a' (-(r • ξ)) (by nlinarith [hr1.1]) (by rw [norm_neg, hw])
    obtain ⟨e₀, he₀, hlt₀, he₀'⟩ := hpt r hr1 hr2 (r ^ 2) 0 (by rw [abs_of_pos r3]; nlinarith [hr1.1])
      (by rw [norm_zero]; exact mul_nonneg hr1.1.le (norm_nonneg _))
    rw [add_zero] at he₀'
    have E₁ := hη.before e₁ he₁ (((h.before _ he₁ _ hr₁).2 (by rw [he₁', hQ]; exact hb)).trans_causal yQ)
    have E₂ := hη.before e₂ he₂ (((h.before _ he₂ _ hr₂).2 (by rw [he₂', hQ']; exact hb')).trans_causal yQ')
    have hsp : Spacelike e₀ y := by
      have k := not_le.1 (hline e₀ he₀ (by rw [he₀']) (by rw [he₀']; exact lt_add_of_pos_right _ r3))
      change |y.1 - e₀.1| < dist e₀.2 y.2
      rwa [abs_of_pos (sub_pos.2 hlt₀)]
    have E₀ := hη.spacelike e₀ he₀ hsp
    rw [he₁'] at E₁
    rw [he₂'] at E₂
    rw [he₀'] at E₀
    have := compare M hM ξ r hr1 a a' _ _ ha ha' hw (by rw [norm_neg, hw]) (add_neg_cancel _) E₀ E₁ E₂
    linarith
  have hsm : ∀ᶠ r : ℝ in 𝓝[>] 0, r * (M + 2 + 2 * C₂ * D₀) < κ := by
    have k : Tendsto (fun r : ℝ => r * (M + 2 + 2 * C₂ * D₀)) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun r : ℝ => r * (M + 2 + 2 * C₂ * D₀)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact k.eventually_lt_const hκ
  obtain ⟨r, k1, k2, k3⟩ := (main.and (hsm.and self_mem_nhdsWithin)).exists
  have k3 : 0 < r := k3
  nlinarith [mul_lt_mul_of_pos_left k2 k3]

end Limit

end Magnified

end PhysicalMemory
