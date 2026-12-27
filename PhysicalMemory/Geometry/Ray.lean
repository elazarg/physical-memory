module

public import PhysicalMemory.Geometry.LocalMax
public import PhysicalMemory.Geometry.Noncut

/-!
# Probes of a collapse to a light ray

Proposition 3 of `notes/CUTPOINTS.md`. Suppose that a region of events collapses to a light ray and not to a point. At
each event `z` of the region one light ray is sent to a line on which only the coordinate `u` changes. If `y` is an event
at which two light rays from `z` meet again, then this ray also leads to `y`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Module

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
    (a₀.prodMk_nhds a₂).eventually h1 |>.and <| hD.and <| hle.and <| h2.eventually_lt_const (he.trans_lt (by norm_num : (0 : ℝ) < 1 / 2))).exists
  simp only at k1 k2
  have e1 : fderiv ℝ f (p₀ n) (p₁ n - p₀ n) + fderiv ℝ f (p₀ n) (p₂ n - p₀ n) = -(μ n * B) * fderiv ℝ f (p₀ n) e := by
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

end Magnified

end PhysicalMemory
