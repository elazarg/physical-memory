module

public import PhysicalMemory.Geometry.ConstantCurvature

/-!
# An inclusion of the sets of finite orders forces constant curvature

Proposition 9.1 of the geometry paper. If all finite orders over `X` occur over `Y`, the spaces are similar or `X` has
constant curvature.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module ContDiff Bundle

variable {d : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)] in
theorem WaveRegion.exists_waveMap (hY : IsClosedRiemannian (d + 1) Y) {O : Set (ℝ × X)} (hO : IsOpen O)
    (h : WaveRegion (d := d) Y O) : ∃ (m : WaveForm (EuclideanSpace ℝ (Fin d)))
      (Ψ : ℝ × X → ℝ × ℝ × EuclideanSpace ℝ (Fin d)), WaveMap m O Ψ := by
  obtain ⟨o, C, A, v₀, ρ, K, N, Ψ, h1, h2, h3⟩ := h
  refine ⟨N.wave, fun a => (Ψ a).1, N.isOrder hY.shortestPaths, fun x hx => ?_, hO,
    continuous_subtypeVal.comp_continuousOn h1, fun a ha b hb e => h2 ha hb (Subtype.ext e), fun a _ => (Ψ a).2, h3⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have k : ContDiff ℝ 2 fun x : ℝ × ℝ => N.args₀ x.1 x.2 := by unfold Magnified.args₀; fun_prop
  exact ContDiffAt.comp (g := C.form A) (f := fun x : ℝ × ℝ => N.args₀ x.1 x.2) x
    (N.good.contDiffAt _ (N.args₀_mem hx.1 hx.2)) k.contDiffAt

/-- A region of a plane wave has constant curvature close to the place of each of its events. -/
theorem WaveMap.exists_constantCurvatureOn (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X)
    {m : WaveForm (EuclideanSpace ℝ (Fin d))} {O : Set (ℝ × X)} {Ψ : ℝ × X → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (h : WaveMap m O Ψ) {a : ℝ × X} (ha : a ∈ O) : ∃ U ∈ 𝓝 a.2, ∃ k,
      HasConstantCurvatureOn (EuclideanSpace ℝ (Fin (d + 1))) X U k := by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  have : Nonempty X := ⟨a.2⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by simp
  -- the region over a ball in the chart at a point
  have piece : ∀ (q : X) (r : ℝ), WaveMap m (O ∩ Prod.snd ⁻¹' ball q r) Ψ := fun q r =>
    h.mono (h.isOpen.inter (isOpen_ball.preimage continuous_snd)) inter_subset_left
  obtain ⟨C, hC⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 1))) a.2
  obtain ⟨r, hr, hfine⟩ := C.exists_isFine
  obtain ⟨ρ, hρ, k, -, h1⟩ := (piece a.2 r).exists_curvature hdim C hC hfine (fun b hb => hb.2) ⟨ha, mem_ball_self hr⟩
  have hcq : ContinuousAt C.coord a.2 := continuousAt_extChartAt a.2
  have h2 : ∀ᶠ q in 𝓝 a.2, (a.1, q) ∈ O :=
    (by fun_prop : Continuous fun q : X => (a.1, q)).continuousAt.eventually_mem (h.isOpen.mem_nhds ha)
  refine ⟨_, (hcq.eventually_mem (ball_mem_nhds _ hρ)).and (h2.and (ball_mem_nhds a.2 hr)), k, fun q hq g hg => ?_⟩
  obtain ⟨q1, q2, q3⟩ := hq
  obtain ⟨C', hC'⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 1))) q
  obtain ⟨r', hr', hfine'⟩ := C'.exists_isFine
  obtain ⟨ρ', hρ', k', -, h3⟩ := (piece q r').exists_curvature hdim C' hC' hfine' (fun b hb => hb.2) (a := (a.1, q))
    ⟨q2, mem_ball_self hr'⟩
  have h4 : WaveMap m ((O ∩ Prod.snd ⁻¹' ball a.2 r) ∩ Prod.snd ⁻¹' ball q r') Ψ :=
    (piece a.2 r).mono ((piece a.2 r).isOpen.inter (isOpen_ball.preimage continuous_snd)) inter_subset_left
  have h5 : k = k' := h4.curvature_eq hdim C hC hfine (fun b hb => hb.1.2) C' hC' hfine' (fun b hb => hb.2)
    (a := (a.1, q)) ⟨⟨q2, q3⟩, mem_ball_self hr'⟩ (by filter_upwards [isOpen_ball.mem_nhds q1] with x hx using h1 x hx)
    (by filter_upwards [ball_mem_nhds _ hρ'] with x hx using h3 x hx)
  have e : g = C'.g := funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    (hg x v w).trans (hC'.eq_inner x v w).symm
  rw [e, h5]
  filter_upwards [ball_mem_nhds _ hρ'] with x hx using h3 x hx

/-- Theorem 8.1. If the margin of the images of two samples tends to zero, the curvature of the source is constant on an
open set of places of events between them. -/
theorem collapse_constantCurvature (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    {S : Set (ℝ × X)} (hS : Dense S) (hrel : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q)
    {φ : ℕ → ℝ × X → ℝ × Y} (H : Preserves S φ) {p q : ℝ × X} (hp : p ∈ S) (hq : q ∈ S) (hpq : Before p q)
    (hm : ∀ ε > 0, ∃ᶠ n in atTop, margin (φ n p) (φ n q) < ε) : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      (∀ x ∈ U, ∃ t, Before p (t, x) ∧ Before (t, x) q) ∧
      ∃ k, HasConstantCurvatureOn (EuclideanSpace ℝ (Fin (d + 1))) X U k := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨O, h1, ⟨a, ha⟩, -, h4, ψ, -, o, C, A, v₀, ρ, K, N, τ, Ψ, k1, k2, k3, -⟩ :=
    exists_embedding (by omega) hX hY hS hrel H hp hq hpq hm (Ultrafilter.of_le atTop : (l : Filter ℕ) ≤ atTop)
  obtain ⟨m, Ψ', h5⟩ := WaveRegion.exists_waveMap (d := d) hY h1 ⟨o, C, A, v₀, ρ, K, N, Ψ, k1, k2, k3⟩
  obtain ⟨U, hU, k, hk⟩ := h5.exists_constantCurvatureOn hd hX ha
  have h2 : ∀ᶠ x in 𝓝 a.2, (a.1, x) ∈ O :=
    (by fun_prop : Continuous fun x : X => (a.1, x)).continuousAt.eventually_mem (h1.mem_nhds ha)
  obtain ⟨V, hV, hVo, haV⟩ := _root_.mem_nhds_iff.1 (inter_mem hU h2)
  exact ⟨V, hVo, ⟨_, haV⟩, fun x hx => ⟨a.1, h4 _ (hV hx).2⟩, k, fun x hx => hk x (hV hx).1⟩

/-- If there are regions of plane waves everywhere, the curvature is constant, in one chart around each point. -/
theorem exists_curvature_charts (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ O : Set (ℝ × X), IsOpen O ∧ O.Nonempty ∧ (∀ e ∈ O, e.2 ∈ U) ∧
      WaveRegion (d := d) Y O) : ∃ k, ∀ q : X, ∃ C : RayChart (EuclideanSpace ℝ (Fin (d + 1))) q,
        IsForm q C.g ∧ ∀ᶠ x in 𝓝 (C.coord q), CurvatureAt C.g x k := by
  have := hX.compact
  have := hX.connected
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by simp
  have h2E : Planar (EuclideanSpace ℝ (Fin (d + 1))) := planar_of_finrank (by simp; omega)
  choose C hC using fun q : X => exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 1))) q
  choose r hr hfine using fun q : X => (C q).exists_isFine
  have hbig : ∀ q, ball q (r q) ⊆ ball q (C q).r := fun q => ball_subset_ball (hfine q).1.2.1
  -- the curvature in one chart
  have chart : ∀ q : X, ∃ k, ∀ᶠ x in 𝓝 q, ∀ᶠ y in 𝓝 ((C q).coord x), CurvatureAt (C q).g y k := fun q => by
    have hsymm : ContinuousAt (extChartAt (𝓡 (d + 1)) q).symm ((C q).coord q) := continuousAt_extChartAt_symm q
    have hq0 : (extChartAt (𝓡 (d + 1)) q).symm ((C q).coord q) = q := (C q).symm_coord (C q).center_mem
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1 ((hsymm.eventually_mem (by
      rw [hq0]; exact ball_mem_nhds q (hr q))).and (isOpen_ball.eventually_mem ((C q).near q (C q).center_mem).2))
    have hform := hC q
    obtain ⟨k, hk⟩ := exists_curvatureAt_of_dense (U := ball ((C q).coord q) δ) (g := (C q).g) h2E isOpen_ball
      (convex_ball _ _).isPreconnected (hform.contDiffOn.mono fun x hx => (C q).subset (hδ' x hx).2)
      (fun x hx => (C q).metric.symm x (hδ' x hx).2) (fun x hx _ hv => (C q).form_pos (hδ' x hx).2 hv)
      fun O hO hOo ⟨y, hy⟩ => by
        have ho : IsOpen (ball q (r q) ∩ (C q).coord ⁻¹' O) :=
          ((C q).continuousOn_coord.mono (hbig q)).isOpen_inter_preimage isOpen_ball hOo
        have e : (C q).coord ((extChartAt (𝓡 (d + 1)) q).symm y) = y :=
          (extChartAt (𝓡 (d + 1)) q).right_inv ((C q).subset (hδ' y (hO hy)).2)
        obtain ⟨O', h3, ⟨a, ha⟩, h1, h4⟩ := h _ ho ⟨(extChartAt (𝓡 (d + 1)) q).symm y,
          (hδ' y (hO hy)).1, by rw [mem_preimage, e]; exact hy⟩
        obtain ⟨m, Ψ, hΨ⟩ := h4.exists_waveMap hY h3
        obtain ⟨ρ, hρ, k, -, h5⟩ := hΨ.exists_curvature hdim (C q) hform (hfine q) (fun a ha => (h1 a ha).1) ha
        exact ⟨O ∩ ball ((C q).coord a.2) ρ, inter_subset_left, hOo.inter isOpen_ball,
          ⟨_, (h1 a ha).2, mem_ball_self hρ⟩, k, fun x hx => h5 x hx.2⟩
    refine ⟨k, ?_⟩
    have hcq : ContinuousAt (C q).coord q := continuousAt_extChartAt q
    filter_upwards [hcq.eventually_mem (ball_mem_nhds _ hδ)] with x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hk y hy
  choose κ hκ using chart
  -- it does not depend on the chart
  have hloc : IsLocallyConstant κ := (IsLocallyConstant.iff_eventually_eq κ).2 fun q => by
    filter_upwards [eventually_eventually_nhds.2 (hκ q), isOpen_ball.mem_nhds (mem_ball_self (hr q))] with q' h1 h2
    obtain ⟨U, hU, hUo, hqU⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem h1 (hκ q'))
      (inter_mem (isOpen_ball.mem_nhds h2) (ball_mem_nhds q' (hr q'))))
    obtain ⟨O', h4, ⟨a, ha⟩, h3, h5⟩ := h U hUo ⟨q', hqU⟩
    obtain ⟨m, Ψ, hΨ⟩ := h5.exists_waveMap hY h4
    exact (hΨ.curvature_eq hdim (C q) (hC q) (hfine q) (fun a ha => (hU (h3 a ha)).2.1) (C q') (hC q') (hfine q')
      (fun a ha => (hU (h3 a ha)).2.2) ha (hU (h3 a ha)).1.1 (hU (h3 a ha)).1.2).symm
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨κ x₀, fun q => ⟨C q, hC q, ?_⟩⟩
  rw [hloc.apply_eq_of_preconnectedSpace x₀ q]
  exact (hκ q).self_of_nhds

/-- If there are regions of plane waves everywhere, the curvature is constant. -/
theorem exists_hasConstantCurvature (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ O : Set (ℝ × X), IsOpen O ∧ O.Nonempty ∧ (∀ e ∈ O, e.2 ∈ U) ∧
      WaveRegion (d := d) Y O) : ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 1))) X k := by
  obtain ⟨k, hk⟩ := exists_curvature_charts hd hX hY h
  refine ⟨k, fun q _ g hg => ?_⟩
  obtain ⟨C, hC, hk⟩ := hk q
  have e : g = C.g := funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    (hg x v w).trans (hC.eq_inner x v w).symm
  rw [e]
  exact hk

/-- Proposition 9.1. If all finite orders over `X` occur over `Y`, the spaces are similar or `X` has constant
curvature. -/
theorem similar_or_constantCurvature (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y ∨ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 1))) X k :=
  (similar_or_waveRegion hd hX hY hXY).imp_right fun h => exists_hasConstantCurvature hd hX hY h

end PhysicalMemory
