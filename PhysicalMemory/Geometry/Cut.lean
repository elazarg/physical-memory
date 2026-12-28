module

public import PhysicalMemory.Geometry.Dimension
public import PhysicalMemory.Geometry.Extension
public import PhysicalMemory.Geometry.Through

/-!
# A point with a single cut point

If at most one point `w` has two shortest paths from `x`, then every point is on a shortest path from `x` to `w`. The
map that shrinks the shortest paths from `x` is injective where they are unique, so its image is open by the invariance
of domain, and the paths can be extended.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold

variable {X : Type} [MetricSpace X]

/-- There are two shortest paths from `x` to `w`. -/
def TwoPaths (x w : X) : Prop := ∃ z z', z ≠ z' ∧ dist x z = dist x z' ∧ dist x z + dist z w = dist x w ∧
  dist x z' + dist z' w = dist x w

theorem Divides.add_eq {x y z : X} {s : ℝ} (h : Divides x y s z) : dist x z + dist z y = dist x y := by
  rw [h.1, h.2]; ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [ChartedSpace E X]

omit [Nontrivial E] in
/-- On a bounded open set of points with unique shortest paths from `x`, shrinking
along the paths puts the image in one chart, where it is open. -/
theorem exists_open_shrink_of_bounded [ProperSpace X] (hS : ShortestPaths X) (hN : NonBranching X)
    (x : X) {T : Set X} (hT : ∀ w, TwoPaths x w → w ∈ T) (hTc : IsClosed T)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ y ∉ T, dist x y ≤ D) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ θ : X → X, (∀ y, Divides x y s (θ y)) ∧
      (∀ y, dist x y ≤ D → θ y ∈ (extChartAt 𝓘(ℝ, E) x).source) ∧ ContinuousOn θ Tᶜ ∧ InjOn θ Tᶜ ∧
      ∀ y ∉ T, extChartAt 𝓘(ℝ, E) x '' (θ '' Tᶜ) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x (θ y)) := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x)
  set s := min (1 / 2) (r / (2 * (D + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  choose θ hθ using fun y => hS.exists_divides x y ⟨hs0.le, hs1.le⟩
  have hsrc : ∀ y, dist x y ≤ D → θ y ∈ (extChartAt 𝓘(ℝ, E) x).source := fun y h1 => hr' (by
    rw [mem_ball', (hθ y).1]
    calc s * dist x y ≤ r / (2 * (D + 1)) * D := by gcongr; exact min_le_right _ _
      _ < r := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  have hcont : ∀ y ∉ T, ContinuousAt θ y := fun y hy => by
    refine tendsto_divides tendsto_const_nhds tendsto_id tendsto_const_nhds hθ fun w hw => ?_
    by_contra hne
    exact hy (hT y ⟨w, θ y, hne, hw.1.trans (hθ y).1.symm, hw.add_eq, (hθ y).add_eq⟩)
  have hinj : InjOn θ Tᶜ := by
    intro y _ y' _ h
    have h : θ y = θ y' := h
    have h1 := (hθ y).1
    have h2 := (hθ y').1
    rw [← h, h1] at h2
    have h3 : dist x y = dist x y' := mul_left_cancel₀ hs0.ne' h2
    by_cases hx : x = θ y
    · rw [← hx, dist_self] at h1
      have h4 : dist x y = 0 := (mul_eq_zero.1 h1.symm).resolve_left hs0.ne'
      have h5 : dist x y' = 0 := h3 ▸ h4
      exact (dist_eq_zero.1 h4).symm.trans (dist_eq_zero.1 h5)
    · have h4 := hN x (θ y) y y' hx (hθ y).add_eq.symm (by have := (hθ y').add_eq; rw [← h] at this; exact this.symm)
      have h5 : dist (θ y) y' = dist (θ y) y := by
        have := (hθ y').2; rw [← h] at this; rw [this, (hθ y).2, h3]
      rw [h5, sub_self, abs_zero] at h4
      exact dist_eq_zero.1 h4.symm
  refine ⟨s, ⟨hs0, hs1⟩, θ, hθ, hsrc, fun y hy => (hcont y hy).continuousWithinAt, hinj, fun y hy => ?_⟩
  have src : ∀ z ∉ T, θ z ∈ (extChartAt 𝓘(ℝ, E) x).source := fun z hz => hsrc z (hbound z hz)
  -- the map in charts
  set φ := extChartAt 𝓘(ℝ, E) y
  set φx := extChartAt 𝓘(ℝ, E) x
  have hφ : φ.symm (φ y) = y := extChartAt_to_inv y
  let U : Set E := φ.target ∩ φ.symm ⁻¹' Tᶜ
  have hUo : IsOpen U := (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y)
    hTc.isOpen_compl
  have hU : φ y ∈ U := ⟨mem_extChartAt_target y, by rw [mem_preimage, hφ]; exact hy⟩
  have h1 := image_mem_nhds_of_injOn rfl (f := fun v => φx (θ (φ.symm v))) (s := U) (hUo.mem_nhds hU) (fun v hv => by
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt φ.symm v := (continuousOn_extChartAt_symm y).continuousAt
      ((isOpen_extChartAt_target y).mem_nhds hv.1)
    have c2 : ContinuousAt φx (θ (φ.symm v)) := (continuousOn_extChartAt x).continuousAt
      ((isOpen_extChartAt_source x).mem_nhds (src _ hv.2))
    exact ContinuousAt.comp (g := φx) (f := fun v => θ (φ.symm v)) c2
      (ContinuousAt.comp (g := θ) (hcont _ hv.2) c1)) fun v hv v' hv' h => by
        exact φ.symm.injOn hv.1 hv'.1 (hinj hv.2 hv'.2 (φx.injOn (src _ hv.2) (src _ hv'.2) h))
  rw [hφ] at h1
  refine mem_of_superset h1 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact mem_image_of_mem _ (mem_image_of_mem _ hv.2)

variable [CompactSpace X]

omit [Nontrivial E] in
/-- The image of the map that shrinks the paths from `x` is open where the paths are unique. -/
theorem exists_open_shrink (hS : ShortestPaths X) (hN : NonBranching X) (x : X) {T : Set X}
    (hT : ∀ w, TwoPaths x w → w ∈ T) (hTc : IsClosed T) : ∃ s ∈ Ioo (0 : ℝ) 1, ∃ θ : X → X,
      (∀ y, Divides x y s (θ y)) ∧ (∀ y, θ y ∈ (extChartAt 𝓘(ℝ, E) x).source) ∧ ContinuousOn θ Tᶜ ∧ InjOn θ Tᶜ ∧
      ∀ y ∉ T, extChartAt 𝓘(ℝ, E) x '' (θ '' Tᶜ) ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x (θ y)) := by
  have hD : ∀ y, dist x y ≤ Metric.diam (univ : Set X) := fun y =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  obtain ⟨s, hs, θ, hθ, hsrc, h⟩ :=
    exists_open_shrink_of_bounded (E := E) hS hN x hT hTc Metric.diam_nonneg (fun y _ => hD y)
  exact ⟨s, hs, θ, hθ, fun y => hsrc y (hD y), h⟩

/-- If at most one point has two shortest paths from `x`, all points are on shortest paths from `x` to one point. -/
theorem exists_antipode (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [ChartedSpace E X] (hS : ShortestPaths X) (hN : NonBranching X) (x : X)
    (h1 : ∀ w w', TwoPaths x w → TwoPaths x w' → w = w') : ∃ w ≠ x, ∀ y, dist x y + dist y w = dist x w := by
  -- there is a point with two paths
  obtain ⟨w, hw⟩ : ∃ w, TwoPaths x w := by
    by_contra! hno
    obtain ⟨s, -, θ, -, hsrc, hc, -, hopen⟩ := exists_open_shrink (E := E) hS hN x (T := ∅)
      (fun w hw => absurd hw (hno w)) isClosed_empty
    rw [compl_empty] at hc hopen
    have k1 : IsCompact (extChartAt 𝓘(ℝ, E) x '' (θ '' univ)) :=
      (isCompact_univ.image_of_continuousOn hc).image_of_continuousOn
        ((continuousOn_extChartAt x).mono (by rintro _ ⟨y, -, rfl⟩; exact hsrc y))
    have k2 : IsOpen (extChartAt 𝓘(ℝ, E) x '' (θ '' univ)) := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩; exact hopen y (notMem_empty y))
    have k3 := (IsClopen.eq_univ ⟨k1.isClosed, k2⟩ ⟨_, mem_image_of_mem _ (mem_image_of_mem θ (mem_univ x))⟩)
    have := NormedSpace.noncompactSpace ℝ E
    exact noncompact_univ E (k3 ▸ k1)
  have hwx : w ≠ x := by
    rintro rfl
    obtain ⟨z, z', hne, -, h2, h3⟩ := hw
    rw [dist_self] at h2 h3
    have a := dist_nonneg (x := w) (y := z); have b := dist_nonneg (x := z) (y := w)
    have a' := dist_nonneg (x := w) (y := z'); have b' := dist_nonneg (x := z') (y := w)
    exact hne ((dist_eq_zero.1 (by linarith : dist w z = 0)).symm.trans (dist_eq_zero.1 (by linarith : dist w z' = 0)))
  refine ⟨w, hwx, ?_⟩
  -- the other paths can be extended
  obtain ⟨s, hs, θ, hθ, hsrc, hc, hinj, hopen⟩ := exists_open_shrink (E := E) hS hN x (T := {w})
    (fun w' hw' => h1 w' w hw' hw) isClosed_singleton
  have hext : ∀ y, y ≠ w → y ≠ x → ∃ y', dist x y < dist x y' ∧ dist x y + dist y y' = dist x y' := fun y hy hyx => by
    have hd : 0 < dist x y := dist_pos.2 hyx.symm
    obtain ⟨σ, σ0, σ1, hσ⟩ := hS x y
    have m0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
    have m1 : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
    have gx : ∀ t ∈ Icc 0 (dist x y), dist x (σ t) = t := fun t ht => by
      have := hσ 0 m0 t ht; rwa [σ0, sub_zero, abs_of_nonneg ht.1] at this
    have gy : ∀ t ∈ Icc 0 (dist x y), dist (σ t) y = dist x y - t := fun t ht => by
      have := hσ t ht _ m1; rwa [σ1, abs_of_nonneg (sub_nonneg.2 ht.2)] at this
    have hsd : s * dist x y ∈ Ioo 0 (dist x y) := ⟨mul_pos hs.1 hd, by nlinarith [hs.2]⟩
    have hz : σ (s * dist x y) = θ y := by
      by_contra hne
      have m := Ioo_subset_Icc_self hsd
      have e1 := gx _ m
      have e2 := gy _ m
      exact hy (h1 y w ⟨_, _, hne, e1.trans (hθ y).1.symm, by rw [e1, e2]; ring, (hθ y).add_eq⟩ hw)
    have c1 : ContinuousAt σ (s * dist x y) :=
      (LipschitzOnWith.continuousOn (K := 1) (s := Icc 0 (dist x y)) (.of_dist_le_mul fun a ha b hb => by
        rw [hσ a ha b hb, dist_comm, Real.dist_eq, NNReal.coe_one, one_mul])).continuousAt (Icc_mem_nhds hsd.1 hsd.2)
    have c2 := (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds (show σ (s * dist x y) ∈ _ by rw [hz]; exact hsrc y)
    have hσc : ContinuousAt (fun t => extChartAt 𝓘(ℝ, E) x (σ t)) (s * dist x y) :=
      ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E) x)
        ((continuousOn_extChartAt x).continuousAt c2) c1
    have hev := (hσc.eventually_mem (by rw [hz]; exact hopen y hy)).and (c1.eventually_mem c2)
    obtain ⟨t, ⟨⟨_, ⟨y', -, rfl⟩, ht⟩, hsrc'⟩, ht'⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (s * dist x y)))).and (Ioo_mem_nhdsGT hsd.2)).exists
    have mt : t ∈ Icc 0 (dist x y) := ⟨hsd.1.le.trans ht'.1.le, ht'.2.le⟩
    have hz' := gx t mt
    have hzy := gy t mt
    have ht0 : 0 < t := hsd.1.trans ht'.1
    have e0 : θ y' = σ t := (extChartAt 𝓘(ℝ, E) x).injOn (hsrc y') hsrc' ht
    have e1 : t = s * dist x y' := by rw [← hz', ← e0]; exact (hθ y').1
    have e2 : dist (σ t) y' = dist x y' - t := by
      have := (hθ y').add_eq; rw [e0, hz'] at this; linarith
    have hlt : dist x y < dist x y' := by
      have := ht'.1; rw [e1] at this; exact lt_of_mul_lt_mul_left this hs.1.le
    refine ⟨y', hlt, ?_⟩
    -- the point at the distance of `y` on the path to `y'`
    obtain ⟨τ, τ0, τ1, hτ⟩ := hS (σ t) y'
    rw [e2] at τ1 hτ
    have n0 : (0 : ℝ) ∈ Icc 0 (dist x y' - t) := ⟨le_rfl, by linarith [mt.2]⟩
    have n1 : dist x y' - t ∈ Icc 0 (dist x y' - t) := ⟨by linarith [mt.2], le_rfl⟩
    have n : dist x y - t ∈ Icc 0 (dist x y' - t) := ⟨by linarith [mt.2], by linarith⟩
    set p := τ (dist x y - t)
    have p1 : dist (σ t) p = dist x y - t := by
      have := hτ 0 n0 _ n; rwa [τ0, sub_zero, abs_of_nonneg n.1] at this
    have p2 : dist p y' = dist x y' - dist x y := by
      have := hτ _ n _ n1; rw [τ1, abs_of_nonneg (by linarith [n.2])] at this; rw [this]; ring
    have p3 : dist x p = dist x (σ t) + dist (σ t) p :=
      le_antisymm (dist_triangle _ _ _) (by rw [hz', p1]; linarith [dist_triangle x p y'])
    have p4 := hN x (σ t) p y (dist_pos.1 (by rw [hz']; exact ht0)) p3 (by rw [hz', hzy]; ring)
    rw [p1, hzy, sub_self, abs_zero] at p4
    rw [← dist_eq_zero.1 p4.symm, p2, dist_eq_zero.1 p4.symm]; ring
  -- the longest extension ends at `w`
  intro y
  by_cases hyx : y = x
  · rw [hyx, dist_self, zero_add]
  have hK : IsCompact {y' | dist x y + dist y y' = dist x y'} := (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  obtain ⟨y', h1', h2'⟩ := hK.exists_isMaxOn ⟨y, by simp⟩ (f := fun y' => dist x y') (by fun_prop)
  have h1' : dist x y + dist y y' = dist x y' := h1'
  by_cases hy' : y' = w
  · rw [← hy']; exact h1'
  have hyx' : y' ≠ x := by
    rintro rfl
    rw [dist_self] at h1'
    have := dist_pos.2 (Ne.symm hyx)
    linarith [dist_nonneg (x := y) (y := y')]
  obtain ⟨y'', a1, a2⟩ := hext y' hy' hyx'
  have a3 : y'' ∈ {y' | dist x y + dist y y' = dist x y'} := by
    change dist x y + dist y y'' = dist x y''
    linarith [dist_triangle x y y'', dist_triangle y y' y'']
  exact absurd (h2' a3) (not_le.2 a1)

end PhysicalMemory
