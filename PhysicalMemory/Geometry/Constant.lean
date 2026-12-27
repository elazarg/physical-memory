module

public import PhysicalMemory.Geometry.Slab

/-!
# The limit map is not constant on an open set

Lemma 8.8 of the geometry paper. The limits `f w` of the images of the samples `w` in the slab and in `Z` preserve the
order. If the limits of the samples in `Z` are not on one null line, then `f` is not constant on the samples of any
nonempty open subset of the slab.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- A function on a dense set that is constant close to every point of a connected set is constant close to it. -/
theorem IsPreconnected.exists_eventually_eq {Z M : Type*} [TopologicalSpace Z] {s S : Set Z} {f : Z → M}
    (hs : _root_.IsPreconnected s) (hne : s.Nonempty) (hS : Dense S)
    (h : ∀ p ∈ s, ∃ R, ∀ᶠ r in 𝓝 p, r ∈ S → f r = R) : ∃ R, ∀ p ∈ s, ∀ᶠ r in 𝓝 p, r ∈ S → f r = R := by
  obtain ⟨p₀, h0⟩ := hne
  obtain ⟨R, hR⟩ := h p₀ h0
  refine ⟨R, fun p hp => hs.subset_of_closure_inter_subset (u := {p | ∀ᶠ r in 𝓝 p, r ∈ S → f r = R})
    isOpen_setOfPred_eventually_nhds ⟨p₀, h0, hR⟩ (fun p hp => ?_) hp⟩
  obtain ⟨R', hR'⟩ := h p hp.2
  obtain ⟨U, hU, hUo, hUp⟩ := _root_.eventually_nhds_iff.1 hR'
  obtain ⟨p', h1, h2⟩ := mem_closure_iff.1 hp.1 U hUo hUp
  obtain ⟨U', hU', hUo', hUp'⟩ := _root_.eventually_nhds_iff.1 h2
  obtain ⟨r, ⟨h3, h4⟩, h5⟩ := hS.inter_open_nonempty _ (hUo.inter hUo') ⟨p', h1, hUp'⟩
  have e : R' = R := (hU r h3 h5).symm.trans (hU' r h4 h5)
  exact e ▸ hR'

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}
  [FiniteDimensional ℝ F]

namespace Magnified

variable {W : Type} [MetricSpace W]

/-- The assumptions in the proof of Proposition 8.2 after the choice of the magnified coordinates. The images of the
samples in the slab and in `Z` converge, and `f` gives their limits. -/
structure Setting (N : Magnified C A v₀ ρ K) (l : Ultrafilter ℕ) (S D Z : Set (ℝ × W)) (φ : ℕ → ℝ × W → ℝ × X) (x₀ : W)
    (h e : ℝ) (f : ℝ × W → N.wave.Point) : Prop where
  target : ShortestPaths X
  le_atTop : (l : Filter ℕ) ≤ atTop
  e_pos : 0 < e
  extends_target : Extends X (2 * N.β) e
  source : ShortestPaths W
  nonBranching : NonBranching W
  threePoints : ThreePoints W
  dense : Dense S
  /-- No two samples are lightlike related. -/
  related : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Before p q ∨ Before q p ∨ Spacelike p q
  extendable : ExtendableIn (ball x₀ (1000 * h))
  samples : N.Samples l S D φ
  slab : Slab S Z x₀ h
  mem_nhds : ∀ p : ℝ × W, |p.1| ≤ 3000 * h → p.2 ∈ ball x₀ (1000 * h) → D ∈ 𝓝 p
  lim : ∀ w ∈ S, w ∈ core x₀ h ∨ w ∈ Z → N.TendsTo l φ w (f w)
  not_null : ¬ ∀ w ∈ Z, ∀ w' ∈ Z, N.wave.Null (f w) (f w')

variable {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {S D Z : Set (ℝ × W)} {φ : ℕ → ℝ × W → ℝ × X} {x₀ : W}
  {h e : ℝ} {f : ℝ × W → N.wave.Point} {z w r₀ : ℝ × W} {P : N.wave.Point}

theorem Setting.reverse (G : N.Setting l S D Z φ x₀ h e f) :
    N.reverse.Setting l (reflect ⁻¹' S) (reflect ⁻¹' D) (reflect ⁻¹' Z) (fun n p => reflect (φ n (reflect p))) x₀ h e
      fun p => N.flipPoint (f (reflect p)) where
  target := G.target
  le_atTop := G.le_atTop
  e_pos := G.e_pos
  extends_target := G.extends_target
  source := G.source
  nonBranching := G.nonBranching
  threePoints := G.threePoints
  dense := G.dense.preimage (reflectHomeo W).isOpenMap
  related p hp q hq hne := by
    have k := G.related _ hq _ hp fun k => hne ((reflectHomeo W).injective k.symm)
    simpa only [before_reflect, spacelike_reflect] using k
  extendable := G.extendable
  samples := G.samples.reverse
  slab := G.slab.reverse
  mem_nhds p h1 h2 := (reflectHomeo W).continuous.continuousAt.preimage_mem_nhds
    (G.mem_nhds (reflect p) (by simpa only [reflect, abs_neg] using h1) h2)
  lim p hp hp' := by
    have k := (G.lim (reflect p) hp (hp'.imp (fun k => ⟨⟨neg_lt_neg k.1.2, by
      have := k.1.1; change -p.1 < h; linarith⟩, k.2⟩) id)).reverse'
    rwa [reflect_reflect] at k
  not_null k := G.not_null fun w hw w' hw' => by
    have k := (reverse_null G.target).1 (k (reflect w) (by rwa [mem_preimage, reflect_reflect]) (reflect w')
      (by rwa [mem_preimage, reflect_reflect]))
    simpa only [reflect_reflect] using k

omit [FiniteDimensional ℝ F] in
theorem Setting.place (G : N.Setting l S D Z φ x₀ h e f) (hw : w ∈ core x₀ h ∨ w ∈ Z) : w.2 ∈ ball x₀ (1000 * h) :=
  hw.elim (fun k => k.2) (G.slab.place w)

/-- The first claim in the proof of Lemma 8.8. If `f` is constant close to `z`, then the limits of all samples that are
spacelike separated from `z` are on one null line. -/
theorem Setting.exists_line [CompactSpace W] (G : N.Setting l S D Z φ x₀ h e f) (hz : z ∈ S) (hzc : z ∈ core x₀ h)
    (hP : ∀ᶠ r in 𝓝 z, r ∈ S → f r = P) : ∃ L : Set N.wave.Point, P ∈ L ∧ (∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R) ∧
      ∀ w ∈ S, w ∈ core x₀ h ∨ w ∈ Z → Spacelike z w → f w ∈ L := by
  have hh := G.slab.pos
  have hV := hP.and (isOpen_core.mem_nhds hzc)
  set V := {r | (r ∈ S → f r = P) ∧ r ∈ core x₀ h}
  have hV : V ∈ 𝓝 z := hV
  obtain ⟨L, hPL, hL, hstep⟩ := G.samples.exists_line G.target G.le_atTop G.e_pos G.extends_target G.source
    G.nonBranching G.threePoints G.dense isOpen_ball G.extendable hzc.2 hz hV (P := P)
    fun σ hσ => by have k := G.lim σ hσ.1 (.inl hσ.2.2); rwa [hσ.2.1 hσ.1] at k
  have step : ∀ w ∈ S, ∀ w' ∈ S, w ∈ core x₀ h ∨ w ∈ Z → w' ∈ core x₀ h ∨ w' ∈ Z → Spacelike z w' →
      Before w w' ∨ Before w' w → f w ∈ L → f w' ∈ L := fun w hw w' hw' h1 h2 h3 h4 h5 => by
    have k1 := G.place h2
    have k2 := dist_triangle_right z.2 w'.2 x₀
    have k3 : dist z.2 w'.2 < 2000 * h := by linarith [mem_ball.1 k1, mem_ball.1 hzc.2]
    have k4 := dist_nonneg (x := z.2) (y := w'.2)
    refine hstep w hw w' hw' h4 _ h5 _ (G.lim w hw h1) (G.lim w' hw' h2)
      (exists_laterProbe G.dense hV (G.mem_nhds _ ?_ k1) (isOpen_ball.mem_nhds k1) h3)
      (exists_earlierProbe G.dense hV (G.mem_nhds _ ?_ k1) (isOpen_ball.mem_nhds k1) h3) <;>
    · simp only [abs_le]; constructor <;> linarith [hzc.1.1, hzc.1.2]
  have main : ∀ w ∈ S, w ∈ core x₀ h → Spacelike z w → f w ∈ L := fun w hw hwc hzw => by
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_section hzw
    have gc : ∀ x ∈ ball x₀ (1000 * h), g x ∈ core x₀ h := fun x hx =>
      ⟨⟨(lt_min hzc.1.1 hwc.1.1).trans_le (g4 x).2.2.1, (g4 x).2.2.2.trans_lt (max_lt hzc.1.2 hwc.1.2)⟩, by
        rw [(g4 x).1]; exact hx⟩
    have hΓ : IsPreconnected (g '' ball x₀ (1000 * h)) := (isPreconnected_ball' G.source _ _).image _ g1.continuousOn
    have key := hΓ.subset_of_closure_inter_subset (u := {p | ∀ᶠ r in 𝓝 p, r ∈ S → f r ∈ L})
      isOpen_setOfPred_eventually_nhds
      ⟨z, ⟨z.2, hzc.2, g2⟩, hP.mono fun r k hr => by rw [k hr]; exact hPL⟩ (by
        rintro _ ⟨hp, x, hx, rfl⟩
        rcases eq_or_ne x z.2 with rfl | hxz
        · rw [g2]; exact hP.mono fun r k hr => by rw [k hr]; exact hPL
        set p := g x
        have p1 : ∀ᶠ r in 𝓝 p, r ∈ core x₀ h ∧ Spacelike z r :=
          Filter.Eventually.and (isOpen_core.mem_nhds (gc x hx)) ((g4 x).2.1 hxz).eventually_right
        -- a later sample
        obtain ⟨U, hU, hUo, hUp⟩ := _root_.eventually_nhds_iff.1 p1
        obtain ⟨p', a1, a2⟩ := exists_after (hUo.mem_nhds hUp)
        obtain ⟨w₁, ⟨b1, b2⟩, b3⟩ := G.dense.inter_open_nonempty _ (hUo.inter
          (isOpen_before.preimage (by fun_prop : Continuous fun y => (p, y)))) ⟨p', a1, a2⟩
        have b2 : Before p w₁ := b2
        have p2 := p1.and b2.eventually_left
        have hw₁ : f w₁ ∈ L := by
          obtain ⟨U', hU', hUo', hUp'⟩ := _root_.eventually_nhds_iff.1 p2
          obtain ⟨p'', c1, c2⟩ := mem_closure_iff.1 hp U' hUo' hUp'
          obtain ⟨U'', hU'', hUo'', hUp''⟩ := _root_.eventually_nhds_iff.1 c2
          obtain ⟨r, ⟨d1, d2⟩, d3⟩ := G.dense.inter_open_nonempty _ (hUo'.inter hUo'') ⟨p'', c1, hUp''⟩
          exact step r d3 w₁ b3 (.inl (hU' r d1).1.1) (.inl (hU w₁ b1).1) (hU w₁ b1).2 (.inl (hU' r d1).2)
            (hU'' r d2 d3)
        exact p2.mono fun r k hr => step w₁ b3 r hr (.inl (hU w₁ b1).1) (.inl k.1.1) k.1.2 (.inr k.2) hw₁)
    exact (key ⟨w.2, hwc.2, g3⟩ : ∀ᶠ r in 𝓝 w, r ∈ S → f r ∈ L).self_of_nhds hw
  refine ⟨L, hPL, hL, fun w hw hw' hzw => hw'.elim (fun k => main w hw k hzw) fun k => ?_⟩
  obtain ⟨w', h1, h2, h3⟩ := G.slab.exists_related G.dense hzc k hzw
  exact step w' h1.1 w hw (.inl h1.2) hw' hzw h3 (main w' h1.1 h1.2 h2)

/-- The second part of the proof of Lemma 8.8. The limits of the samples close to `r₀` are on the null line `L`, and
`w` is later than a sample `z` whose limit is on `L`, while the limit of `w` is not. Then `f` is constant close to
`r₀`. -/
theorem Setting.eventually_eq (G : N.Setting l S D Z φ x₀ h e f) {L : Set N.wave.Point}
    (hL : ∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R) (hz : z ∈ S) (hzc : z ∈ core x₀ h ∨ z ∈ Z) (hzL : f z ∈ L) (hw : w ∈ S)
    (hwc : w ∈ core x₀ h ∨ w ∈ Z) (hzw : Before z w)
    (hwL : ∀ Q ∈ L, ∀ Q' ∈ L, Q ≠ Q' → ¬ (N.wave.Null Q (f w) ∧ N.wave.Null Q' (f w))) (hr₀ : r₀ ∈ core x₀ h)
    (hr : ∀ᶠ r in 𝓝 r₀, r ∈ S → f r ∈ L) (hy : Before w (r₀.1 + dist r₀.2 w.2, w.2)) (hne : w.2 ≠ r₀.2) :
    ∃ R, ∀ᶠ r in 𝓝 r₀, r ∈ S → f r = R := by
  have := FiniteDimensional.proper ℝ F
  have hh := G.slab.pos
  have hwp := G.place hwc
  have hD : D ∈ 𝓝 (r₀.1 + dist r₀.2 w.2, w.2) := by
    refine G.mem_nhds _ ?_ hwp
    have k2 := dist_triangle_right r₀.2 w.2 x₀
    have k4 := dist_nonneg (x := r₀.2) (y := w.2)
    simp only [abs_le]
    constructor <;> linarith [mem_ball.1 hwp, mem_ball.1 hr₀.2, hr₀.1.1, hr₀.1.2]
  -- one of two inequalities
  have one : ∀ r ∈ S, ∀ r' ∈ S, r ∈ core x₀ h → r' ∈ core x₀ h → f r ∈ L → f r' ∈ L →
      (∃ y ∈ (D ∩ {y | Before w y}) ∩ S, Before r y ∧ Spacelike r' y) → N.wave.Le (f r) (f r') := by
    rintro r hr r' hr' c c' hL1 hL2 ⟨y, ⟨⟨y1, y2⟩, y3⟩, y4, y5⟩
    rcases (hL _ hL1 _ hL2).1 with k | k
    · exact k
    by_contra k'
    have hne : f r' ≠ f r := fun k => k' (k ▸ (N.order G.target).refl _)
    refine G.samples.notMem_past' G.target G.le_atTop hr' y3 y5 (G.lim r' hr' (.inl c')) ?_
    exact mem_interior_of_not_null G.target G.le_atTop G.e_pos G.extends_target (G.samples.near y ⟨y3, y1⟩)
      (G.samples.mem_past G.target G.le_atTop hr y3 y4 (G.lim r hr (.inl c))) k hne
      (G.samples.mem_past G.target G.le_atTop hw y3 y2 (G.lim w hw hwc))
      (G.samples.le_of_before G.le_atTop hz hw hzw (G.lim z hz hzc) (G.lim w hw hwc)) (hL _ hzL _ hL2) (hL _ hzL _ hL1)
      (hwL _ hL2 _ hL1 hne)
  have hsep := localIn_separates G.source G.nonBranching G.threePoints G.dense (z := r₀) hne (by
    obtain ⟨ε, hε, hext⟩ := G.extendable
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    filter_upwards [isOpen_ball.mem_nhds hwp, isOpen_ne.mem_nhds hne] with x hx hx'
      using hext x hx _ hr₀.2 hx' δ hδ.1.le hδ.2) (inter_mem hD hy.eventually_right)
  have hr' := hr.and (isOpen_core.mem_nhds hr₀)
  obtain ⟨V, hV, hVo, hVr⟩ := _root_.eventually_nhds_iff.1 hr'
  obtain ⟨δ, h1, h2, h3⟩ := (hsep.and ((eventually_box_subset (hVo.mem_nhds hVr)).and self_mem_nhdsWithin)).exists
  obtain ⟨r₁, h4, h5⟩ := h1 r₀ (mem_box (le_of_lt h3))
  rw [nhds_prod_eq, eventually_prod_iff] at h5
  obtain ⟨p, hp, p', hp', h5⟩ := h5
  obtain ⟨U, hU, hUo, hUr⟩ := _root_.eventually_nhds_iff.1 (hp'.and (hVo.mem_nhds (h2 h4)))
  obtain ⟨σ, s1, s2⟩ := G.dense.inter_open_nonempty U hUo ⟨_, hUr⟩
  obtain ⟨s3, s4⟩ := hU σ s1
  refine ⟨f σ, ?_⟩
  filter_upwards [hp, hVo.mem_nhds hVr] with r k1 k2 k3
  have k4 := h5 k1 s3
  have a1 := hV r k2
  have a2 := hV σ s4
  exact (N.order G.target).antisymm _ _ (one r k3 σ s2 a1.2 a2.2 (a1.1 k3) (a2.1 s2) k4.1)
    (one σ s2 r k3 a2.2 a1.2 (a2.1 s2) (a1.1 k3) k4.2)

/-- A sample of `Z` whose limit is not on the null line. -/
theorem Setting.exists_off (G : N.Setting l S D Z φ x₀ h e f) {L : Set N.wave.Point}
    (hL : ∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R) : ∃ w ∈ Z, f w ∉ L ∧
      ∀ Q ∈ L, ∀ Q' ∈ L, Q ≠ Q' → ¬ (N.wave.Null Q (f w) ∧ N.wave.Null Q' (f w)) := by
  have := FiniteDimensional.proper ℝ F
  by_contra hcon
  push Not at hcon
  refine G.not_null fun w hw w' hw' => ?_
  by_cases h2 : ∃ Q ∈ L, ∃ Q' ∈ L, Q ≠ Q'
  · obtain ⟨Q, h2, Q', h3, h4⟩ := h2
    -- all limits are null related to both points
    have key : ∀ w ∈ Z, N.wave.Null Q (f w) ∧ N.wave.Null Q' (f w) := fun w hw => by
      by_cases k : f w ∈ L
      · exact ⟨hL _ h2 _ k, hL _ h3 _ k⟩
      · obtain ⟨R, a1, R', a2, a3, a4, a5⟩ := hcon w hw k
        exact ⟨null_trans G.target a3 (hL _ a1 _ a2) (hL _ a1 _ h2) (hL _ a2 _ h2) a4 a5,
          null_trans G.target a3 (hL _ a1 _ a2) (hL _ a1 _ h3) (hL _ a2 _ h3) a4 a5⟩
    exact null_trans G.target h4 (hL _ h2 _ h3) (key w hw).1 (key w hw).2 (key w' hw').1 (key w' hw').2
  · have key : ∀ w ∈ Z, f w ∈ L := fun w hw => by
      by_contra k
      obtain ⟨R, a1, R', a2, a3, -⟩ := hcon w hw k
      exact h2 ⟨R, a1, R', a2, a3⟩
    exact hL _ (key w hw) _ (key w' hw')

/-- The statement of `Setting.eventually_eq` for a sample `w` before `z`. -/
theorem Setting.eventually_eq' (G : N.Setting l S D Z φ x₀ h e f) {L : Set N.wave.Point}
    (hL : ∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R) (hz : z ∈ S) (hzc : z ∈ core x₀ h ∨ z ∈ Z) (hzL : f z ∈ L) (hw : w ∈ S)
    (hwc : w ∈ core x₀ h ∨ w ∈ Z) (hzw : Before w z)
    (hwL : ∀ Q ∈ L, ∀ Q' ∈ L, Q ≠ Q' → ¬ (N.wave.Null Q (f w) ∧ N.wave.Null Q' (f w))) (hr₀ : r₀ ∈ core x₀ h)
    (hr : ∀ᶠ r in 𝓝 r₀, r ∈ S → f r ∈ L) (hy : Before (r₀.1 - dist r₀.2 w.2, w.2) w) (hne : w.2 ≠ r₀.2) :
    ∃ R, ∀ᶠ r in 𝓝 r₀, r ∈ S → f r = R := by
  have hcore : ∀ {p : ℝ × W}, p ∈ core x₀ h → reflect p ∈ core x₀ h := fun {p} k =>
    ⟨⟨neg_lt_neg k.1.2, by have := k.1.1; change -p.1 < h; linarith⟩, k.2⟩
  have hc : ∀ {p : ℝ × W}, p ∈ core x₀ h ∨ p ∈ Z → reflect p ∈ core x₀ h ∨ reflect p ∈ reflect ⁻¹' Z := fun k =>
    k.imp hcore fun k => by rwa [mem_preimage, reflect_reflect]
  have cr : Continuous (reflect : ℝ × W → ℝ × W) := (reflectHomeo W).continuous
  have lim : ∀ p : ℝ × W, Tendsto (reflect : ℝ × W → ℝ × W) (𝓝 (reflect p)) (𝓝 p) := fun p => by
    have k := cr.tendsto (reflect p); rwa [reflect_reflect] at k
  obtain ⟨R, hR⟩ := G.reverse.eventually_eq (L := N.flipPoint '' L) (z := reflect z) (w := reflect w)
    (r₀ := reflect r₀) (by
      rintro _ ⟨T, hT, rfl⟩ _ ⟨R, hR, rfl⟩
      exact (reverse_null G.target).2 (hL T hT R hR))
    (by rwa [mem_preimage, reflect_reflect]) (hc hzc) ⟨f z, hzL, by rw [reflect_reflect]⟩
    (by rwa [mem_preimage, reflect_reflect]) (hc hwc) (before_reflect.2 hzw) (by
      rintro _ ⟨Q, hQ, rfl⟩ _ ⟨Q', hQ', rfl⟩ hne ⟨k1, k2⟩
      rw [reflect_reflect] at k1 k2
      exact hwL Q hQ Q' hQ' (fun k => hne (by rw [k])) ⟨(reverse_null G.target).1 k1, (reverse_null G.target).1 k2⟩)
    (hcore hr₀) (((lim r₀).eventually hr).mono fun r k hr => ⟨_, k hr, rfl⟩) (by
      have e : ((reflect r₀).1 + dist (reflect r₀).2 (reflect w).2, (reflect w).2) =
        reflect (r₀.1 - dist r₀.2 w.2, w.2) :=
          Prod.ext (by change -r₀.1 + dist r₀.2 w.2 = -(r₀.1 - dist r₀.2 w.2); ring) rfl
      rw [e]; exact before_reflect.2 hy) hne
  refine ⟨N.flipPoint.symm R, ?_⟩
  filter_upwards [(cr.tendsto r₀).eventually hR] with r k hr
  rw [← k (by rwa [mem_preimage, reflect_reflect]), reflect_reflect, N.flipPoint.symm_apply_apply]

/-- Lemma 8.8. The limit map is not constant on the samples close to an event of the slab. -/
theorem Setting.not_constant [CompactSpace W] (G : N.Setting l S D Z φ x₀ h e f) {z₀ : ℝ × W} (hz₀ : z₀ ∈ core x₀ h)
    (hP₀ : ∀ᶠ r in 𝓝 z₀, r ∈ S → f r = P) : False := by
  have := FiniteDimensional.proper ℝ F
  have hh := G.slab.pos
  -- a sample `z`
  obtain ⟨U, hU, hUo, hUz⟩ := _root_.eventually_nhds_iff.1 (hP₀.and (isOpen_core.mem_nhds hz₀))
  obtain ⟨z, hz1, hz⟩ := G.dense.inter_open_nonempty U hUo ⟨_, hUz⟩
  have hzc := (hU z hz1).2
  have hP : ∀ᶠ r in 𝓝 z, r ∈ S → f r = P := by
    filter_upwards [hUo.mem_nhds hz1] with r hr using (hU r hr).1
  have hzP := hP.self_of_nhds hz
  obtain ⟨L, hPL, hL, hzL⟩ := G.exists_line hz hzc hP
  obtain ⟨w, hwZ, hwL, hwL'⟩ := G.exists_off hL
  have hw := G.slab.subset hwZ
  have hwt := G.slab.time w hwZ
  have hwt' := abs_lt.1 hwt.2
  have hzt := abs_lt.2 hzc.1
  have hzw : Before z w ∨ Before w z := by
    rcases G.related z hz w hw (fun k => by rw [k] at hzt; linarith) with k | k | k
    · exact .inl k
    · exact .inr k
    · exact absurd (hzL w hw (.inr hwZ) k) hwL
  -- a ball of places far from `z` and `w`
  obtain ⟨x', x'', b1, b2, b3⟩ := G.slab.exists_far G.source hzc hwZ hzw
  set V := Ioo (-h) h ×ˢ ball x' (20 * h) with hV
  have hVc : V ⊆ core x₀ h := fun r hr => ⟨hr.1, b1 hr.2⟩
  have hVo : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have hzV : ∀ r ∈ V, Spacelike z r := fun r hr => by
    refine lt_trans ?_ (b3 _ hr.2).1
    rw [abs_lt]; constructor <;> linarith [hr.1.1, hr.1.2, hzc.1.1, hzc.1.2]
  have hVw : ∀ r ∈ V, Spacelike r w := fun r hr => by
    refine Spacelike.symm (lt_trans ?_ (b3 _ hr.2).2)
    rw [abs_lt]; constructor <;> linarith [hr.1.1, hr.1.2]
  have hVL : ∀ r₀ ∈ V, ∀ᶠ r in 𝓝 r₀, r ∈ S → f r ∈ L := fun r₀ hr₀ => by
    filter_upwards [hVo.mem_nhds hr₀] with r k1 k2 using hzL r k2 (.inl (hVc k1)) (hzV r k1)
  have hloc : ∀ r₀ ∈ V, ∃ R, ∀ᶠ r in 𝓝 r₀, r ∈ S → f r = R := fun r₀ hr₀ => by
    have k1 := (b3 _ hr₀.2).2
    have hne : w.2 ≠ r₀.2 := dist_pos.1 (by linarith)
    rw [dist_comm] at k1
    rcases hzw with k | k
    · refine G.eventually_eq hL hz (.inl hzc) (hzP ▸ hPL) hw (.inr hwZ) k hwL' (hVc hr₀) (hVL r₀ hr₀) ?_ hne
      simp only [Before, dist_self]; linarith [hr₀.1.1]
    · refine G.eventually_eq' hL hz (.inl hzc) (hzP ▸ hPL) hw (.inr hwZ) k hwL' (hVc hr₀) (hVL r₀ hr₀) ?_ hne
      simp only [Before, dist_self]; linarith [hr₀.1.2]
  have p1 : ((0 : ℝ), x') ∈ V := ⟨⟨by linarith, hh⟩, mem_ball_self (by linarith)⟩
  have p2 : ((0 : ℝ), x'') ∈ V := ⟨⟨by linarith, hh⟩, by rw [mem_ball, dist_comm, b2]; linarith⟩
  obtain ⟨R, hR⟩ := IsPreconnected.exists_eventually_eq
    (isPreconnected_Ioo.prod (isPreconnected_ball' G.source x' (20 * h))) ⟨_, p1⟩ G.dense hloc
  -- two samples that are far from each other
  have near : ∀ x : W, ((0 : ℝ), x) ∈ V → ∃ r ∈ S, r ∈ V ∧ dist r.2 x < h := fun x hx => by
    obtain ⟨r, ⟨a1, a2⟩, a3⟩ := G.dense.inter_open_nonempty _ (hVo.inter
      ((isOpen_ball (x := x) (ε := h)).preimage continuous_snd)) ⟨_, hx, mem_ball_self hh⟩
    exact ⟨r, a3, a1, a2⟩
  obtain ⟨z₁, c1, c2, c3⟩ := near x' p1
  obtain ⟨z₂, d1, d2, d3⟩ := near x'' p2
  have hzz : 10 * h < dist z₁.2 z₂.2 := by
    have k1 := dist_triangle4 x' z₁.2 z₂.2 x''
    rw [b2, dist_comm x'] at k1
    linarith
  obtain ⟨L₁, e1, e2, e3⟩ := G.exists_line c1 (hVc c2) (hR z₁ c2)
  obtain ⟨L₂, g1, g2, g3⟩ := G.exists_line d1 (hVc d2) (hR z₂ d2)
  have hRw : R ≠ f w := fun k => hwL (by
    rw [← k, ← (hR z₁ c2).self_of_nhds c1]; exact hzL z₁ c1 (.inl (hVc c2)) (hzV z₁ c2))
  have w1 := e3 w hw (.inr hwZ) (hVw z₁ c2)
  have w2 := g3 w hw (.inr hwZ) (hVw z₂ d2)
  have key : ∀ w' ∈ Z, N.wave.Null R (f w') ∧ N.wave.Null (f w) (f w') := fun w' hw' => by
    rcases G.slab.spacelike_or (hVc c2) (hVc d2) hzz hw' with k | k
    · have k := e3 w' (G.slab.subset hw') (.inr hw') k
      exact ⟨e2 _ e1 _ k, e2 _ w1 _ k⟩
    · have k := g3 w' (G.slab.subset hw') (.inr hw') k
      exact ⟨g2 _ g1 _ k, g2 _ w2 _ k⟩
  exact G.not_null fun w' hw' w'' hw'' => null_trans G.target hRw (e2 _ e1 _ w1) (key w' hw').1 (key w' hw').2
    (key w'' hw'').1 (key w'' hw'').2

end Magnified

end PhysicalMemory
