module

public import PhysicalMemory.Geometry.Constant

/-!
# The limit map preserves strict comparisons

Lemma 8.9 of the geometry paper and its consequence. The limits of the samples in a nonempty open subset of the slab are
not on one null line, because then the limits of all samples in the slab and in `Z` would be. So the limits of two
strictly related samples of the slab are strictly related.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}
  [FiniteDimensional ℝ F]

/-- Places at a given distance from a place of the slab. -/
theorem Slab.exists_dist {W : Type} [MetricSpace W] {S Z : Set (ℝ × W)} {x₀ : W} {h : ℝ} (G : Slab S Z x₀ h)
    (hW : ShortestPaths W) {x : W} (hx : x ∈ ball x₀ (1000 * h)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 4 * h) :
    ∃ x' ∈ ball x₀ (1000 * h), dist x x' = r := by
  have hh := G.pos
  -- a point on a shortest path
  have key : ∀ y : W, r ≤ dist x y → ∃ x', dist x x' = r ∧ dist x' y = dist x y - r := fun y hy => by
    obtain ⟨γ, γ0, γ1, γd⟩ := hW x y
    refine ⟨γ r, ?_, ?_⟩
    · have := γd 0 ⟨le_rfl, dist_nonneg⟩ r ⟨hr, hy⟩
      rwa [γ0, sub_zero, abs_of_nonneg hr] at this
    · have := γd r ⟨hr, hy⟩ _ ⟨dist_nonneg, le_rfl⟩
      rwa [γ1, abs_of_nonneg (sub_nonneg.2 hy)] at this
  rcases le_or_gt r (dist x x₀) with k | k
  · obtain ⟨x', h1, h2⟩ := key x₀ k
    exact ⟨x', by rw [mem_ball, h2]; linarith [mem_ball.1 hx], h1⟩
  · obtain ⟨x₁, h1⟩ := G.far
    have h2 := dist_triangle_left x₀ x₁ x
    obtain ⟨x', h3, h4⟩ := key x₁ (by linarith)
    refine ⟨x', ?_, h3⟩
    have := dist_triangle_left x' x₀ x
    rw [mem_ball]; linarith

namespace Magnified

variable {W : Type} [MetricSpace W] {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {S D Z : Set (ℝ × W)}
  {φ : ℕ → ℝ × W → ℝ × X} {x₀ : W} {h e : ℝ} {f : ℝ × W → N.wave.Point} {p y a b : ℝ × W}

/-- A step to a lightlike related sample. If the limits of the samples close to `p` are on the null line `L`, then so
is the limit of a sample `y` that is lightlike related to `p`. -/
theorem Setting.mem_of_lightlike [CompactSpace W] (G : N.Setting l S D Z φ x₀ h e f) {L : Set N.wave.Point}
    (hL : ∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R)
    (hm : ∀ T : N.wave.Point, ∀ Q ∈ L, ∀ Q' ∈ L, Q ≠ Q' → N.wave.Null Q T → N.wave.Null Q' T → T ∈ L)
    (hp : p ∈ core x₀ h)
    (hpL : ∀ᶠ r in 𝓝 p, r ∈ S → f r ∈ L) (hy : y ∈ S) (hyc : y ∈ core x₀ h ∨ y ∈ Z) (hne : y.2 ≠ p.2)
    (h : |y.1 - p.1| = dist p.2 y.2) : f y ∈ L := by
  by_contra hcon
  have hwL : ∀ Q ∈ L, ∀ Q' ∈ L, Q ≠ Q' → ¬ (N.wave.Null Q (f y) ∧ N.wave.Null Q' (f y)) :=
    fun Q hQ Q' hQ' hne k => hcon (hm _ Q hQ Q' hQ' hne k.1 k.2)
  have hd : 0 < dist p.2 y.2 := dist_pos.2 hne.symm
  obtain ⟨U, hU, hUo, hUp⟩ := _root_.eventually_nhds_iff.1 (hpL.and (isOpen_core.mem_nhds hp))
  have lim : ∀ σ : ℝ, Tendsto (fun ε : ℝ => ((p.1 + σ * ε, p.2) : ℝ × W)) (𝓝[>] 0) (𝓝 p) := fun σ =>
    ((by fun_prop : Continuous fun ε : ℝ => ((p.1 + σ * ε, p.2) : ℝ × W)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have hUL : ∀ r₀ ∈ U, ∀ᶠ r in 𝓝 r₀, r ∈ S → f r ∈ L := fun r₀ hr₀ => by
    filter_upwards [hUo.mem_nhds hr₀] with r k using (hU r k).1
  rcases abs_choice (y.1 - p.1) with k | k <;> rw [k] at h
  · -- a sample before `y` and an event later than `p`
    obtain ⟨p', a1, a2⟩ := exists_before (hUo.mem_nhds hUp)
    have a3 : Causal p y := h.symm.le
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := G.dense.inter_open_nonempty _ (hUo.inter
      (isOpen_before.preimage (by fun_prop : Continuous fun z => (z, y)))) ⟨p', a1, a2.trans_causal a3⟩
    obtain ⟨ε, e1, e2⟩ := (((lim 1).eventually_mem (hUo.mem_nhds hUp)).and self_mem_nhdsWithin).exists
    have e2 : (0 : ℝ) < ε := e2
    obtain ⟨R, hR⟩ := G.eventually_eq hL z3 (.inl (hU z z1).2) ((hU z z1).1 z3) hy hyc z2 hwL (hU _ e1).2 (hUL _ e1)
      (by simp only [Before, dist_self]; linarith) hne
    exact G.not_constant (hU _ e1).2 hR
  · obtain ⟨p', a1, a2⟩ := exists_after (hUo.mem_nhds hUp)
    have a3 : Causal y p := by simp only [Causal]; rw [dist_comm]; linarith
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := G.dense.inter_open_nonempty _ (hUo.inter
      (isOpen_before.preimage (by fun_prop : Continuous fun z => (y, z)))) ⟨p', a1, a3.trans_before a2⟩
    obtain ⟨ε, e1, e2⟩ := (((lim (-1)).eventually_mem (hUo.mem_nhds hUp)).and self_mem_nhdsWithin).exists
    have e2 : (0 : ℝ) < ε := e2
    obtain ⟨R, hR⟩ := G.eventually_eq' hL z3 (.inl (hU z z1).2) ((hU z z1).1 z3) hy hyc z2 hwL (hU _ e1).2 (hUL _ e1)
      (by simp only [Before, dist_self]; linarith) hne
    exact G.not_constant (hU _ e1).2 hR

/-- The same step for events. -/
theorem Setting.eventually_of_lightlike [CompactSpace W] (G : N.Setting l S D Z φ x₀ h e f) {L : Set N.wave.Point}
    (hL : ∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R)
    (hm : ∀ T : N.wave.Point, ∀ Q ∈ L, ∀ Q' ∈ L, Q ≠ Q' → N.wave.Null Q T → N.wave.Null Q' T → T ∈ L)
    (hp : p ∈ core x₀ h)
    (hpL : ∀ᶠ r in 𝓝 p, r ∈ S → f r ∈ L) (hyc : y ∈ core x₀ h) (hne : y.2 ≠ p.2)
    (h : |y.1 - p.1| = dist p.2 y.2) : ∀ᶠ r in 𝓝 y, r ∈ S → f r ∈ L := by
  obtain ⟨U, hU, hUo, hUp⟩ := _root_.eventually_nhds_iff.1 (hpL.and (isOpen_core.mem_nhds hp))
  have hUL : ∀ r₀ ∈ U, ∀ᶠ r in 𝓝 r₀, r ∈ S → f r ∈ L := fun r₀ hr₀ => by
    filter_upwards [hUo.mem_nhds hr₀] with r k using (hU r k).1
  have key : ∀ σ : ℝ, (∀ d : ℝ, 0 ≤ d → |σ * d| = d) → p.1 = y.1 - σ * dist p.2 y.2 →
      ∀ᶠ r in 𝓝 y, r ∈ S → f r ∈ L := fun σ hσ h1 => by
    have k1 : Tendsto (fun r : ℝ × W => ((r.1 - σ * dist p.2 r.2, p.2) : ℝ × W)) (𝓝 y) (𝓝 p) := by
      refine (by fun_prop : Continuous fun r : ℝ × W => ((r.1 - σ * dist p.2 r.2, p.2) : ℝ × W)).tendsto' y p ?_
      exact Prod.ext h1.symm rfl
    filter_upwards [k1.eventually_mem (hUo.mem_nhds hUp), isOpen_core.mem_nhds hyc,
      continuousAt_snd.eventually_ne hne] with r c1 c2 c3 c4
    exact G.mem_of_lightlike hL hm (hU _ c1).2 (hUL _ c1) c4 (.inl c2) c3 (by
      simp only [sub_sub_cancel]; exact hσ _ dist_nonneg)
  rcases abs_choice (y.1 - p.1) with k | k <;> rw [k] at h
  · exact key 1 (fun d hd => by rw [one_mul, abs_of_nonneg hd]) (by linarith)
  · exact key (-1) (fun d hd => by rw [neg_one_mul, abs_neg, abs_of_nonneg hd]) (by linarith)

/-- Lemma 8.9. The limits of the samples close to an event of the slab are not on one null line. -/
theorem Setting.not_null_line [CompactSpace W] (G : N.Setting l S D Z φ x₀ h e f) {L : Set N.wave.Point}
    (hL : ∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R) (hp : p ∈ core x₀ h) (hpL : ∀ᶠ r in 𝓝 p, r ∈ S → f r ∈ L) : False := by
  have := FiniteDimensional.proper ℝ F
  have hh := G.slab.pos
  -- two different points of `L`
  obtain ⟨Q, hQ, Q', hQ', hne⟩ : ∃ Q ∈ L, ∃ Q' ∈ L, Q ≠ Q' := by
    by_contra k
    push Not at k
    obtain ⟨U, hU, hUo, hUp⟩ := _root_.eventually_nhds_iff.1 hpL
    obtain ⟨r, r1, r2⟩ := G.dense.inter_open_nonempty U hUo ⟨p, hUp⟩
    exact G.not_constant hp (hpL.mono fun r' k' hr' => k _ (k' hr') _ (hU r r1 r2))
  -- all points of the line
  set M : Set N.wave.Point := {T | N.wave.Null Q T ∧ N.wave.Null Q' T} with hM
  have hLM : L ⊆ M := fun T hT => ⟨hL _ hQ _ hT, hL _ hQ' _ hT⟩
  have hMn : ∀ T ∈ M, ∀ R ∈ M, N.wave.Null T R := fun T hT R hR =>
    null_trans G.target hne (hL _ hQ _ hQ') hT.1 hT.2 hR.1 hR.2
  have hMm : ∀ T : N.wave.Point, ∀ R ∈ M, ∀ R' ∈ M, R ≠ R' → N.wave.Null R T → N.wave.Null R' T → T ∈ M :=
    fun T R hR R' hR' k k1 k2 => ⟨null_trans G.target k (hMn _ hR _ hR') hR.1.symm hR'.1.symm k1 k2,
      null_trans G.target k (hMn _ hR _ hR') hR.2.symm hR'.2.symm k1 k2⟩
  have step : ∀ {p y : ℝ × W}, p ∈ core x₀ h → (∀ᶠ r in 𝓝 p, r ∈ S → f r ∈ M) → y ∈ core x₀ h → y.2 ≠ p.2 →
      |y.1 - p.1| = dist p.2 y.2 → ∀ᶠ r in 𝓝 y, r ∈ S → f r ∈ M := fun a b c d e =>
    G.eventually_of_lightlike hMn hMm a b c d e
  -- the limits of all samples in the slab are in `M`
  have all : core x₀ h ⊆ {p | ∀ᶠ r in 𝓝 p, r ∈ S → f r ∈ M} := by
    refine (isPreconnected_Ioo.prod (isPreconnected_ball' G.source _ _)).subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨p, hp, hpL.mono fun r k hr => hLM (k hr)⟩ ?_
    rintro ⟨t, x⟩ ⟨hc, hx⟩
    obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.1 isOpen_core _ hx
    set δ := min δ' h
    have hδ : 0 < δ := lt_min hδ' hh
    have hδh : δ ≤ h := min_le_right _ _
    have hball : ball (t, x) δ ⊆ core x₀ h := (ball_subset_ball (min_le_left _ _)).trans hball'
    obtain ⟨⟨s, y⟩, hg, hgd⟩ := Metric.mem_closure_iff.1 hc (δ / 4) (by positivity)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hgd
    obtain ⟨g1, g2⟩ := hgd
    have g1 := abs_lt.1 g1
    simp only at g1 g2
    have hmem : ∀ {t' : ℝ} {x' : W}, |t' - t| < δ → dist x' x < δ → (t', x') ∈ core x₀ h := fun a b =>
      hball (by rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]; exact ⟨a, b⟩)
    have d0 := dist_nonneg (x := x) (y := y)
    have hsy : (s, y) ∈ core x₀ h := hmem (by rw [abs_lt]; constructor <;> linarith) (by rw [dist_comm]; linarith)
    -- the event at the place `y` on the past light cone of `(t, x)`
    set t₁ := t - dist x y with ht₁
    have h1 : (t₁, y) ∈ core x₀ h := hmem (by rw [abs_lt]; constructor <;> linarith) (by rw [dist_comm]; linarith)
    have h2 : ∀ᶠ r in 𝓝 (t₁, y), r ∈ S → f r ∈ M := by
      rcases eq_or_ne t₁ s with k | k
      · rw [k]; exact hg
      have k0 : 0 < |t₁ - s| := abs_pos.2 (sub_ne_zero.2 k)
      have k1 : |t₁ - s| < δ / 2 := by rw [abs_lt]; constructor <;> linarith
      obtain ⟨y', -, b2⟩ := G.slab.exists_dist G.source hsy.2 (r := |t₁ - s| / 2) (by positivity) (by linarith)
      have b3 : y' ≠ y := dist_pos.1 (by rw [dist_comm, b2]; positivity)
      have b4 := dist_triangle y' y x
      rw [dist_comm y' y, b2, dist_comm y x] at b4
      have k2 := abs_lt.1 k1
      have b5 : ((s + t₁) / 2, y') ∈ core x₀ h := hmem (by rw [abs_lt]; constructor <;> linarith) (by linarith)
      refine step b5 (step hsy hg b5 b3 ?_) h1 b3.symm ?_
      · rw [b2, show (s + t₁) / 2 - s = (t₁ - s) / 2 by ring, abs_div, abs_two]
      · rw [dist_comm, b2, show t₁ - (s + t₁) / 2 = (t₁ - s) / 2 by ring, abs_div, abs_two]
    rcases eq_or_ne x y with k | k
    · have e : t₁ = t := by rw [ht₁, k, dist_self, sub_zero]
      rw [mem_ofPred_eq, k, ← e]; exact h2
    · exact step h1 h2 hx k (by rw [ht₁, sub_sub_cancel, abs_of_nonneg d0, dist_comm])
  refine G.not_null fun w hw w' hw' => ?_
  have key : ∀ w ∈ Z, f w ∈ M := fun w hw => by
    have k0 := G.slab.time w hw
    obtain ⟨x', c1, c2⟩ := G.slab.exists_dist G.source (G.slab.place w hw) (abs_nonneg w.1) k0.2.le
    have c3 : ((0 : ℝ), x') ∈ core x₀ h := ⟨⟨by linarith, hh⟩, c1⟩
    have c4 : w.2 ≠ x' := dist_pos.1 (by rw [c2]; linarith)
    exact G.mem_of_lightlike hMn hMm c3 (all c3) (G.slab.subset hw) (.inr hw) c4
      (by simp only [sub_zero]; rw [dist_comm, c2])
  exact hMn _ (key w hw) _ (key w' hw')

/-- The limits of strictly related samples of the slab are strictly related. -/
theorem Setting.before [CompactSpace W] (G : N.Setting l S D Z φ x₀ h e f) (ha : a ∈ S) (hac : a ∈ core x₀ h)
    (hb : b ∈ S) (hbc : b ∈ core x₀ h) (hab : Before a b) : N.wave.Before (f a) (f b) := by
  have := FiniteDimensional.proper ℝ F
  have hle := G.samples.le_of_before G.le_atTop ha hb hab (G.lim a ha (.inl hac)) (G.lim b hb (.inl hbc))
  by_contra hn
  have n1 : ∀ᶠ p in 𝓝 a, p ∈ core x₀ h := isOpen_core.mem_nhds hac
  obtain ⟨p, ⟨h1, h2⟩, h3⟩ := exists_after (n1.and hab.eventually_left)
  have n2 : ∀ᶠ r in 𝓝 p, r ∈ core x₀ h := isOpen_core.mem_nhds h1
  -- the points between the two limits are on one null line
  refine G.not_null_line (L := {T : N.wave.Point | N.wave.Le (f a) T ∧ N.wave.Le T (f b)}) ?_ h1 (by
    filter_upwards [h3.eventually_right, n2, h2.eventually_left] with r k1 k2 k3 hr
    exact ⟨G.samples.le_of_before G.le_atTop ha hr k1 (G.lim a ha (.inl hac)) (G.lim r hr (.inl k2)),
      G.samples.le_of_before G.le_atTop hr hb k3 (G.lim r hr (.inl k2)) (G.lim b hb (.inl hbc))⟩)
  rintro T ⟨k1, k2⟩ R ⟨k3, k4⟩
  have left : ∀ {T : N.wave.Point}, N.wave.Le (f a) T → N.wave.Le T (f b) →
      N.wave.Null (f a) T ∧ N.wave.Null (f b) T := fun {T} k1 k2 =>
    ⟨WaveForm.null_of_le k1 fun k => hn ((N.order G.target).before_of_before_of_le _ _ _ k k2),
      (WaveForm.null_of_le k2 fun k => hn ((N.order G.target).before_of_le_of_before _ _ _ k1 k)).symm⟩
  by_cases e : f a = f b
  · have k5 : T = f a := (N.order G.target).antisymm _ _ (by rw [e]; exact k2) k1
    have k6 : R = f a := (N.order G.target).antisymm _ _ (by rw [e]; exact k4) k3
    rw [k5, k6]; exact null_refl _
  · exact null_trans G.target e (WaveForm.null_of_le hle hn) (left k1 k2).1 (left k1 k2).2 (left k3 k4).1
      (left k3 k4).2

end Magnified

end PhysicalMemory
