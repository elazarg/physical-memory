module

public import PhysicalMemory.Geometry.Cut
public import PhysicalMemory.Geometry.Probe
public import PhysicalMemory.Geometry.LinesReverse

/-!
# Two probes on one light ray

Proposition 7 of `notes/CUTPOINTS.md`. Suppose that a region collapses to a point. If there are two light rays from `z`
to `y`, and two from `y'` to `z'`, where `z` and `z'` are on one light ray, then no event of the region is spacelike to
both `y` and `y'`. The two half-spaces of Lemma 6 have the same boundary.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Module

/-- An affine function that vanishes on an open set is zero. -/
theorem eq_zero_of_nhds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : G →L[ℝ] ℝ} {P Q : G}
    (h : ∀ᶠ D in 𝓝 Q, f (D - P) = 0) : f = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have hτ : Tendsto (fun τ : ℝ => Q + τ • w) (𝓝[>] 0) (𝓝 Q) := by
    have k : Continuous fun τ : ℝ => Q + τ • w := by fun_prop
    have k' := k.tendsto 0
    rw [zero_smul, add_zero] at k'
    exact k'.mono_left nhdsWithin_le_nhds
  obtain ⟨τ, k1, k2⟩ := ((hτ.eventually h).and self_mem_nhdsWithin).exists
  have k0 := h.self_of_nhds
  have e : Q + τ • w - P = Q - P + τ • w := by abel
  rw [e, map_add, k0, zero_add, map_smul, smul_eq_mul] at k1
  exact (mul_eq_zero.1 k1).resolve_left (ne_of_gt k2)

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X W : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace W]
  [ChartedSpace E' W] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

/-- Two shortest paths give two light rays that start close to the first event. -/
theorem _root_.PhysicalMemory.TwoPaths.twoRays (hW : ShortestPaths W) (hN : NonBranching W) {x w : W} (h : TwoPaths x w)
    {O : Set (ℝ × W)} {t : ℝ} (hO : O ∈ 𝓝 (t, x)) : TwoRays O (t, x) (t + dist x w, w) := by
  obtain ⟨u, u', hne, h1, h2, h3⟩ := h
  have hc : 0 < dist x u := by
    refine lt_of_le_of_ne dist_nonneg fun k => hne ?_
    rw [← dist_eq_zero.1 k.symm, ← dist_eq_zero.1 (h1.symm.trans k.symm)]
  obtain ⟨σ, σ0, σ1, hσ⟩ := hW x u
  obtain ⟨σ', σ0', σ1', hσ'⟩ := hW x u'
  rw [← h1] at σ1' hσ'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hO
  set s := min (δ / 2) (dist x u / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have m0 : (0 : ℝ) ∈ Icc 0 (dist x u) := ⟨le_rfl, hc.le⟩
  have m1 : dist x u ∈ Icc 0 (dist x u) := ⟨hc.le, le_rfl⟩
  have ms : s ∈ Icc 0 (dist x u) := ⟨hs.le, (min_le_right _ _).trans (by linarith)⟩
  have a1 := hσ 0 m0 s ms
  have a2 := hσ s ms _ m1
  have a1' := hσ' 0 m0 s ms
  have a2' := hσ' s ms _ m1
  rw [σ0, sub_zero, abs_of_pos hs] at a1
  rw [σ0', sub_zero, abs_of_pos hs] at a1'
  rw [σ1, abs_of_nonneg (sub_nonneg.2 ms.2)] at a2
  rw [σ1', abs_of_nonneg (sub_nonneg.2 ms.2)] at a2'
  have hmem : ∀ v, dist x v = s → (t + s, v) ∈ O := fun v hv => hball (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hs, dist_comm v, hv, max_self]
    exact (min_le_left _ _).trans_lt (by linarith))
  refine ⟨_, hmem _ a1, _, hmem _ a1', ?_, ?_, ?_, ?_, ?_⟩
  · -- the paths do not meet again
    change |t + s - (t + s)| < dist (σ s) (σ' s)
    rw [sub_self, abs_zero]
    refine dist_pos.2 fun k => hne (dist_eq_zero.1 ?_)
    have k1 := hN x (σ s) u u' (dist_pos.1 (by rwa [a1])) (by rw [a1, a2]; ring) (by
      rw [k, a1', a2', ← h1]; ring)
    rw [← k1, a2, k, a2', sub_self, abs_zero]
  · change dist x (σ s) ≤ t + s - t; rw [a1]; linarith
  · change dist x (σ' s) ≤ t + s - t; rw [a1']; linarith
  · change dist (σ s) w ≤ t + dist x w - (t + s)
    linarith [dist_triangle (σ s) u w]
  · change dist (σ' s) w ≤ t + dist x w - (t + s)
    linarith [dist_triangle (σ' s) u' w]

variable {N : Magnified C A v₀ ρ K} {P Q R : ℝ × ℝ × F}

/-- If `ν₀ = 0`, the limit is Minkowski space: `sep` is a quadratic form of the difference. -/
theorem sep_eq_of_eq_zero (h0 : N.ν₀ = 0) (P Q : ℝ × ℝ × F) : N.wave.sep P Q = (Q.1 - P.1) * (Q.2.1 - P.2.1) -
    C.form A (N.args₀ 0 0) (0, Q.2.2 - P.2.2) (0, Q.2.2 - P.2.2) := by
  have e : ∀ v v', N.wave.form v v' = C.form A (N.args₀ 0 0) := fun v v' => by
    change C.form A (N.args₀ v v') = _
    simp only [args₀, h0, zero_mul]
  set B := C.form A (N.args₀ 0 0)
  have h1 : ∀ w : F × F, ‖w.1 - w.2‖ ^ 2 / 2 ≤ B w w := fun w => by
    have := N.wave.le_diag (N.mem_dom_of_eq_zero h0 0) w; rwa [e] at this
  have h2 : ∀ z : F, B (z, z) (z, z) = 0 := fun z => by
    have := N.wave.diag_eq_zero 0 (N.mem_dom_of_eq_zero h0 0) z; rwa [e] at this
  -- the mixed terms vanish, because the form is not negative
  have h3 : ∀ z x : F, B (z, z) (0, x) + B (0, x) (z, z) = 0 := fun z x => by
    have k : ∀ t : ℝ, 0 ≤ B (0, x) (0, x) + t * (B (z, z) (0, x) + B (0, x) (z, z)) := fun t => by
      have k1 := h1 ((0, x) + t • (z, z))
      have k2 : (0 : ℝ) ≤ ‖((0, x) + t • (z, z) : F × F).1 - ((0, x) + t • (z, z) : F × F).2‖ ^ 2 / 2 := by positivity
      have k3 := k2.trans k1
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h2] at k3
      linarith
    by_contra hne
    have k1 := k (-(B (0, x) (0, x) + 1) / (B (z, z) (0, x) + B (0, x) (z, z)))
    rw [div_mul_cancel₀ _ hne] at k1
    linarith
  have h4 : ((P.2.2, Q.2.2) : F × F) = (P.2.2, P.2.2) + (0, Q.2.2 - P.2.2) := by simp
  rw [WaveForm.sep, e, h4]
  simp only [map_add, add_apply, h2]
  linarith [h3 P.2.2 (Q.2.2 - P.2.2)]

/-- The bilinear form of Minkowski space. -/
noncomputable def pair (N : Magnified C A v₀ ρ K) (w x : ℝ × ℝ × F) : ℝ := w.1 * x.2.1 + x.1 * w.2.1 -
  (C.form A (N.args₀ 0 0) (0, w.2.2) (0, x.2.2) + C.form A (N.args₀ 0 0) (0, x.2.2) (0, w.2.2))

theorem sep_add (h0 : N.ν₀ = 0) (P w x : ℝ × ℝ × F) (τ : ℝ) :
    N.wave.sep P (P + (w + τ • x)) = N.wave.sep P (P + w) + τ * N.pair w x + τ ^ 2 * N.wave.sep P (P + x) := by
  have e : ∀ a b : F, ((0, a + τ • b) : F × F) = (0, a) + τ • (0, b) := fun a b => by simp
  simp only [sep_eq_of_eq_zero h0, add_sub_cancel_left, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, e,
    map_add, map_smul, add_apply, smul_apply, smul_eq_mul, pair]
  ring

/-- `sep` depends only on the difference. -/
theorem sep_shift (h0 : N.ν₀ = 0) (P Q w : ℝ × ℝ × F) : N.wave.sep P (P + w) = N.wave.sep Q (Q + w) := by
  simp only [sep_eq_of_eq_zero h0, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]

theorem sep_self (h0 : N.ν₀ = 0) (P : ℝ × ℝ × F) : N.wave.sep P P = 0 := by
  have e : ((0, 0) : F × F) = 0 := rfl
  simp [sep_eq_of_eq_zero h0, e]

variable [FiniteDimensional ℝ F]

/-- The quadratic form of the tangent cone is `sep`. -/
theorem cone_eq_sep (h0 : N.ν₀ = 0) (P w : ℝ × ℝ × F) : N.cone P w = N.wave.sep P (P + w) := by
  have h1 := N.tendsto_wave_sep (m := 𝓝[≠] (0 : ℝ)) (D := fun _ => P) (τ := id) (N.mem_dom_of_eq_zero h0 _)
    tendsto_const_nhds nhdsWithin_le_nhds self_mem_nhdsWithin w
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have h2 := sep_add h0 P 0 w τ
  have e : ((0, 0) : F × F) = 0 := rfl
  have e1 : N.pair 0 w = 0 := by simp [pair, e]
  rw [zero_add, add_zero, sep_self h0, e1, mul_zero, zero_add, zero_add] at h2
  simp only [id, h2]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hτ)]

theorem polar_eq_pair (h0 : N.ν₀ = 0) (P w x : ℝ × ℝ × F) : N.polar P w x = N.pair w x := by
  have h1 := N.cone_add_smul (P := P) w x 1
  have h2 := sep_add h0 P w x 1
  simp only [cone_eq_sep h0] at h1
  linarith

/-- A linear function that is not positive on the strict future and vanishes at a null vector is a negative multiple of
the product with this vector. -/
theorem eq_pair (h0 : N.ν₀ = 0) {f : ℝ × ℝ × F →L[ℝ] ℝ} (hf : f ≠ 0) {P n : ℝ × ℝ × F}
    (hP : ∀ D, N.wave.Before P D → f (D - P) ≤ 0) (hn : N.wave.Le P (P + n)) (hn0 : n ≠ 0) (hfn : f n = 0) :
    ∃ c > 0, ∀ x, f x = -(c * N.pair n x) := by
  have hdom := N.mem_dom_of_eq_zero h0
  have hd : N.IsDirection P f := ⟨hf, fun w hv hw => by
    have k := hP (P + w) ⟨by simpa using hv, by rwa [← cone_eq_sep h0]⟩
    rwa [add_sub_cancel_left] at k⟩
  have hv : 0 < n.2.1 ∨ n.2.1 = 0 ∧ 0 < n.1 := by
    rcases hn.1.eq_or_lt with k | k
    · refine .inr ⟨by simpa using k.symm, ?_⟩
      obtain ⟨k1, k2⟩ := hn.eq_of_eq (hdom _) k
      have k1 : n.2 = 0 := by simpa using k1.symm
      have k2 : 0 ≤ n.1 := by simpa using k2
      exact lt_of_le_of_ne k2 fun k3 => hn0 (Prod.ext k3.symm k1)
    · exact .inl (by simpa using k)
  obtain ⟨c, hc, h⟩ := hd.eq_polar (hdom _) (by rw [cone_eq_sep h0]; exact hn.2.1) hv hfn
  exact ⟨c, hc, fun x => by rw [h, polar_eq_pair h0]⟩

variable [FiniteDimensional ℝ E'] {l : Ultrafilter ℕ} {O : Set (ℝ × W)} {Ψ : ℝ × W → ℝ × ℝ × F} {y y' z z' m : ℝ × W}
  {η η' : ℕ → ℝ × X}

omit [FiniteDimensional ℝ F] in
theorem contDiffOn_wave (N : Magnified C A v₀ ρ K) :
    ContDiffOn ℝ 2 (fun x : ℝ × ℝ => N.wave.form x.1 x.2) (N.wave.dom ×ˢ N.wave.dom) := fun x hx => by
  refine ContDiffAt.contDiffWithinAt ?_
  have k : ContDiff ℝ 2 fun x : ℝ × ℝ => N.args₀ x.1 x.2 := by unfold args₀; fun_prop
  exact ContDiffAt.comp (g := C.form A) (f := fun x : ℝ × ℝ => N.args₀ x.1 x.2) x
    (N.good.contDiffAt _ (N.args₀_mem hx.1 hx.2)) k.contDiffAt

/-- The embedding with the reversed time. -/
theorem _root_.PhysicalMemory.WaveMap.reverse (hX : ShortestPaths X) (h : WaveMap N.wave O Ψ) :
    WaveMap N.reverse.wave (reflect ⁻¹' O) (fun e => flip (Ψ (reflect e))) where
  isOrder := have := FiniteDimensional.proper ℝ F; N.reverse.isOrder hX
  contDiffOn := N.reverse.contDiffOn_wave
  isOpen := h.isOpen.preimage (reflectHomeo W).continuous
  continuousOn := (flip (F := F)).continuous.comp_continuousOn
    (h.continuousOn.comp (reflectHomeo W).continuous.continuousOn fun _ k => k)
  injOn a ha b hb k := (reflectHomeo W).injective (h.injOn ha hb ((flip (F := F)).injective k))
  mem a ha := N.reverse_mem_dom.2 (h.mem _ ha)
  before a ha b hb := by
    rw [← before_reflect, h.before _ hb _ ha]
    exact (reverse_before hX (P := ⟨_, h.mem _ hb⟩) (Q := ⟨_, h.mem _ ha⟩)).symm

/-- Proposition 7, in terms of events. No event of the region is spacelike to both probes. -/
theorem not_spacelike_both (hd : finrank ℝ E' = finrank ℝ F + 1) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)
    (h : WaveMap N.wave O Ψ) (h0 : N.ν₀ = 0) (hη : N.Probe l O Ψ y η)
    (hη' : N.reverse.Probe l (reflect ⁻¹' O) (fun e => flip (Ψ (reflect e))) (reflect y') η')
    (hz : z ∈ O) (hm : m ∈ O) (hz' : z' ∈ O) (hzm : Causal z m) (hmz : Causal m z') (hne : z ≠ m) (hne' : m ≠ z')
    (hzz : ¬ Before z z') (hmy : Causal m y) (hlt : m.1 < y.1) (hym : Causal y' m) (hlt' : y'.1 < m.1)
    (hzy : ¬ Before z y) (hzy' : ¬ Before y' z') (hr : TwoRays O z y)
    (hr' : TwoRays (reflect ⁻¹' O) (reflect z') (reflect y')) : ∀ e ∈ O, ¬ (Spacelike e y ∧ Spacelike e y') := by
  have rr : ∀ e : ℝ × W, reflect (reflect e) = e := reflect_reflect
  have hdom := N.mem_dom_of_eq_zero h0
  obtain ⟨f, f0, f1, f2, f3⟩ := hη.exists_halfSpace hd hX hl h h0 hz hm hzm hmy hlt hzy hr
  obtain ⟨g, g0, g1, g2, g3⟩ := hη'.exists_halfSpace hd hX hl (h.reverse hX) h0 (z := reflect z') (m := reflect m)
    (by rwa [mem_preimage, rr]) (by rwa [mem_preimage, rr]) (causal_reflect.2 hmz) (causal_reflect.2 hym)
    (neg_lt_neg hlt') (mt before_reflect.1 hzy') hr'
  simp only [rr] at g1 g2
  -- the second function in the coordinates of the first
  let g' : ℝ × ℝ × F →L[ℝ] ℝ := flipDirection g
  have hg' : ∀ x, g' x = -g (flip x) := flipDirection_apply g
  have e1 : ∀ w, Ψ m + w - Ψ m = w := fun w => add_sub_cancel_left _ _
  have k1 : ∀ D, N.wave.Before (Ψ m) D → g' (D - Ψ m) ≤ 0 := fun D hD => by
    -- the opposite point is strictly before `Ψ m`
    let D' := Ψ m - (D - Ψ m)
    have c1 : N.wave.Before D' (Ψ m) := by
      refine ⟨by have := hD.1; simp only [D', Prod.snd_sub, Prod.fst_sub]; linarith, ?_⟩
      have c2 := sep_shift h0 D' (Ψ m) (D - Ψ m)
      rw [show D' + (D - Ψ m) = Ψ m by simp [D'], add_sub_cancel] at c2
      rw [c2]; exact hD.2
    have c2 := g1 (flip D') ((reverse_before hX (P := ⟨D', hdom _⟩) (Q := ⟨Ψ m, hdom _⟩)).2 c1)
    rw [hg', ← map_neg, ← map_neg]
    rwa [← map_sub, show D' - Ψ m = -(D - Ψ m) by simp [D']] at c2
  have L1 := (h.causal hd hz hm).1 hzm
  have L2 := (h.causal hd hm hz').1 hmz
  have k0 : ∀ {a b}, a ∈ O → b ∈ O → a ≠ b → Ψ b - Ψ a ≠ 0 := fun ha hb hab k =>
    hab (h.injOn ha hb (sub_eq_zero.1 k).symm)
  -- both functions are given by the null line
  have n1 : N.wave.Le (Ψ m) (Ψ m + (Ψ m - Ψ z)) := by
    have c := sep_shift h0 (Ψ m) (Ψ z) (Ψ m - Ψ z)
    rw [add_sub_cancel (Ψ z)] at c
    refine ⟨by have := L1.1; simp; linarith, by rw [c]; exact L1.2.1, fun k => ?_⟩
    have := L1.2.2 (by simp at k; linarith)
    simp; linarith
  obtain ⟨c, hc, hf⟩ := eq_pair h0 f0 f1 n1 (k0 hz hm hne) f2
  have n2 : N.wave.Le (Ψ m) (Ψ m + (Ψ z' - Ψ m)) := by rwa [add_sub_cancel]
  have k2 : g' (Ψ z' - Ψ m) = 0 := by
    rw [hg', ← map_neg, ← map_neg, neg_sub, map_sub]; exact g2
  obtain ⟨c', hc', hg⟩ := eq_pair h0 (flipDirection_ne_zero g0) k1 n2 (k0 hm hz' hne') k2
  -- the two null vectors are orthogonal, since their sum is null
  have hsep : ∀ {a b}, a ∈ O → b ∈ O → Causal a b → ¬ Before a b → N.wave.sep (Ψ a) (Ψ b) = 0 := fun ha hb k k' => by
    have c1 := (h.causal hd ha hb).1 k
    have c2 : ¬ N.wave.Before (Ψ _) (Ψ _) := mt (h.before _ ha _ hb).2 k'
    rcases c1.1.eq_or_lt with c3 | c3
    · have c4 := (c1.eq_of_eq (hdom _) c3).1
      rw [sep_eq_of_eq_zero h0, c4]
      have e : ((0, 0) : F × F) = 0 := rfl
      simp [e]
    · exact le_antisymm (not_lt.1 fun k => c2 ⟨c3, k⟩) c1.2.1
  have k3 : N.pair (Ψ m - Ψ z) (Ψ z' - Ψ m) = 0 := by
    have c1 := sep_add h0 (Ψ z) (Ψ m - Ψ z) (Ψ z' - Ψ m) 1
    have c2 := hsep hz hm hzm fun k => hzz (k.trans_causal hmz)
    have c3 := hsep hm hz' hmz fun k => hzz (hzm.trans_before k)
    have c4 := hsep hz hz' (hzm.trans hmz) hzz
    have c5 := sep_shift h0 (Ψ z) (Ψ m) (Ψ z' - Ψ m)
    rw [add_sub_cancel] at c5
    rw [one_smul, show Ψ z + (Ψ m - Ψ z + (Ψ z' - Ψ m)) = Ψ z' by abel, add_sub_cancel, c4, c2, c5, c3] at c1
    linarith
  have k4 : f (Ψ z' - Ψ m) = 0 := by rw [hf, k3, mul_zero, neg_zero]
  obtain ⟨c'', hc'', hf'⟩ := eq_pair h0 f0 f1 n2 (k0 hm hz' hne') k4
  -- the values of `f` and `g'` have the same sign
  intro e he ⟨s1, s2⟩
  refine f0 (eq_zero_of_nhds (P := Ψ m) (Q := Ψ e) ?_)
  have s3 : ∀ᶠ x in 𝓝 e, f (Ψ x - Ψ m) = 0 := by
    filter_upwards [s1.eventually_left, s2.eventually_left, h.isOpen.mem_nhds he] with x a1 a2 a3
    have b1 := not_lt.1 fun k => f3 x a3 k a1
    have b2 := not_lt.1 fun k => g3 (reflect x) (by rwa [mem_preimage, rr]) k (by
      rw [spacelike_reflect]; exact a2.symm)
    simp only [rr] at b2
    rw [← map_sub, ← neg_nonneg, ← hg', hg] at b2
    rw [hf'] at b1 ⊢
    have b3 : N.pair (Ψ z' - Ψ m) (Ψ x - Ψ m) = 0 := by
      refine le_antisymm ?_ ?_
      · by_contra! k; linarith [mul_pos hc' k]
      · by_contra! k; linarith [mul_neg_of_pos_of_neg hc'' k]
    rw [b3, mul_zero, neg_zero]
  filter_upwards [h.image_mem_nhds hd he s3]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Every event has images under the maps `φ n` with the same relations to the events in `O`, although it need not be a
sample. The images are those of samples that converge to it. -/
theorem exists_images (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ) {e : ℕ → ℝ × W}
    (he : Dense (range e)) {φ : ℕ → ℝ × W → ℝ × X} (H : ∀ i j, (Before (e i) (e j) →
      ∀ᶠ n in (l : Filter ℕ), Before (φ n (e i)) (φ n (e j))) ∧ (Spacelike (e i) (e j) →
      ∀ᶠ n in (l : Filter ℕ), Spacelike (φ n (e i)) (φ n (e j))))
    (hlim : ∀ i, e i ∈ O → N.TendsTo l φ (e i) (Ψ (e i))) (y : ℝ × W) : ∃ η : ℕ → ℝ × X, N.Probe l O Ψ y η ∧
      N.reverse.Probe l (reflect ⁻¹' O) (fun e => flip (Ψ (reflect e))) (reflect y) (fun n => reflect (η n)) := by
  classical
  -- samples `e (D j)` with the relations of `y` to the first `j` samples
  have h1 : ∀ j, ∃ k, ∀ i ≤ j, (Before (e i) y → Before (e i) (e k)) ∧ (Before y (e i) → Before (e k) (e i)) ∧
      (Spacelike (e i) y → Spacelike (e i) (e k)) := fun j => by
    have k : ∀ᶠ x in 𝓝 y, ∀ i ∈ Finset.range (j + 1), (Before (e i) y → Before (e i) x) ∧
        (Before y (e i) → Before x (e i)) ∧ (Spacelike (e i) y → Spacelike (e i) x) := by
      refine (Finset.eventually_all _).2 fun i _ => ?_
      refine (eventually_imp_distrib_left.2 fun k => k.eventually_right).and
        ((eventually_imp_distrib_left.2 fun k => k.eventually_left).and
          (eventually_imp_distrib_left.2 fun k => k.eventually_right))
    obtain ⟨_, k1, ⟨m, rfl⟩⟩ := mem_closure_iff_nhds.1 (he y) _ k
    exact ⟨m, fun i hi => k1 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
  choose D hD using h1
  let R (n j : ℕ) : Prop := ∀ i ∈ Finset.range (j + 1), (Before (e i) y → Before (φ n (e i)) (φ n (e (D j)))) ∧
    (Before y (e i) → Before (φ n (e (D j))) (φ n (e i))) ∧ (Spacelike (e i) y → Spacelike (φ n (e i)) (φ n (e (D j))))
  have hR : ∀ j, ∀ᶠ n in (l : Filter ℕ), R n j := fun j => by
    refine (Finset.eventually_all _).2 fun i hi => ?_
    obtain ⟨k1, k2, k3⟩ := hD j i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    exact (eventually_imp_distrib_left.2 fun k => (H _ _).1 (k1 k)).and
      ((eventually_imp_distrib_left.2 fun k => (H _ _).1 (k2 k)).and
        (eventually_imp_distrib_left.2 fun k => (H _ _).2 (k3 k)))
  let k (n : ℕ) : ℕ := Nat.findGreatest (R n) n
  have hk : ∀ j, ∀ᶠ n in (l : Filter ℕ), j ≤ k n ∧ R n (k n) := fun j => by
    filter_upwards [hR j, hl (eventually_ge_atTop j)] with n h1 h2
    exact ⟨Nat.le_findGreatest h2 h1, Nat.findGreatest_spec (P := R n) h2 h1⟩
  let η (n : ℕ) : ℝ × X := φ n (e (D (k n)))
  have hη : ∀ i, ∀ᶠ n in (l : Filter ℕ), (Before (e i) y → Before (φ n (e i)) (η n)) ∧
      (Before y (e i) → Before (η n) (φ n (e i))) ∧ (Spacelike (e i) y → Spacelike (φ n (e i)) (η n)) := fun i =>
    (hk i).mono fun n h => h.2 i (Finset.mem_range.2 (Nat.lt_succ_of_le h.1))
  have hsample : ∀ U : Set (ℝ × W), IsOpen U → U.Nonempty → ∃ i, e i ∈ U := fun U hU hne => by
    obtain ⟨_, k1, ⟨i, rfl⟩⟩ := he.inter_open_nonempty U hU hne; exact ⟨i, k1⟩
  -- events of `O` just before and just after `x`, among the samples with an open property
  have hpast : ∀ x ∈ O, ∀ U ∈ 𝓝 x, ∃ i, e i ∈ U ∧
      ∀ᶠ n in (l : Filter ℕ), Before (φ n (e i)) (N.event n (Ψ x)) := fun x hx U hU => by
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (h.isOpen.mem_nhds hx))
    obtain ⟨b, b1, b2⟩ := exists_before (hVo.mem_nhds hxV)
    obtain ⟨i, i1, i2⟩ := hsample (V ∩ {b | Before b x}) (hVo.inter
      (isOpen_before.preimage (by fun_prop : Continuous fun b => (b, x)))) ⟨b, b1, b2⟩
    obtain ⟨a, a1, a2⟩ := hlim i (hV i1).2
    refine ⟨i, (hV i1).1, ?_⟩
    filter_upwards [a2, N.eventually_before hl a1 tendsto_const_nhds (h.mem _ (hV i1).2) (h.mem _ hx)
      ((h.before _ (hV i1).2 _ hx).1 i2)] with n c1 c2 using c1 ▸ c2
  have hfut : ∀ x ∈ O, ∀ U ∈ 𝓝 x, ∃ i, e i ∈ U ∧
      ∀ᶠ n in (l : Filter ℕ), Before (N.event n (Ψ x)) (φ n (e i)) := fun x hx U hU => by
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (h.isOpen.mem_nhds hx))
    obtain ⟨b, b1, b2⟩ := exists_after (hVo.mem_nhds hxV)
    obtain ⟨i, i1, i2⟩ := hsample (V ∩ {b | Before x b}) (hVo.inter
      (isOpen_before.preimage (by fun_prop : Continuous fun b => (x, b)))) ⟨b, b1, b2⟩
    obtain ⟨a, a1, a2⟩ := hlim i (hV i1).2
    refine ⟨i, (hV i1).1, ?_⟩
    filter_upwards [a2, N.eventually_before hl tendsto_const_nhds a1 (h.mem _ hx) (h.mem _ (hV i1).2)
      ((h.before _ hx _ (hV i1).2).1 i2)] with n c1 c2 using c1 ▸ c2
  refine ⟨η, ⟨fun x hx k => ?_, fun x hx k => ?_⟩, ⟨fun x hx k => ?_, fun x hx k => ?_⟩⟩
  · obtain ⟨i, k1, k2⟩ := hfut x hx _ k.eventually_left
    filter_upwards [k2, hη i] with n c1 c2 using (c1.trans (c2.1 k1)).causal
  · obtain ⟨i, k1, k2⟩ := hpast x hx _ k.eventually_left
    filter_upwards [k2, hη i] with n c1 c2 using fun c => (c2.2.2 k1).not_causal (c1.trans_causal c).causal
  · have k : Before y (reflect x) := by rw [← reflect_reflect x] at k; exact before_reflect.1 k
    obtain ⟨i, k1, k2⟩ := hpast _ hx _ k.eventually_right
    filter_upwards [k2, hη i] with n c1 c2
    rw [N.reverse_event, causal_reflect]
    exact ((c2.2.1 k1).trans c1).causal
  · have k : Spacelike (reflect x) y := by
      rw [← reflect_reflect x, spacelike_reflect] at k; exact k.symm
    obtain ⟨i, k1, k2⟩ := hfut _ hx _ k.eventually_left
    filter_upwards [k2, hη i] with n c1 c2
    rw [N.reverse_event, causal_reflect]
    exact fun c => (c2.2.2 k1).symm.not_causal (c.trans c1.causal)

/-- Proposition 7. Let `x₁` be between `x₀` and `x₂` on a shortest path that is a part of two shortest paths, one from
`x₀` to `w` and one from `x₂` to `w'`. If there are two shortest paths between both pairs, and the region that collapses
to a point contains a light ray over the path from `x₀` to `x₂`, then the sum of the distances to `w` and `w'` has a
local maximum at `x₁`. -/
theorem eventually_dist_add_le (hd : finrank ℝ E' = finrank ℝ F + 1) (hX : ShortestPaths X) (hW : ShortestPaths W)
    (hN : NonBranching W) (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ) (h0 : N.ν₀ = 0) {e : ℕ → ℝ × W}
    (he : Dense (range e)) {φ : ℕ → ℝ × W → ℝ × X} (H : ∀ i j, (Before (e i) (e j) →
      ∀ᶠ n in (l : Filter ℕ), Before (φ n (e i)) (φ n (e j))) ∧ (Spacelike (e i) (e j) →
      ∀ᶠ n in (l : Filter ℕ), Spacelike (φ n (e i)) (φ n (e j))))
    (hlim : ∀ i, e i ∈ O → N.TendsTo l φ (e i) (Ψ (e i))) {x₀ x₁ x₂ w w' : W} {t : ℝ} (hz : (t, x₀) ∈ O)
    (hm : (t + dist x₀ x₁, x₁) ∈ O) (hz' : (t + dist x₀ x₂, x₂) ∈ O) (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h1w : x₁ ≠ w)
    (h1w' : x₁ ≠ w') (e1 : dist x₀ x₂ = dist x₀ x₁ + dist x₁ x₂) (e2 : dist x₀ w = dist x₀ x₁ + dist x₁ w)
    (e3 : dist x₂ w' = dist x₂ x₁ + dist x₁ w') (hw : TwoPaths x₀ w) (hw' : TwoPaths x₂ w') :
    ∀ᶠ p in 𝓝 x₁, dist p w + dist p w' ≤ dist x₁ w + dist x₁ w' := by
  set y : ℝ × W := (t + dist x₀ w, w) with hy
  set y' : ℝ × W := (t + dist x₀ x₂ - dist x₂ w', w') with hy'
  obtain ⟨η, hη, -⟩ := exists_images hl h he H hlim y
  obtain ⟨η', -, hη'⟩ := exists_images hl h he H hlim y'
  have p01 := dist_pos.2 h01
  have p12 := dist_pos.2 h12
  have p1w := dist_pos.2 h1w
  have p1w' := dist_pos.2 h1w'
  rw [dist_comm x₂ x₁] at e3
  have hr' : TwoRays (reflect ⁻¹' O) (reflect (t + dist x₀ x₂, x₂)) (reflect y') := by
    have k := hw'.twoRays hW hN (O := reflect ⁻¹' O) (t := -(t + dist x₀ x₂))
      ((h.isOpen.preimage (reflectHomeo W).continuous).mem_nhds (by
        change reflect (reflect (t + dist x₀ x₂, x₂)) ∈ O; rwa [reflect_reflect]))
    have e4 : reflect y' = (-(t + dist x₀ x₂) + dist x₂ w', w') := by simp only [hy', reflect]; congr 1; ring
    rw [e4]; exact k
  have key := not_spacelike_both hd hX hl h h0 hη hη' hz hm hz' (z := (t, x₀)) (m := (t + dist x₀ x₁, x₁))
    (z' := (t + dist x₀ x₂, x₂)) (by change dist x₀ x₁ ≤ t + dist x₀ x₁ - t; linarith)
    (by change dist x₁ x₂ ≤ t + dist x₀ x₂ - (t + dist x₀ x₁); linarith) (fun k => h01 (Prod.ext_iff.1 k).2)
    (fun k => h12 (Prod.ext_iff.1 k).2) (by change ¬ dist x₀ x₂ < t + dist x₀ x₂ - t; linarith)
    (by change dist x₁ w ≤ t + dist x₀ w - (t + dist x₀ x₁); linarith)
    (by change t + dist x₀ x₁ < t + dist x₀ w; linarith)
    (by change dist w' x₁ ≤ t + dist x₀ x₁ - (t + dist x₀ x₂ - dist x₂ w'); rw [dist_comm]; linarith)
    (by change t + dist x₀ x₂ - dist x₂ w' < t + dist x₀ x₁; linarith)
    (by change ¬ dist x₀ w < t + dist x₀ w - t; linarith)
    (by change ¬ dist w' x₂ < t + dist x₀ x₂ - (t + dist x₀ x₂ - dist x₂ w'); rw [dist_comm]; linarith)
    (hw.twoRays hW hN (h.isOpen.mem_nhds hz)) hr'
  -- the event in the middle between the two cones
  let T (p : W) : ℝ := t + dist x₀ x₁ + (dist x₁ w - dist p w + (dist p w' - dist x₁ w')) / 2
  have hT : Continuous fun p => (T p, p) := by fun_prop
  have hT1 : T x₁ = t + dist x₀ x₁ := by simp [T]
  have c1 : ∀ᶠ p in 𝓝 x₁, (T p, p) ∈ O := hT.continuousAt.eventually_mem (h.isOpen.mem_nhds (by rw [hT1]; exact hm))
  have c2 : ∀ᶠ p in 𝓝 x₁, T p < t + dist x₀ w :=
    (continuous_fst.comp hT).continuousAt.eventually_lt_const (by
      change T x₁ < _; rw [hT1]; linarith)
  have c3 : ∀ᶠ p in 𝓝 x₁, t + dist x₀ x₂ - dist x₂ w' < T p :=
    (continuous_fst.comp hT).continuousAt.eventually_const_lt (by
      change _ < T x₁; rw [hT1]; linarith)
  filter_upwards [c1, c2, c3] with p k1 k2 k3
  by_contra! k
  refine key _ k1 ⟨?_, ?_⟩
  · change |t + dist x₀ w - T p| < dist p w
    rw [abs_of_pos (sub_pos.2 k2)]; simp only [T]; linarith
  · change |t + dist x₀ x₂ - dist x₂ w' - T p| < dist p w'
    rw [abs_of_neg (sub_neg.2 k3)]; simp only [T]; linarith

end Magnified

end PhysicalMemory
