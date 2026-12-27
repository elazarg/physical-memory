module

public import PhysicalMemory.Geometry.Inclusion
public import PhysicalMemory.Geometry.Ray

/-!
# What a collapse says about shortest paths

The end of the argument in `notes/CUTPOINTS.md` for arbitrary closed spaces. If all finite orders over `X` occur over
`Y` and the spaces are not similar, then on a nonempty open set of places of `X` one of two things is true. Either each
place has at most one point to which there are two shortest paths, or certain sums of two distances have local maxima.
Both are statements about `X` alone.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Module Bundle

section Paths

variable {W : Type} [MetricSpace W]

/-- Two shortest paths give two light rays that meet only at their ends. -/
theorem TwoPaths.exists_shortRays (hW : ShortestPaths W) (hN : NonBranching W) {x w : W} (h : TwoPaths x w) (t : ℝ) :
    ∃ s₀ > 0, ∃ c c' : ℝ → ℝ × W, Magnified.ShortRay (t, x) (t + dist x w, w) s₀ c ∧
      Magnified.ShortRay (t, x) (t + dist x w, w) s₀ c' ∧ ∀ s ∈ Ioc 0 s₀, ∀ s' ∈ Ioc 0 s₀, c s ≠ c' s' := by
  obtain ⟨u, u', hne, h1, h2, h3⟩ := h
  have hc : 0 < dist x u := by
    refine lt_of_le_of_ne dist_nonneg fun k => hne ?_
    rw [← dist_eq_zero.1 k.symm, ← dist_eq_zero.1 (h1.symm.trans k.symm)]
  obtain ⟨σ, σ0, σ1, hσ⟩ := hW x u
  obtain ⟨σ', σ0', σ1', hσ'⟩ := hW x u'
  rw [← h1] at σ1' hσ' h3
  have m0 : (0 : ℝ) ∈ Icc 0 (dist x u) := ⟨le_rfl, hc.le⟩
  have m1 : dist x u ∈ Icc 0 (dist x u) := ⟨hc.le, le_rfl⟩
  have ray : ∀ (σ : ℝ → W) (v : W), σ 0 = x → σ (dist x u) = v → dist x u + dist v w = dist x w →
      (∀ s ∈ Icc 0 (dist x u), ∀ t ∈ Icc 0 (dist x u), dist (σ s) (σ t) = |t - s|) →
      Magnified.ShortRay (t, x) (t + dist x w, w) (dist x u) fun s => (t + s, σ s) := fun σ v σ0 σ1 hv hσ => by
    refine ⟨?_, by simp [σ0], fun s hs => ⟨fun k => ?_, ?_, ?_⟩⟩
    · refine (by fun_prop : ContinuousOn (fun s : ℝ => t + s) _).prodMk ?_
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
      rw [hσ a ha b hb, NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
    · have : t + s = t := (Prod.ext_iff.1 k).1
      linarith [hs.1]
    · change dist x (σ s) ≤ t + s - t
      have := hσ 0 m0 s ⟨hs.1.le, hs.2⟩
      rw [σ0, sub_zero, abs_of_pos hs.1] at this
      linarith
    · change dist (σ s) w ≤ t + dist x w - (t + s)
      have := hσ s ⟨hs.1.le, hs.2⟩ _ m1
      rw [σ1, abs_of_nonneg (sub_nonneg.2 hs.2)] at this
      linarith [dist_triangle (σ s) v w]
  refine ⟨dist x u, hc, _, _, ray σ u σ0 σ1 h2 hσ, ray σ' u' σ0' σ1' h3 hσ', fun s hs s' hs' k => hne ?_⟩
  obtain ⟨k1, k2⟩ := Prod.ext_iff.1 k
  simp only at k1 k2
  obtain rfl : s = s' := by linarith
  have ms : s ∈ Icc 0 (dist x u) := ⟨hs.1.le, hs.2⟩
  have a1 := hσ 0 m0 s ms
  have a2 := hσ s ms _ m1
  have a2' := hσ' s ms _ m1
  rw [σ0, sub_zero, abs_of_pos hs.1] at a1
  rw [σ1, abs_of_nonneg (sub_nonneg.2 ms.2)] at a2
  rw [σ1', abs_of_nonneg (sub_nonneg.2 ms.2), ← k2] at a2'
  have k3 := hN x (σ s) u u' (dist_pos.1 (by rw [a1]; exact hs.1)) (by rw [a1, a2]; ring) (by rw [a1, a2', ← h1]; ring)
  rw [a2, a2', sub_self, abs_zero] at k3
  exact dist_eq_zero.1 k3.symm

/-- A point to which there are two shortest paths is the end of all of them. -/
theorem TwoPaths.eq_of_dist (hN : NonBranching W) {x w w' : W} (h : TwoPaths x w)
    (h' : dist x w' = dist x w + dist w w') : w = w' := by
  by_contra hne
  obtain ⟨u, u', hu, h1, h2, h3⟩ := h
  have k : ∀ v, dist x v + dist v w = dist x w → dist w' v = dist w' w + dist w v := fun v hv => by
    have t1 := dist_triangle x v w'
    have t2 := dist_triangle w' w v
    rw [dist_comm v w'] at t1
    rw [dist_comm w v] at t2 ⊢
    rw [dist_comm w w'] at h'
    linarith
  have k1 := hN w' w u u' (Ne.symm hne) (k u h2) (k u' h3)
  rw [dist_comm w u, dist_comm w u', show dist u w = dist u' w by linarith, sub_self, abs_zero] at k1
  exact hu (dist_eq_zero.1 k1.symm)

/-- Two such points on shortest paths through a common point are equal. -/
theorem TwoPaths.eq_of_through (hN : NonBranching W) {x p w w' : W} (h : TwoPaths x w) (h' : TwoPaths x w') (hp : x ≠ p)
    (e : dist x w = dist x p + dist p w) (e' : dist x w' = dist x p + dist p w') : w = w' := by
  have k := hN x p w w' hp e e'
  rcases le_total (dist p w) (dist p w') with c | c
  · rw [abs_of_nonpos (by linarith)] at k
    exact h.eq_of_dist hN (by linarith)
  · rw [abs_of_nonneg (by linarith), dist_comm w w'] at k
    exact (h'.eq_of_dist hN (by linarith)).symm

end Paths

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X W : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace W]
  [ChartedSpace E' W] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

/-- If a region collapses to a light ray, each place in it has at most one point to which there are two shortest
paths. -/
theorem Magnified.twoPaths_unique {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {O : Set (ℝ × W)}
    {Ψ : ℝ × W → ℝ × ℝ × F} [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [FiniteDimensional ℝ E']
    [FiniteDimensional ℝ F] (hd : finrank ℝ E' = finrank ℝ F + 1) (hX : ShortestPaths X) (hNX : NonBranching X)
    (hW : ShortestPaths W) (hNW : NonBranching W) (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ)
    (hν : 0 < N.ν₀) {e : ℕ → ℝ × W} (he : Dense (range e)) {φ : ℕ → ℝ × W → ℝ × X}
    (H : ∀ i j, (Before (e i) (e j) → ∀ᶠ n in (l : Filter ℕ), Before (φ n (e i)) (φ n (e j))) ∧
      (Spacelike (e i) (e j) → ∀ᶠ n in (l : Filter ℕ), Spacelike (φ n (e i)) (φ n (e j))))
    (hlim : ∀ i, e i ∈ O → N.TendsTo l φ (e i) (Ψ (e i))) {z : ℝ × W} (hz : z ∈ O) {w w' : W} (hw : TwoPaths z.2 w)
    (hw' : TwoPaths z.2 w') : w = w' := by
  have pos : ∀ w, TwoPaths z.2 w → 0 < dist z.2 w := fun w hw => by
    obtain ⟨u, u', hne, h1, h2, h3⟩ := hw
    refine lt_of_le_of_ne dist_nonneg fun k => hne ?_
    have a := dist_nonneg (x := z.2) (y := u); have b := dist_nonneg (x := u) (y := w)
    have b' := dist_nonneg (x := u') (y := w)
    exact (dist_eq_zero.1 (by linarith : dist z.2 u = 0)).symm.trans (dist_eq_zero.1 (by linarith : dist z.2 u' = 0))
  have key : ∀ w, TwoPaths z.2 w → ∀ᶠ r in 𝓝 z, (Ψ r).2 = (Ψ z).2 → (Ψ z).1 ≤ (Ψ r).1 →
      Causal r (z.1 + dist z.2 w, w) := fun w hw => by
    obtain ⟨η, hη, -⟩ := Magnified.exists_images hl h he H hlim (z.1 + dist z.2 w, w)
    obtain ⟨s₀, hs₀, c, c', hc, hc', hcc⟩ := hw.exists_shortRays hW hNW z.1
    refine hη.eventually_causal hd hX hNX hl h hν hz ?_ ?_ ?_ hs₀ hc hc' hcc
    · change dist z.2 w ≤ z.1 + dist z.2 w - z.1; linarith
    · change ¬ dist z.2 w < z.1 + dist z.2 w - z.1; linarith
    · change z.1 < z.1 + dist z.2 w; linarith [pos w hw]
  have k1 : Tendsto (fun ε : ℝ => ((Ψ z).1 + ε, (Ψ z).2)) (𝓝[>] 0) (𝓝 (Ψ z)) :=
    ((by fun_prop : Continuous fun ε : ℝ => ((Ψ z).1 + ε, (Ψ z).2)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨r, ⟨⟨a1, a2⟩, a3⟩, a4⟩, hε⟩ := ((k1.eventually (h.image_mem_nhds hd hz
    (inter_mem (inter_mem (key w hw) (key w' hw')) (h.isOpen.mem_nhds hz)))).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have b1 : (Ψ r).2 = (Ψ z).2 := by rw [a4]
  have b2 : (Ψ z).1 < (Ψ r).1 := by rw [a4]; exact lt_add_of_pos_right _ hε
  have c1 : dist r.2 w ≤ z.1 + dist z.2 w - r.1 := a1 b1 b2.le
  have c2 : dist r.2 w' ≤ z.1 + dist z.2 w' - r.1 := a2 b1 b2.le
  have c3 : dist z.2 r.2 ≤ r.1 - z.1 := (h.causal hd hz a3).2 (WaveForm.le_of_line (h.mem z hz) b1.symm b2.le)
  have t1 := dist_triangle z.2 r.2 w
  have t2 := dist_triangle z.2 r.2 w'
  refine hw.eq_of_through hNW hw' (p := r.2) (fun k => b2.ne ?_) (by linarith) (by linarith)
  have k2 : dist z.2 r.2 = 0 := by rw [← k, dist_self]
  have k3 : r.1 = z.1 := by linarith
  rw [Prod.ext k3 k.symm]

variable {d : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)]

/-- Let `x₁` be between `x₀` and `x₂` on a shortest path in `U` that is a part of two shortest paths, one from `x₀` to
`w` and one from `x₂` to `w'`, and let there be two shortest paths between both pairs. Then the sum of the distances to
`w` and `w'` has a local maximum at `x₁`. -/
def SumsHaveMaxima {X : Type} [MetricSpace X] (U : Set X) : Prop :=
  ∀ x₀ ∈ U, ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ w w' : X, x₀ ≠ x₁ → x₁ ≠ x₂ → x₁ ≠ w → x₁ ≠ w' →
    dist x₀ x₂ = dist x₀ x₁ + dist x₁ x₂ → dist x₀ w = dist x₀ x₁ + dist x₁ w → dist x₂ w' = dist x₂ x₁ + dist x₁ w' →
    TwoPaths x₀ w → TwoPaths x₂ w' → ∀ᶠ p in 𝓝 x₁, dist p w + dist p w' ≤ dist x₁ w + dist x₁ w'

/-- If all finite orders over `X` occur over `Y` and the spaces are not similar, then one of two statements about
shortest paths is true on some open set of places of `X`. -/
theorem similar_or_focus (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y ∨ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      ((∀ x ∈ U, ∀ w w', TwoPaths x w → TwoPaths x w' → w = w') ∨ SumsHaveMaxima U) := by
  have := hX.compact
  have := hX.connected
  have := hY.compact
  have := hY.manifold
  have := hY.smooth
  have := hY.distance
  obtain ⟨e, he, hgen⟩ := exists_samples X
  obtain ⟨l, hl⟩ : ∃ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop := ⟨_, Ultrafilter.of_le atTop⟩
  refine (similar_or_collapses hd hX hY hXY he hgen hl).imp_right ?_
  rintro ⟨φ, hφ, h⟩
  obtain ⟨O, hO, ⟨z, hz⟩, -, -, ψ, hψ, o, C, A, v₀, ρ, K, N, τ, Ψ, c1, c2, c3, c4⟩ := h univ isOpen_univ univ_nonempty
  have hXN := hX.locallyNonBranching.nonBranching hX.shortestPaths
  have hYN := hY.locallyNonBranching.nonBranching hY.shortestPaths
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by simp
  have hm : WaveMap N.wave O fun a => (Ψ a).1 := ⟨N.isOrder hY.shortestPaths, N.contDiffOn_wave, hO,
    continuous_subtypeVal.comp_continuousOn c1, fun a ha b hb e => c2 ha hb (Subtype.ext e), fun a _ => (Ψ a).2, c3⟩
  have H : ∀ i j, (Before (e i) (e j) → ∀ᶠ n in (l : Filter ℕ), Before (delay (τ n) (φ (ψ n) (e i)))
      (delay (τ n) (φ (ψ n) (e j)))) ∧ (Spacelike (e i) (e j) → ∀ᶠ n in (l : Filter ℕ),
        Spacelike (delay (τ n) (φ (ψ n) (e i))) (delay (τ n) (φ (ψ n) (e j)))) := by
    have hψ' : Tendsto ψ l atTop := hψ.tendsto_atTop.mono_left hl
    simp only [before_delay, spacelike_delay]
    exact fun i j => ⟨fun k => hψ'.eventually (hφ.1 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ k),
      fun k => hψ'.eventually (hφ.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ k)⟩
  have hlim : ∀ i, e i ∈ O → N.TendsTo l (fun n e => delay (τ n) (φ (ψ n) e)) (e i) (Ψ (e i)) := fun i hi =>
    c4 _ ⟨i, rfl⟩ hi
  -- places of events at the time of `z`
  rcases N.ν₀_nonneg.eq_or_lt with h0 | h0
  · obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hO z hz
    refine ⟨ball z.2 (δ / 4), isOpen_ball, ⟨_, mem_ball_self (by positivity)⟩, .inr ?_⟩
    intro x₀ h₀ x₁ h₁ x₂ h₂ w w' n1 n2 n3 n4 e1 e2 e3 t1 t2
    have near : ∀ x ∈ ball z.2 (δ / 4), (z.1 + dist x₀ x, x) ∈ O := fun x hx => hδ' (by
      have a1 := mem_ball.1 h₀
      have a2 := mem_ball.1 hx
      have a3 := dist_triangle_right x₀ x z.2
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg dist_nonneg]
      exact ⟨by linarith, by linarith⟩)
    have near₀ := near x₀ h₀
    rw [dist_self, add_zero] at near₀
    exact Magnified.eventually_dist_add_le hdim hY.shortestPaths hX.shortestPaths hXN hl hm h0.symm he H hlim near₀
      (near x₁ h₁) (near x₂ h₂) n1 n2 n3 n4 e1 e2 e3 t1 t2
  · refine ⟨{x | (z.1, x) ∈ O}, hO.preimage (by fun_prop), ⟨z.2, hz⟩, .inl fun x hx w w' t1 t2 => ?_⟩
    exact Magnified.twoPaths_unique hdim hY.shortestPaths hYN hX.shortestPaths hXN hl hm h0 he H hlim (z := (z.1, x)) hx
      t1 t2

end PhysicalMemory
