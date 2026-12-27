module

public import PhysicalMemory.Geometry.Pairs
public import PhysicalMemory.Geometry.NullLine

/-!
# The limits of the samples around the region

Lemma 8.6 of the geometry paper. In the magnified coordinates two events `P₀` and `Q₀` around the images of the samples
in a finite set `Z` have the least Lorentzian distance among the pairs around these images. Then the limits of the
images are not on one null line, because then there would be a pair with a smaller distance close to the first and the
last of the limits.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- A finite nonempty set has a first element for a total and transitive relation. -/
theorem exists_first {ι : Type*} {r : ι → ι → Prop} {Z : Set ι} (hZ : Z.Finite) (hne : Z.Nonempty)
    (ht : ∀ a b c, r a b → r b c → r a c) (h : ∀ a ∈ Z, ∀ b ∈ Z, r a b ∨ r b a) : ∃ a ∈ Z, ∀ b ∈ Z, r a b := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert a Z _ _ ih =>
    have haa : r a a := (h a (mem_insert _ _) a (mem_insert _ _)).elim id id
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · exact ⟨a, mem_insert _ _, by rintro b (rfl | hb); exacts [haa, absurd hb (notMem_empty _)]⟩
    · obtain ⟨b, hb, hb'⟩ := ih hZ fun x hx y hy => h x (mem_insert_of_mem _ hx) y (mem_insert_of_mem _ hy)
      rcases h a (mem_insert _ _) b (mem_insert_of_mem _ hb) with k | k
      · exact ⟨a, mem_insert _ _, by rintro c (rfl | hc); exacts [haa, ht _ _ _ k (hb' c hc)]⟩
      · exact ⟨b, mem_insert_of_mem _ hb, by rintro c (rfl | hc); exacts [k, hb' c hc]⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {l : Filter ℕ} {P Q : ℝ × ℝ × F}

theorem lorentz_event {n : ℕ} (h : N.args n P Q ∈ ball (C.base F v₀) ρ) :
    lorentz (N.event n P) (N.event n Q) = N.a n ^ 2 * ((Q.1 - P.1) * (Q.2.1 - P.2.1) - N.val n P Q) := N.sq_sub_sq h

theorem tendsto_t_of_tendsto (hl : l ≤ atTop) {a : ℕ → ℝ × ℝ × F} (ha : Tendsto a l (𝓝 P)) :
    Tendsto (fun n => N.t n (a n)) l (𝓝 (N.ν₀ * P.2.1 / 2)) := by
  have h := (((N.tendsto_μ.mono_left hl).mul ha.fst_nhds).add
    ((N.tendsto_ν.mono_left hl).mul ha.snd_nhds.fst_nhds)).div_const 2
  simpa [t] using h

/-- Events with close coordinates are close to each other. -/
theorem eventually_dist_event_lt (hl : l ≤ atTop) {a : ℕ → ℝ × ℝ × F} (ha : Tendsto a l (𝓝 P)) (hP : P.2.1 ∈ N.dom)
    (hQ : Q.2.1 ∈ N.dom) {ε : ℝ} (h : |N.ν₀ * Q.2.1 / 2 - N.ν₀ * P.2.1 / 2| < ε) :
    ∀ᶠ n in l, dist (N.event n Q) (N.event n (a n)) < ε := by
  have hε : 0 < ε := (abs_nonneg _).trans_lt h
  have hQ' : Tendsto (fun _ : ℕ => Q) l (𝓝 Q) := tendsto_const_nhds
  have h1 := (N.tendsto_t_of_tendsto hl hQ').sub (N.tendsto_t_of_tendsto hl ha)
  have h2 := (h1.pow 2).sub (((N.tendsto_a.mono_left hl).pow 2).mul (((hQ'.fst_nhds.sub ha.fst_nhds).mul
    (hQ'.snd_nhds.fst_nhds.sub ha.snd_nhds.fst_nhds)).sub (N.tendsto_val hl ha hQ' hP hQ)))
  rw [zero_pow two_ne_zero, zero_mul, sub_zero] at h2
  filter_upwards [h1.abs.eventually_lt_const h, h2.eventually_lt_const
    (sq_lt_sq' (by linarith [(abs_lt.1 h).1]) (abs_lt.1 h).2), N.eventually_mem hl ha hQ' hP hQ] with n k1 k2 k3
  have k4 := N.sq_sub_sq k3
  rw [Prod.dist_eq, Real.dist_eq]
  refine max_lt k1 ?_
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

/-- Lemma 8.6. -/
theorem not_null_of_minimal [ProperSpace F] (hX : ShortestPaths X) [l.NeBot] (hl : l ≤ atTop) {ι : Type*} {Z : Set ι}
    (hZ : Z.Finite) (hne : Z.Nonempty) {y : ℕ → ι → ℝ × X} {f : ι → N.wave.Point}
    (hf : ∀ w ∈ Z, ∃ a : ℕ → ℝ × ℝ × F, Tendsto a l (𝓝 (f w).1) ∧ ∀ᶠ n in l, N.event n (a n) = y n w) {ε : ℝ}
    (hε : 0 < ε) (hmin : ∀ᶠ n in l, ∀ a b : ℝ × X, (∃ w ∈ Z, dist a (y n w) < ε) → (∃ w ∈ Z, dist b (y n w) < ε) →
      (∀ w ∈ Z, Causal a (y n w) ∧ Causal (y n w) b) → N.a n ^ 2 ≤ lorentz a b) :
    ¬ ∀ w ∈ Z, ∀ w' ∈ Z, N.wave.Null (f w) (f w') := by
  intro hnull
  have htr := fun a b c : N.wave.Point => (N.order hX).trans a b c
  -- the first and the last limit
  obtain ⟨p, hp, hp'⟩ := exists_first (r := fun w w' => N.wave.Le (f w) (f w')) hZ hne (fun _ _ _ => htr _ _ _)
    fun a ha b hb => (hnull a ha b hb).1
  obtain ⟨p', hq, hq'⟩ := exists_first (r := fun w w' => N.wave.Le (f w') (f w)) hZ hne
    (fun _ _ _ k k' => htr _ _ _ k' k) fun a ha b hb => (hnull b hb a ha).1
  have h0 : N.wave.sep (f p) (f p') < 1 := by
    have k := hnull p hp p' hq
    rcases (hp' p' hq).1.eq_or_lt with h | h
    · obtain ⟨h1, -⟩ := (hp' p' hq).eq_of_eq (f p).2 h
      have h2 := N.wave.diag_eq_zero _ (f p).2 (f p).1.2.2
      simp only [WaveForm.sep, ← h1, sub_self, mul_zero, h2]
      exact one_pos
    · exact (not_lt.1 fun h' => k.2.1 ⟨h, h'⟩).trans_lt one_pos
  -- points close to them
  have key : ∀ P : N.wave.Point, {Q : ℝ × ℝ × F | |N.ν₀ * Q.2.1 / 2 - N.ν₀ * P.1.2.1 / 2| < ε} ∈ 𝓝 P.1 := fun P =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
  have h1 := (N.wave.continuous_sep.tendsto (f p, f p')).eventually_lt_const h0
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨U, hU, U', hU', h1⟩ := h1
  rw [WaveForm.isInducing_val.nhds_eq_comap] at hU hU'
  obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
  obtain ⟨V', hV', hVU'⟩ := mem_comap.1 hU'
  obtain ⟨P, ⟨a1, a2⟩, a3, a4⟩ := WaveForm.Le.exists_before_left (f p).2 (WaveForm.le_of_line (f p).2 rfl le_rfl)
    (inter_mem hV (key (f p)))
  obtain ⟨Q, ⟨b1, b2⟩, b3, b4⟩ := WaveForm.Le.exists_before_right (f p').2 (f p').2
    (WaveForm.le_of_line (f p').2 rfl le_rfl) (inter_mem hV' (key (f p')))
  have h2 : N.wave.sep P Q < 1 := h1 (hVU (show (⟨P, a3⟩ : N.wave.Point) ∈ _ from a1))
    (hVU' (show (⟨Q, b3⟩ : N.wave.Point) ∈ _ from b1))
  -- the pair of events with these coordinates
  have h3 : ∀ᶠ n in l, ∀ w ∈ Z, Causal (N.event n P) (y n w) ∧ Causal (y n w) (N.event n Q) := by
    refine (Set.Finite.eventually_all hZ).2 fun w hw => ?_
    obtain ⟨a, k1, k2⟩ := hf w hw
    have k3 : N.wave.Before P (f w) := (N.order hX).before_of_before_of_le ⟨P, a3⟩ _ _ a4 (hp' w hw)
    have k4 : N.wave.Before (f w) Q := (N.order hX).before_of_le_of_before _ _ ⟨Q, b3⟩ (hq' w hw) b4
    filter_upwards [k2, N.eventually_before hl tendsto_const_nhds k1 a3 (f w).2 k3,
      N.eventually_before hl k1 tendsto_const_nhds (f w).2 b3 k4] with n c1 c2 c3
    rw [c1] at c2 c3
    exact ⟨c2.causal, c3.causal⟩
  obtain ⟨a, c1, c2⟩ := hf p hp
  obtain ⟨b, d1, d2⟩ := hf p' hq
  have hP : Tendsto (fun _ : ℕ => P) l (𝓝 P) := tendsto_const_nhds
  have hQ : Tendsto (fun _ : ℕ => Q) l (𝓝 Q) := tendsto_const_nhds
  have h4 : ∀ᶠ n in l, 1 ≤ (Q.1 - P.1) * (Q.2.1 - P.2.1) - N.val n P Q := by
    filter_upwards [hmin, h3, c2, d2, N.eventually_dist_event_lt hl c1 (f p).2 a3 a2,
      N.eventually_dist_event_lt hl d1 (f p').2 b3 b2, N.eventually_mem hl hP hQ a3 b3] with n k1 k2 k3 k4 k5 k6 k7
    have := k1 _ _ ⟨p, hp, by rwa [← k3]⟩ ⟨p', hq, by rwa [← k4]⟩ k2
    rw [N.lorentz_event k7] at this
    exact le_of_mul_le_mul_left (by linarith) (pow_pos (N.a_pos n) 2)
  exact absurd h2 (not_lt.2 (ge_of_tendsto (tendsto_const_nhds.sub (N.tendsto_val hl hP hQ a3 b3)) h4))

end Magnified

end PhysicalMemory
