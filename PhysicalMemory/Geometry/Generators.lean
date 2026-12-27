module

public import PhysicalMemory.Geometry.Direction

/-!
# Null lines in the boundary of a limit of pasts

Let `J` be the limit of the pasts of events `y n`, and let `P` be on its boundary. We find a point of the boundary that
is earlier than `P`, and a later point of `J` if `y n` does not converge to `P`. With the uniqueness of null lines these
two statements take the place of Lemma 7.3 of the geometry paper and of the half-spaces in case (2) of Lemma 7.2.

The earlier point comes from a shortest path between the places of `y n` and of an event on its past light cone, which
is extended beyond this event.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- Shortest paths of length less than `r` can be extended by every length less than `e`. For `x = y` there is a point
at every distance less than `e`. -/
def Extends (X : Type*) [MetricSpace X] (r e : ℝ) : Prop :=
  ∀ x y : X, dist x y < r → ∀ δ, 0 ≤ δ → δ < e → ∃ z, dist y z = δ ∧ dist x z = dist x y + δ

section Paths

variable {X : Type} [MetricSpace X] {p p' y : ℝ × X}

theorem Causal.exists_path (hX : ShortestPaths X) (h : Causal p p') : ∃ e : ℝ → ℝ × X, ContinuousOn e (Icc 0 1) ∧
    e 0 = p ∧ e 1 = p' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → Causal (e s) (e t) := by
  obtain ⟨γ, γ0, γ1, γd⟩ := hX p.2 p'.2
  set d := dist p.2 p'.2
  have hd : 0 ≤ d := dist_nonneg
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, s * d ∈ Icc 0 d := fun s hs => ⟨mul_nonneg hs.1 hd, mul_le_of_le_one_left hd hs.2⟩
  have hγ : ContinuousOn γ (Icc 0 d) := by
    refine Metric.continuousOn_iff.2 fun s hs ε hε => ⟨ε, hε, fun t ht h => ?_⟩
    rw [γd t ht s hs, abs_sub_comm]; exact h
  refine ⟨fun s => (p.1 + s * (p'.1 - p.1), γ (s * d)), ?_, ?_, ?_, fun s hs t ht hst => ?_⟩
  · exact ContinuousOn.prodMk (by fun_prop) (hγ.comp (by fun_prop) hI)
  · simp only [zero_mul, add_zero, γ0]
  · simp only [one_mul, add_sub_cancel, γ1]
  · have h : d ≤ p'.1 - p.1 := h
    simp only [Causal]
    rw [γd _ (hI s hs) _ (hI t ht), abs_of_nonneg (by nlinarith)]
    nlinarith

/-- A path from the past of `y` to an event that is not strictly before `y` meets the light cone. -/
theorem Causal.exists_on_cone (hX : ShortestPaths X) (h : Causal p p') (h1 : Causal p y) (h2 : ¬ Before p' y) :
    ∃ e, Causal p e ∧ Causal e p' ∧ y.1 - e.1 = dist e.2 y.2 := by
  obtain ⟨e, he, e0, e1, hc⟩ := h.exists_path hX
  have k1 : ContinuousOn (fun s => y.1 - (e s).1 - dist (e s).2 y.2) (Icc 0 1) := by fun_prop
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one k1 (show (0 : ℝ) ∈ _ by
    simp only [e0, e1]
    exact ⟨sub_nonpos.2 (not_lt.1 h2), sub_nonneg.2 h1⟩)
  exact ⟨e s, e0 ▸ hc 0 ⟨le_rfl, zero_le_one⟩ s hs hs.1, e1 ▸ hc s hs 1 ⟨zero_le_one, le_rfl⟩ hs.2, sub_eq_zero.1 hs0⟩

/-- The same statement for the future. -/
theorem Causal.exists_on_future_cone (hX : ShortestPaths X) (h : Causal p p') (h1 : Causal y p') (h2 : ¬ Before y p) :
    ∃ e, Causal p e ∧ Causal e p' ∧ e.1 - y.1 = dist y.2 e.2 := by
  obtain ⟨e, k1, k2, k3⟩ := (causal_reflect.2 h).exists_on_cone hX (causal_reflect.2 h1) (mt before_reflect.1 h2)
  have r : ∀ p : ℝ × X, reflect (reflect p) = p := fun p => Prod.ext (neg_neg _) rfl
  refine ⟨reflect e, ?_, ?_, ?_⟩
  · rw [← r p]; exact causal_reflect.2 k2
  · rw [← r p']; exact causal_reflect.2 k1
  · simp only [reflect] at k3 ⊢
    rw [dist_comm]; linarith

end Paths

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {l : Ultrafilter ℕ} {y : ℕ → ℝ × X} {P Q R : N.wave.Point} [ProperSpace F]

/-- Events between two given ones converge. -/
theorem exists_tendsto_event (hl : (l : Filter ℕ) ≤ atTop) {e : ℕ → ℝ × X}
    (h : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P) (e n) ∧ Causal (e n) (N.event n Q)) :
    ∃ (R : N.wave.Point) (b : ℕ → N.wave.Point), Tendsto b l (𝓝 R) ∧ (∀ᶠ n in (l : Filter ℕ), N.event n (b n) = e n) ∧
      N.wave.Le P R ∧ N.wave.Le R Q := by
  obtain ⟨S, hS, h1⟩ := N.exists_compact P.2 Q.2
  have h2 : ∀ᶠ n in (l : Filter ℕ), ∃ D : N.wave.Point, D ∈ S ∧ N.event n D = e n := by
    filter_upwards [h, hl h1] with n k1 k2 using k2 _ k1.1 k1.2
  have : Nonempty N.wave.Point := ⟨P⟩
  obtain ⟨b, hb⟩ := h2.choice
  obtain ⟨R, -, hR⟩ := hS.ultrafilter_le_nhds (l.map b) (le_principal_iff.2 (hb.mono fun n k => k.1))
  have hR : Tendsto b l (𝓝 R) := hR
  have hR' := WaveForm.isInducing_val.tendsto_nhds_iff.1 hR
  refine ⟨R, b, hR, hb.mono fun n k => k.2, ?_, ?_⟩
  · exact N.le_of_causal hl tendsto_const_nhds hR' P.2 R.2 (by
      filter_upwards [h, hb] with n k1 k2; rw [Function.comp, k2.2]; exact k1.1)
  · exact N.le_of_causal hl hR' tendsto_const_nhds R.2 Q.2 (by
      filter_upwards [h, hb] with n k1 k2; rw [Function.comp, k2.2]; exact k1.2)

variable (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)

/-- The limit of the pasts of the events `y n`. -/
noncomputable abbrev past (l : Filter ℕ) (y : ℕ → ℝ × X) : Set N.wave.Point :=
  OrderLimit.limitPast (N.order hX).before (fun n P => N.event n P.1) l y

/-- Its interior. -/
noncomputable abbrev past' (l : Filter ℕ) (y : ℕ → ℝ × X) : Set N.wave.Point :=
  OrderLimit.innerPast (N.order hX).before (fun n P => N.event n P.1) l y

include hl

/-- If `P` is on the boundary of the limit of pasts, and the events do not converge to `P`, then there is a later point
in the limit. -/
theorem exists_later (hP : P ∈ N.past hX l y \ N.past' hX l y)
    (hne : ¬ ∃ b : ℕ → N.wave.Point, Tendsto b l (𝓝 P) ∧ ∀ᶠ n in (l : Filter ℕ), y n = N.event n (b n).1) :
    ∃ Q ∈ N.past hX l y, N.wave.Le P Q ∧ Q ≠ P := by
  have O := N.orderLimit hX hl
  -- a point after `P` that is not after `y n`
  obtain ⟨Q₀, h1, h2⟩ : ∃ Q₀ : N.wave.Point, N.wave.Before P Q₀ ∧ ∀ᶠ n in (l : Filter ℕ),
      ¬ Causal (y n) (N.event n Q₀) := by
    by_contra k
    have k0 : ∀ Q : N.wave.Point, N.wave.Before P Q → ∀ᶠ n in (l : Filter ℕ), Causal (y n) (N.event n Q) :=
      fun Q hQ => by
        by_contra k1
        exact k ⟨Q, hQ, Ultrafilter.eventually_not.2 k1⟩
    obtain ⟨P₀, -, hP₀⟩ := mem_closure_iff.1 (O.mem_closure_past P) univ isOpen_univ (mem_univ _)
    obtain ⟨P₁, -, hP₁⟩ := mem_closure_iff.1 (O.mem_closure_future P) univ isOpen_univ (mem_univ _)
    obtain ⟨R, b, b1, b2, -⟩ := N.exists_tendsto_event hl
      ((O.eventually_before_of_mem tendsto_const_nhds (hP.1 P₀ hP₀)).and (k0 P₁ hP₁) |>.mono fun _ k =>
        ⟨k.1.causal, k.2⟩)
    refine hne ⟨b, ?_, b2.mono fun _ k => k.symm⟩
    have b1' := WaveForm.isInducing_val.tendsto_nhds_iff.1 b1
    have k2 : N.wave.Le R P := by
      have k1 : {D : N.wave.Point | N.wave.Before P D} ⊆ {D : N.wave.Point | N.wave.Le R D} := fun D hD =>
        N.le_of_causal hl b1' tendsto_const_nhds R.2 D.2 (by
          filter_upwards [k0 D hD, b2] with n c1 c2; rw [Function.comp, c2]; exact c1)
      exact closure_minimal k1 (O.isClosed_le.preimage (by fun_prop : Continuous fun D => (R, D)))
        (O.mem_closure_future P)
    have k3 : N.wave.Le P R := by
      have k1 : P ∈ N.past hX l y := hP.1
      rw [Magnified.past, O.limitPast_of_tendsto b1 (b2.mono fun _ k => k.symm)] at k1
      exact k1
    rwa [Subtype.ext (WaveForm.Le.antisymm P.2 k3 k2)]
  -- for every point strictly before `P` there is a point on the light cone of `Q₀`
  have key : ∀ D : N.wave.Point, N.wave.Before D P → ∃ Q ∈ N.past hX l y, N.wave.Le D Q ∧ N.wave.Le Q Q₀ ∧
      ¬ N.wave.Before Q Q₀ := fun D hD => by
    have k1 : ∀ᶠ n in (l : Filter ℕ), ∃ e, Causal (N.event n D) e ∧ Causal e (y n) ∧
        (N.event n Q₀).1 - e.1 = dist e.2 (N.event n Q₀).2 := by
      filter_upwards [O.eventually_before_of_mem tendsto_const_nhds (hP.1 D hD), h2,
        O.eventually_before (tendsto_const_nhds (x := D)) (tendsto_const_nhds (x := Q₀))
          ((N.order hX).before_of_before_of_le _ _ _ hD (WaveForm.Before.le h1))] with n c1 c2 c3
      exact c1.causal.exists_on_cone hX c3.causal fun k => c2 k.causal
    have : Nonempty X := ⟨q⟩
    obtain ⟨e, he⟩ := k1.choice
    obtain ⟨Q, b, b1, b2, b3, b4⟩ := N.exists_tendsto_event hl (e := e) (he.mono fun n k => ⟨k.1, k.2.2.symm.le⟩)
    refine ⟨Q, O.mem_limitPast_of_causal b1 (by
      filter_upwards [he, b2] with n c1 c2; rw [c2]; exact c1.2.1), b3, b4, fun k => ?_⟩
    obtain ⟨n, c1, c2, c3⟩ := ((O.eventually_before b1 (tendsto_const_nhds (x := Q₀)) k).and (he.and b2)).exists
    rw [c3] at c1
    exact absurd c2.2.2 (ne_of_gt c1)
  obtain ⟨P₀, -, hP₀⟩ := mem_closure_iff.1 (O.mem_closure_past P) univ isOpen_univ (mem_univ _)
  let S : Set N.wave.Point := {D | N.wave.Le P₀ D ∧ N.wave.Le D Q₀}
  have hS : IsCompact S := WaveForm.isCompact_diamond P₀ Q₀
  let T : Set (N.wave.Point × N.wave.Point) := (S ×ˢ S) ∩
    ({x | N.wave.Le x.2 x.1} ∩ ((fun x => x.1) ⁻¹' N.past hX l y ∩ {x | N.wave.Before x.1 Q₀}ᶜ))
  have hT : IsCompact T := (hS.prod hS).inter_right ((O.isClosed_le.preimage continuous_swap).inter
    ((O.isClosed_limitPast.preimage continuous_fst).inter ((O.isOpen_past Q₀).preimage continuous_fst).isClosed_compl))
  have hP' : P ∈ closure ({D : N.wave.Point | N.wave.Before P₀ D} ∩ {D : N.wave.Point | N.wave.Before D P}) := by
    exact (O.isOpen_future P₀).inter_closure ⟨hP₀, O.mem_closure_past P⟩
  have h3 : P ∈ Prod.snd '' T := (hT.image continuous_snd).isClosed.closure_subset_iff.2 (fun D hD => by
    obtain ⟨Q, k1, k2, k3, k4⟩ := key D hD.2
    exact ⟨(Q, D), ⟨⟨⟨(N.order hX).trans _ _ _ (WaveForm.Before.le hD.1) k2, k3⟩, WaveForm.Before.le hD.1,
      (N.order hX).trans _ _ _ k2 k3⟩, k2, k1, k4⟩, rfl⟩) hP'
  obtain ⟨⟨Q, D⟩, ⟨-, k1, k2, k3⟩, rfl⟩ := h3
  exact ⟨Q, k2, k1, fun k => k3 (k ▸ h1)⟩

/-- The boundary of the limit of pasts has an earlier point. -/
theorem exists_earlier {e : ℝ} (he : 0 < e) (hext : Extends X (2 * N.β) e)
    (hy : ∀ᶠ n in (l : Filter ℕ), N.Near n (y n)) (hP : P ∈ N.past hX l y \ N.past' hX l y) :
    ∃ R ∈ N.past hX l y \ N.past' hX l y, N.wave.Le R P ∧ R ≠ P := by
  have O := N.orderLimit hX hl
  have hβ := N.β_pos
  set η := min (e / 2) (N.β / 2) / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 2 * η ≤ e / 2 := by have := min_le_left (e / 2) (N.β / 2); linarith
  have hη2 : 2 * η ≤ N.β / 2 := by have := min_le_right (e / 2) (N.β / 2); linarith
  -- the points whose time is close to that of `P`
  let U : Set N.wave.Point := {D | |N.ν₀ * D.1.2.1 / 2 - N.ν₀ * P.1.2.1 / 2| < η}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hPU : P ∈ U := by change |_ - _| < η; rwa [sub_self, abs_zero]
  obtain ⟨R₀, r1, r2⟩ := mem_closure_iff.1 (O.mem_closure_past P) U hU hPU
  obtain ⟨D₀, d1, d2⟩ := O.exists_between r2
  obtain ⟨D₁, e1, e2⟩ := mem_closure_iff.1 (O.mem_closure_future P) U hU hPU
  have key : ∀ D : N.wave.Point, N.wave.Before P D → N.wave.Before D D₁ → ∃ R ∈ N.past hX l y \ N.past' hX l y,
      N.wave.Le R₀ R ∧ N.wave.Le R D ∧ ¬ N.wave.Before R₀ R := fun D hD hD₁ => by
    have k0 : ∀ᶠ n in (l : Filter ℕ), N.t n D₁ - N.t n R₀ < 2 * η := by
      refine (((N.tendsto_t D₁).sub (N.tendsto_t R₀)).mono_left hl).eventually_lt_const ?_
      linarith [(abs_lt.1 (show |_ - _| < η from r1)).1, (abs_lt.1 (show |_ - _| < η from e1)).2]
    have k1 : ∀ᶠ n in (l : Filter ℕ), ∃ x, Causal (N.event n R₀) x ∧ Causal x (N.event n D) ∧
        x.1 - (N.event n R₀).1 = dist (N.event n R₀).2 x.2 ∧ (y n).1 - x.1 = dist x.2 (y n).2 := by
      have c2 : ∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n D) (y n) :=
        Ultrafilter.eventually_not.2 fun k => hP.2 ⟨D, hD, k⟩
      have ev : ∀ {D D' : N.wave.Point}, N.wave.Before D D' →
          ∀ᶠ n in (l : Filter ℕ), Before (N.event n D) (N.event n D') := fun h =>
        O.eventually_before tendsto_const_nhds tendsto_const_nhds h
      filter_upwards [k0, O.eventually_before_of_mem tendsto_const_nhds (hP.1 D₀ d2), c2,
        ev ((N.order hX).before_of_before_of_le _ _ _ d2 (WaveForm.Before.le hD)), ev d1, ev hD₁, hy,
        hl (N.eventually_dist_lt R₀.2)] with n c0 c1 c2 c3 c4 c5 c6 c7
      obtain ⟨p, a1, a2, a3⟩ := c3.causal.exists_on_cone hX c1.causal fun k => c2 k.causal
      -- extend the shortest path
      have b1 : Causal (N.event n R₀) p := c4.causal.trans a1
      have b2 : p.1 - (N.event n R₀).1 < 2 * η := by
        have k1 := dist_nonneg.trans (show dist _ _ ≤ _ from a2)
        have k2 := dist_nonneg.trans (show dist _ _ ≤ _ from c5.causal)
        have k3 : (N.event n D₁).1 - (N.event n R₀).1 < 2 * η := c0
        linarith
      have b3 : dist (y n).2 p.2 < 2 * N.β := by
        have k1 := dist_triangle ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) (N.event n R₀).2 p.2
        have k2 := dist_triangle_left (y n).2 p.2 ((extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0))
        have k3 : dist (N.event n R₀).2 p.2 ≤ _ := b1
        linarith [c6.2]
      obtain ⟨z, z1, z2⟩ := hext _ _ b3 (e / 2) (by positivity) (by linarith)
      have b4 : Causal (p.1 - e / 2, z) p := by simp only [Causal]; rw [dist_comm, z1]; linarith
      obtain ⟨x, x1, x2, x3⟩ := b4.exists_on_future_cone hX b1 fun k => by
        have k1 : dist (N.event n R₀).2 z < p.1 - e / 2 - (N.event n R₀).1 := k
        linarith [dist_nonneg (x := (N.event n R₀).2) (y := z)]
      refine ⟨x, x3.symm.le, x2.trans a2, x3, le_antisymm ?_ (x2.trans a3.symm.le)⟩
      have k1 : dist z x.2 ≤ x.1 - (p.1 - e / 2) := x1
      have k2 := dist_triangle_left (y n).2 z x.2
      rw [dist_comm] at k2
      have k3 := dist_comm z (y n).2
      have k4 := dist_comm p.2 (y n).2
      have k5 := dist_comm x.2 z
      linarith
    have : Nonempty X := ⟨q⟩
    obtain ⟨x, hx⟩ := k1.choice
    obtain ⟨R, b, b1, b2, b3, b4⟩ := N.exists_tendsto_event hl (e := x) (hx.mono fun n k => ⟨k.1, k.2.1⟩)
    refine ⟨R, O.mem_boundary_of_causal b1 b1 ?_ (Eventually.frequently ?_), b3, b4, fun k => ?_⟩
    · filter_upwards [hx, b2] with n c1 c2; rw [c2]; exact c1.2.2.2.symm.le
    · filter_upwards [hx, b2] with n c1 c2 k; rw [c2] at k; exact absurd c1.2.2.2 (ne_of_gt k)
    · obtain ⟨n, c1, c2, c3⟩ := ((O.eventually_before (tendsto_const_nhds (x := R₀)) b1 k).and (hx.and b2)).exists
      rw [c3] at c1
      exact absurd c2.2.2.1 (ne_of_gt c1)
  let S : Set N.wave.Point := {D | N.wave.Le R₀ D ∧ N.wave.Le D D₁}
  have hS : IsCompact S := WaveForm.isCompact_diamond R₀ D₁
  let T : Set (N.wave.Point × N.wave.Point) := (S ×ˢ S) ∩ ({x | N.wave.Le x.1 x.2} ∩
    ((fun x => x.1) ⁻¹' (N.past hX l y \ N.past' hX l y) ∩ {x | N.wave.Before R₀ x.1}ᶜ))
  have hT : IsCompact T := (hS.prod hS).inter_right (O.isClosed_le.inter
    (((O.isClosed_limitPast.sdiff O.isOpen_innerPast).preimage continuous_fst).inter
      ((O.isOpen_future R₀).preimage continuous_fst).isClosed_compl))
  have hP' : P ∈ closure ({D : N.wave.Point | N.wave.Before D D₁} ∩ {D : N.wave.Point | N.wave.Before P D}) :=
    (O.isOpen_past D₁).inter_closure ⟨e2, O.mem_closure_future P⟩
  have h3 : P ∈ Prod.snd '' T := (hT.image continuous_snd).isClosed.closure_subset_iff.2 (fun D hD => by
    obtain ⟨R, k1, k2, k3, k4⟩ := key D hD.2 hD.1
    exact ⟨(R, D), ⟨⟨⟨k2, (N.order hX).trans _ _ _ k3 (WaveForm.Before.le hD.1)⟩,
      (N.order hX).trans _ _ _ k2 k3, WaveForm.Before.le hD.1⟩, k3, k1, k4⟩, rfl⟩) hP'
  obtain ⟨⟨R, D⟩, ⟨-, k1, k2, k3⟩, rfl⟩ := h3
  exact ⟨R, k2, k1, fun k => k3 (k ▸ r2)⟩

end Magnified

end PhysicalMemory
