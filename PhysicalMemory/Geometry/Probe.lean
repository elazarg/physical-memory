module

public import PhysicalMemory.Geometry.Generators
public import PhysicalMemory.Geometry.HalfSpace
public import PhysicalMemory.Geometry.NullLine
public import PhysicalMemory.Geometry.WaveMap

/-!
# Probes of a collapse to a point

Lemmas 5 and 6 of `notes/CUTPOINTS.md`. A region `O` of events is embedded in the limit order, and `y` is an event after
some events of `O`. The maps send `y` to events `η n`, which are compared with the images of the events in `O`. If there
are two shortest light rays from an event `z` of `O` to `y`, the coordinates of `η n` have no limit. If the maps
collapse to a point, the past of `y` then contains a half-space at each event of `O` on a shortest light ray from `z`
to `y`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Module

/-- The event after a given time on a path between two events. -/
theorem Causal.exists_at_time {X : Type} [MetricSpace X] (hX : ShortestPaths X) {p p' : ℝ × X} (h : Causal p p') {s : ℝ}
    (h0 : 0 ≤ s) (hs : s ≤ p'.1 - p.1) : ∃ b : ℝ × X, Causal p b ∧ Causal b p' ∧ b.1 = p.1 + s := by
  obtain ⟨γ, γ0, γ1, hγ⟩ := hX p.2 p'.2
  have hd : 0 ≤ dist p.2 p'.2 := dist_nonneg
  have h : dist p.2 p'.2 ≤ p'.1 - p.1 := h
  have m : min s (dist p.2 p'.2) ∈ Icc 0 (dist p.2 p'.2) := ⟨le_min h0 hd, min_le_right _ _⟩
  have e1 := hγ 0 ⟨le_rfl, hd⟩ _ m
  have e2 := hγ _ m _ ⟨hd, le_rfl⟩
  rw [γ0, sub_zero, abs_of_nonneg m.1] at e1
  rw [γ1, abs_of_nonneg (sub_nonneg.2 m.2)] at e2
  refine ⟨(p.1 + s, γ (min s (dist p.2 p'.2))), ?_, ?_, rfl⟩
  · change dist p.2 _ ≤ p.1 + s - p.1
    rw [e1]; linarith [min_le_left s (dist p.2 p'.2)]
  · change dist _ p'.2 ≤ p'.1 - (p.1 + s)
    rw [e2]
    rcases min_cases s (dist p.2 p'.2) with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> linarith

/-- If arbitrarily close to `P` there are points with an eventual property, some sequence with this property converges
to `P`. -/
theorem exists_tendsto_of_forall_nhds {G : Type*} [TopologicalSpace G] [FirstCountableTopology G] {P : G} {l : Filter ℕ}
    (hl : l ≤ atTop) {R : ℕ → G → Prop} (h : ∀ U ∈ 𝓝 P, ∃ D ∈ U, ∀ᶠ n in l, R n D) :
    ∃ a : ℕ → G, Tendsto a l (𝓝 P) ∧ ∀ᶠ n in l, R n (a n) := by
  classical
  obtain ⟨U, hU⟩ := (𝓝 P).exists_antitone_basis
  choose D hD hR using fun k => h (U k) (hU.1.mem_of_mem trivial)
  let k (n : ℕ) : ℕ := Nat.findGreatest (fun k => R n (D k)) n
  have hk : ∀ j, ∀ᶠ n in l, j ≤ k n ∧ R n (D (k n)) := fun j => by
    filter_upwards [hR j, hl (eventually_ge_atTop j)] with n h1 h2
    exact ⟨Nat.le_findGreatest h2 h1, Nat.findGreatest_spec (P := fun k => R n (D k)) h2 h1⟩
  refine ⟨fun n => D (k n), hU.1.tendsto_right_iff.2 fun j _ => (hk j).mono fun n h => hU.2 h.1 (hD _),
    (hk 0).mono fun n h => h.2⟩

variable {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X W : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace W]
  [ChartedSpace E' W] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {O : Set (ℝ × W)} {Ψ : ℝ × W → ℝ × ℝ × F} {y z m : ℝ × W}
  {η : ℕ → ℝ × X}

/-- The events `η n` have the relations of `y` to the events in `O`. -/
structure Probe (N : Magnified C A v₀ ρ K) (l : Ultrafilter ℕ) (O : Set (ℝ × W)) (Ψ : ℝ × W → ℝ × ℝ × F) (y : ℝ × W)
    (η : ℕ → ℝ × X) : Prop where
  before : ∀ e ∈ O, Before e y → ∀ᶠ n in (l : Filter ℕ), Causal (N.event n (Ψ e)) (η n)
  spacelike : ∀ e ∈ O, Spacelike e y → ∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n (Ψ e)) (η n)

/-- There are two light rays from `z` to `y`, which start in `O`. -/
def TwoRays (O : Set (ℝ × W)) (z y : ℝ × W) : Prop :=
  ∃ r ∈ O, ∃ r' ∈ O, Spacelike r r' ∧ Causal z r ∧ Causal z r' ∧ Causal r y ∧ Causal r' y

/-- Close to an event that is not strictly before `y` there are events that are spacelike to `y`. -/
theorem exists_spacelike_near (h2 : ¬ Before m y) (h3 : m.1 < y.1) {U : Set (ℝ × W)} (hU : U ∈ 𝓝 m) :
    ∃ e ∈ U, Spacelike e y := by
  have h : Tendsto (fun t : ℝ => (t, m.2)) (𝓝[>] m.1) (𝓝 m) :=
    ((by fun_prop : Continuous fun t : ℝ => (t, m.2)).tendsto m.1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, k1, k2⟩ := ((h.eventually hU).and (Ioo_mem_nhdsGT h3)).exists
  refine ⟨(t, m.2), k1, ?_⟩
  have h2 := not_lt.1 h2
  change |y.1 - t| < dist m.2 y.2
  rw [abs_of_pos (sub_pos.2 k2.2)]; linarith [k2.1]

/-- Points close to an event before `y` with images before `η n`. -/
theorem Probe.exists_seq (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ) (hη : N.Probe l O Ψ y η) (hm : m ∈ O)
    (hmy : Causal m y) : ∃ a : ℕ → ℝ × ℝ × F, Tendsto a l (𝓝 (Ψ m)) ∧
      ∀ᶠ n in (l : Filter ℕ), Causal (N.event n (a n)) (η n) := by
  refine exists_tendsto_of_forall_nhds (P := Ψ m) (R := fun n D => Causal (N.event n D) (η n)) hl fun U hU => ?_
  obtain ⟨e, ⟨k1, k2⟩, k3⟩ := exists_before (inter_mem ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hm)) hU)
    (h.isOpen.mem_nhds hm))
  exact ⟨Ψ e, k1, hη.before e k2 (k3.trans_causal hmy)⟩

/-- Points close to an event that is not strictly before `y` with images that are not before `η n`. -/
theorem Probe.exists_seq' (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ) (hη : N.Probe l O Ψ y η) (hm : m ∈ O)
    (hmy : ¬ Before m y) (hlt : m.1 < y.1) : ∃ a : ℕ → ℝ × ℝ × F, Tendsto a l (𝓝 (Ψ m)) ∧
      ∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n (a n)) (η n) := by
  refine exists_tendsto_of_forall_nhds (P := Ψ m) (R := fun n D => ¬ Causal (N.event n D) (η n)) hl fun U hU => ?_
  obtain ⟨e, ⟨k1, k2⟩, k3⟩ := exists_spacelike_near hmy hlt (inter_mem
    ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hm)) hU) (h.isOpen.mem_nhds hm))
  exact ⟨Ψ e, k1, hη.spacelike e k2 k3⟩

/-- If the coordinates of `η n` converge to `R`, the events of `O` before `y` are before `R`. -/
theorem Probe.le_of_tendsto (hl : (l : Filter ℕ) ≤ atTop) (h : WaveMap N.wave O Ψ) (hη : N.Probe l O Ψ y η)
    {Y : ℕ → ℝ × ℝ × F} {R : ℝ × ℝ × F} (hY : Tendsto Y l (𝓝 R)) (hR : R.2.1 ∈ N.dom)
    (e : ∀ᶠ n in (l : Filter ℕ), N.event n (Y n) = η n) (hm : m ∈ O) (hmy : Causal m y) : N.wave.Le (Ψ m) R := by
  obtain ⟨a, a1, a2⟩ := hη.exists_seq hl h hm hmy
  exact N.le_of_causal hl a1 hY (h.mem _ hm) hR ((a2.and e).mono fun n k => k.2 ▸ k.1)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E']

section Embedded

variable (hd : finrank ℝ E' = finrank ℝ F + 1) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)
  (h : WaveMap N.wave O Ψ) (hη : N.Probe l O Ψ y η)
include hd hX hl h hη

/-- Lemma 5. If there are two light rays from `z` to `y`, the coordinates of `η n` have no limit. -/
theorem Probe.not_tendsto (hz : z ∈ O) (hzy : ¬ Before z y) (hr : TwoRays O z y)
    {Y : ℕ → ℝ × ℝ × F} (e : ∀ᶠ n in (l : Filter ℕ), N.event n (Y n) = η n) {R : ℝ × ℝ × F} (hR : R.2.1 ∈ N.dom) :
    ¬ Tendsto Y l (𝓝 R) := by
  intro hY
  obtain ⟨r, hrO, r', hrO', hs, h1, h1', h2, h2'⟩ := hr
  have hO := N.isOrder hX
  have hzy' : Causal z y := h1.trans h2
  have hlt : z.1 < y.1 := by
    refine lt_of_le_of_ne (by have := dist_nonneg.trans hzy'; linarith) fun k => ?_
    have k1 : dist z.2 y.2 ≤ y.1 - z.1 := hzy'
    have k2 : dist z.2 r.2 ≤ r.1 - z.1 := h1
    have k3 : dist r.2 y.2 ≤ y.1 - r.1 := h2
    have k2' : dist z.2 r'.2 ≤ r'.1 - z.1 := h1'
    have k3' : dist r'.2 y.2 ≤ y.1 - r'.1 := h2'
    have k4 : |r'.1 - r.1| < dist r.2 r'.2 := hs
    have := dist_triangle_left r.2 r'.2 z.2
    have a1 := dist_nonneg (x := z.2) (y := r.2)
    have a2 := dist_nonneg (x := r.2) (y := y.2)
    have a1' := dist_nonneg (x := z.2) (y := r'.2)
    have a2' := dist_nonneg (x := r'.2) (y := y.2)
    linarith [abs_nonneg (r'.1 - r.1)]
  -- `Ψ z` is not strictly before the limit
  have hn : ¬ N.wave.Before (Ψ z) R := fun k => by
    have k1 : IsOpen {P : N.wave.Point | N.wave.Before P.1 R} :=
      WaveForm.isOpen_before.preimage (by fun_prop : Continuous fun P : N.wave.Point => (P, (⟨R, hR⟩ : N.wave.Point)))
    obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.1 k1
    have k2 : Ψ z ∈ V := by
      have : (⟨Ψ z, h.mem z hz⟩ : N.wave.Point) ∈ Subtype.val ⁻¹' V := by rw [hV']; exact k
      exact this
    obtain ⟨x, ⟨x1, x2⟩, x3⟩ := exists_spacelike_near hzy hlt (inter_mem
      ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hz)) (hV.mem_nhds k2)) (h.isOpen.mem_nhds hz))
    have k3 : N.wave.Before (Ψ x) R := by
      have : (⟨Ψ x, h.mem x x2⟩ : N.wave.Point) ∈ Subtype.val ⁻¹' V := x1
      rw [hV'] at this; exact this
    obtain ⟨n, a1, a2, a3⟩ := ((hη.spacelike x x2 x3).and ((N.eventually_before hl tendsto_const_nhds hY
      (h.mem x x2) hR k3).and e)).exists
    exact a1 (a3 ▸ a2.causal)
  have hzR := hη.le_of_tendsto hl h hY hR e hz hzy'
  have key : ∀ {r}, r ∈ O → Causal z r → Causal r y → N.wave.Null (Ψ z) (Ψ r) ∧ N.wave.Null R (Ψ r) :=
    fun {r} hrO h1 h2 => by
      have k1 := hη.le_of_tendsto hl h hY hR e hrO h2
      have k2 := (h.causal hd hz hrO).1 h1
      exact ⟨WaveForm.null_of_le k2 fun k => hn (k.trans_le hO (h.mem _ hz) (h.mem _ hrO) hR k1),
        (WaveForm.null_of_le k1 fun k => hn (k2.trans_before hO (h.mem _ hz) (h.mem _ hrO) hR k)).symm⟩
  obtain ⟨a, b⟩ := key hrO h1 h2
  obtain ⟨a', b'⟩ := key hrO' h1' h2'
  have hne : Ψ z ≠ R := fun k => by
    have c : ∀ {r}, r ∈ O → Causal z r → Causal r y → z = r := fun {r} hrO h1 h2 => by
      have k1 := hη.le_of_tendsto hl h hY hR e hrO h2
      rw [← k] at k1
      exact h1.antisymm ((h.causal hd hrO hz).2 k1)
    rw [← c hrO h1 h2, ← c hrO' h1' h2'] at hs
    have : |z.1 - z.1| < dist z.2 z.2 := hs
    simp at this
  have k := WaveForm.Null.trans hO (h.mem _ hz) hR (h.mem _ hrO) (h.mem _ hrO') hne (WaveForm.null_of_le hzR hn)
    a b a' b'
  rcases k.1 with k | k
  · exact hs.not_causal ((h.causal hd hrO hrO').2 k)
  · exact hs.symm.not_causal ((h.causal hd hrO' hrO).2 k)

/-- Lemma 6. If the maps collapse to a point and there are two light rays from `z` to `y`, the past of `y` contains a
half-space at each event `m` of `O` on a light ray from `z` to `y`. Its boundary contains the ray from `z` to `m`. -/
theorem Probe.exists_halfSpace (h0 : N.ν₀ = 0) (hz : z ∈ O) (hm : m ∈ O) (hzm : Causal z m) (hmy : Causal m y)
    (hlt : m.1 < y.1) (hzy : ¬ Before z y) (hr : TwoRays O z y) : ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, f ≠ 0 ∧
      (∀ D, N.wave.Before (Ψ m) D → f (D - Ψ m) ≤ 0) ∧ f (Ψ m - Ψ z) = 0 ∧
        ∀ e ∈ O, 0 < f (Ψ e - Ψ m) → ¬ Spacelike e y := by
  classical
  have hdom := N.mem_dom_of_eq_zero h0
  have hν := N.tendsto_ν.mono_left hl
  have hμ := N.tendsto_μ.mono_left hl
  rw [h0] at hν
  have hsν : Tendsto (fun n => √(N.ν n)) l (𝓝 0) := by simpa using hν.sqrt
  have hmy' : ¬ Before m y := fun k => hzy (hzm.trans_before k)
  have hzlt : z.1 < y.1 := lt_of_le_of_lt (by linarith [dist_nonneg.trans hzm]) hlt
  obtain ⟨a, ha, ha'⟩ := hη.exists_seq hl h hm hmy
  obtain ⟨a', hb, hb'⟩ := hη.exists_seq' hl h hm hmy' hlt
  -- the events `b n` on paths to `η n`
  have hex : ∀ n, ∃ b : ℝ × X, Causal (N.event n (a n)) (η n) → Causal (N.event n (a n)) b ∧ Causal b (η n) ∧
      b.1 = (N.event n (a n)).1 + min √(N.ν n) ((η n).1 - (N.event n (a n)).1) := fun n => by
    by_cases k : Causal (N.event n (a n)) (η n)
    · obtain ⟨b, k1⟩ := k.exists_at_time hX (le_min (Real.sqrt_nonneg _) (dist_nonneg.trans k)) (min_le_right _ _)
      exact ⟨b, fun _ => k1⟩
    · exact ⟨η n, fun k' => absurd k' k⟩
  choose b hb0 using hex
  have hbn := ha'.mono fun n k => hb0 n k
  -- they are close to the event to which the region collapses
  have ht : Tendsto (fun n => N.t n (a n)) l (𝓝 0) := by
    have k := ((hμ.mul ha.fst_nhds).add (hν.mul ha.snd_nhds.fst_nhds)).div_const 2
    simpa [t] using k
  have hnear : ∀ᶠ n in (l : Filter ℕ), N.Near n (b n) := by
    let P₀ : ℝ × ℝ × F := (0, 0, 0)
    have hP₀ : ∀ n, N.event n P₀ = (0, (extChartAt 𝓘(ℝ, E) q).symm (C.axis (N.θ n) 0)) := fun n => by
      simp [event, P₀, Magnified.s, t, RayChart.point_zero]
    have k1 := N.tendsto_val hl (tendsto_const_nhds (x := P₀)) ha (hdom _) (hdom _)
    have k2 := (((ht.sub_const (0 : ℝ)).pow 2).sub (((N.tendsto_a.mono_left hl).pow 2).mul
      (((ha.fst_nhds.sub_const (0 : ℝ)).mul (ha.snd_nhds.fst_nhds.sub_const (0 : ℝ))).sub k1)))
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at k2
    have hβ := N.β_pos
    filter_upwards [hbn, k2.eventually_lt_const (show (0 : ℝ) < (N.β / 6) ^ 2 by positivity),
      N.eventually_mem hl (tendsto_const_nhds (x := P₀)) ha (hdom _) (hdom _),
      hsν.eventually_lt_const (show (0 : ℝ) < N.β / 6 by positivity),
      ht.eventually (ball_mem_nhds _ (show (0 : ℝ) < N.β / 6 by positivity))] with n c1 c2 c3 c4 c5
    obtain ⟨d1, d2, d3⟩ := c1
    rw [dist_zero_right, Real.norm_eq_abs] at c5
    have d1 : dist (N.event n (a n)).2 (b n).2 ≤ (b n).1 - (N.event n (a n)).1 := d1
    have e0 : (N.event n (a n)).1 = N.t n (a n) := rfl
    have e1 := min_le_left √(N.ν n) ((η n).1 - (N.event n (a n)).1)
    have e2 := N.sq_sub_sq c3
    have e3 : N.t n P₀ = 0 := by simp [t, P₀]
    have e4 : dist (N.event n P₀).2 (N.event n (a n)).2 < N.β / 6 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [e3] at e2
      simp only [P₀, sub_zero] at e2
      linarith
    have e5 := abs_lt.1 c5
    have e6 := dist_nonneg.trans d1
    have e7 := dist_triangle (N.event n P₀).2 (N.event n (a n)).2 (b n).2
    rw [e0] at d1 d3 e1 e6
    rw [hP₀] at e4 e7
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ × ℝ × F, ∀ᶠ n in (l : Filter ℕ), N.event n (Y n) = b n ∧ N.NearCoord n (Y n) := by
    have k : ∀ᶠ n in (l : Filter ℕ), ∃ D, N.event n D = b n ∧ N.NearCoord n D := by
      filter_upwards [hl N.eventually_nearCoord, hnear] with n k1 k2 using k1 _ k2
    exact k.choice
  -- their coordinates have no limit
  have hesc : Escapes l Y := fun R hR => by
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (l : Filter ℕ)) fun n =>
      le_total ((η n).1 - (N.event n (a n)).1) √(N.ν n)) with k | k
    · refine hη.not_tendsto hd hX hl h hz hzy hr (Y := Y) ?_ (hdom _) hR
      filter_upwards [k, hbn, hY] with n k1 k2 k3
      rw [k3.1]
      obtain ⟨-, c2, c3⟩ := k2
      rw [min_eq_right k1] at c3
      have c2 : dist (b n).2 (η n).2 ≤ (η n).1 - (b n).1 := c2
      have c4 : (b n).1 = (η n).1 := by linarith
      rw [c4, sub_self] at c2
      exact Prod.ext c4 (dist_le_zero.1 c2)
    · have k1 : Tendsto (fun n => √(N.ν n) * ((|(Y n).1 - (a n).1| + |(Y n).2.1 - (a n).2.1|) / 2)) l (𝓝 0) := by
        have := hsν.mul (((hR.fst_nhds.sub ha.fst_nhds).abs.add
          (hR.snd_nhds.fst_nhds.sub ha.snd_nhds.fst_nhds).abs).div_const 2)
        rwa [zero_mul] at this
      obtain ⟨n, c1, c2, c3, c4⟩ := (k.and (hbn.and (hY.and (k1.eventually_lt_const one_pos)))).exists
      have hs := Real.sqrt_pos.2 (N.ν_pos n)
      have hs2 := Real.mul_self_sqrt (N.ν_pos n).le
      have d1 := c2.2.2
      rw [min_eq_left c1, ← c3.1] at d1
      have d1 : N.t n (Y n) = N.t n (a n) + √(N.ν n) := d1
      have d2 : 2 * √(N.ν n) = N.μ n * ((Y n).1 - (a n).1) + N.ν n * ((Y n).2.1 - (a n).2.1) := by
        simp only [t] at d1; linarith
      have d3 : N.μ n * ((Y n).1 - (a n).1) ≤ N.ν n * |(Y n).1 - (a n).1| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (N.μ_pos n).le).trans
          (mul_le_mul_of_nonneg_right (N.μ_le n) (abs_nonneg _))
      have d4 : N.ν n * ((Y n).2.1 - (a n).2.1) ≤ N.ν n * |(Y n).2.1 - (a n).2.1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (N.ν_pos n).le
      set S := |(Y n).1 - (a n).1| + |(Y n).2.1 - (a n).2.1|
      have d5 : 2 * √(N.ν n) ≤ N.ν n * S := by simp only [S, mul_add]; linarith
      have d6 : N.ν n * S = √(N.ν n) * (√(N.ν n) * (S / 2)) * 2 := by rw [← mul_assoc, hs2]; ring
      linarith [mul_lt_mul_of_pos_left c4 hs]
  -- the half-space
  have hYa : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n (a n)) (N.event n (Y n)) := by
    filter_upwards [hbn, hY] with n k1 k2; rw [k2.1]; exact k1.1
  have hYη : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n (Y n)) (η n) := by
    filter_upwards [hbn, hY] with n k1 k2; rw [k2.1]; exact k1.2.1
  obtain ⟨e₀, he₀, he₀'⟩ := exists_before (h.isOpen.mem_nhds hm)
  have hpast : ∀ {D}, N.wave.Before D (Ψ m) → ∀ᶠ n in (l : Filter ℕ), Causal (N.event n D) (N.event n (Y n)) :=
    fun {D} k => by
      filter_upwards [N.eventually_before hl tendsto_const_nhds ha (hdom _) (hdom _) k, hYa] with n k1 k2
      exact k1.causal.trans k2
  obtain ⟨f, hf0, hf⟩ := N.exists_halfSpace hX h0 hl (hY.mono fun n k => k.2) hesc
    (hpast ((h.before _ he₀ _ hm).1 he₀'))
  have hin := (hf _ a ha).1 hYa
  have hout := (hf _ a' hb).2 (by filter_upwards [hb', hYη] with n k1 k2 using fun k => k1 (k.trans k2))
  have hspace : ∀ e ∈ O, 0 < f (Ψ e - Ψ m) → ¬ Spacelike e y := fun e he k k' => by
    obtain ⟨n, k1, k2, k3⟩ := ((hin _ k).and (hYη.and (hη.spacelike e he k'))).exists
    exact k3 (k1.trans k2)
  have hc : ContinuousAt (fun x => f (Ψ x - Ψ m)) z := by
    have k1 : ContinuousAt Ψ z := h.continuousOn.continuousAt (h.isOpen.mem_nhds hz)
    exact f.continuous.continuousAt.comp (f := fun x => Ψ x - Ψ m) (k1.sub continuousAt_const)
  have e1 : f (Ψ m - Ψ z) = -f (Ψ z - Ψ m) := by rw [← map_neg, neg_sub]
  refine ⟨f, hf0, fun D hD => ?_, ?_, hspace⟩
  · -- points strictly after `Ψ m` are not in the half-space
    by_contra! k
    have k4 := N.eventually_before hl hb tendsto_const_nhds (hdom _) (hdom _) hD
    obtain ⟨n, c1, c2, c3, c4⟩ := ((hin D k).and (k4.and (hYη.and hb'))).exists
    exact c4 (c2.causal.trans (c1.trans c3))
  · rw [e1, neg_eq_zero]
    rcases lt_trichotomy (f (Ψ z - Ψ m)) 0 with k | k | k
    · -- events before `z` are in the past
      obtain ⟨x, ⟨x1, x2⟩, x3⟩ := exists_before (inter_mem (hc.eventually_lt_const k) (h.isOpen.mem_nhds hz))
      obtain ⟨n, c1, c2⟩ := ((hout _ x1).and (hpast ((h.before _ x2 _ hm).1 (x3.trans_causal hzm)))).exists
      exact absurd c2 c1
    · exact k
    · obtain ⟨x, ⟨x1, x2⟩, x3⟩ := exists_spacelike_near hzy hzlt
        (inter_mem (hc.eventually_const_lt k) (h.isOpen.mem_nhds hz))
      exact absurd x3 (hspace x x2 x1)

end Embedded

end Magnified

end PhysicalMemory
