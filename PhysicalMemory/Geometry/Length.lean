module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicalMemory.Free

/-!
# Shortest paths as limits of almost shortest paths

A complete and locally compact space in which the distance is the infimum of the lengths of paths has shortest paths.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X]

/-- Any two points are joined by paths that are almost as short as their distance. `Λ t` is the length of the path up to
the time `t`. -/
def AlmostShortestPaths (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε > 0, ∃ (γ : ℝ → X) (Λ : ℝ → ℝ), γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧
    (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → dist (γ a) (γ b) ≤ Λ b - Λ a) ∧ Λ 1 - Λ 0 ≤ dist x y + ε

/-- The point at the distance `s` from `x` is where an almost shortest path leaves the ball of radius `s` for the first
time. -/
theorem AlmostShortestPaths.exists_almost (h : AlmostShortestPaths X) (x y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ → X, σ 0 = x ∧ dist (σ (dist x y)) y ≤ ε ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), s ≤ t → t - s ≤ dist (σ s) (σ t) ∧
        dist (σ s) (σ t) ≤ t - s + ε := by
  obtain ⟨γ, Λ, h0, h1, hγ, hΛ, hL⟩ := h x y ε hε
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ)
  let T (s : ℝ) : Set ℝ := {t | t ∈ Icc 0 1 ∧ s ≤ dist x (γ t)}
  have hT : ∀ s, IsCompact (T s) := fun s => by
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := s))
    exact isCompact_Icc.of_isClosed_subset this fun t ht => ht.1
  have hne : ∀ s ∈ Icc 0 (dist x y), (T s).Nonempty := fun s hs => ⟨1, m1, by rw [h1]; exact hs.2⟩
  let τ (s : ℝ) : ℝ := sInf (T s)
  have hτ : ∀ s ∈ Icc 0 (dist x y), τ s ∈ T s := fun s hs => (hT s).sInf_mem (hne s hs)
  have hmono : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), s ≤ t → τ s ≤ τ t := fun s _ t ht hst =>
    csInf_le (hT s).bddBelow ⟨(hτ t ht).1, hst.trans (hτ t ht).2⟩
  have hd : ∀ s ∈ Icc 0 (dist x y), dist x (γ (τ s)) = s := by
    intro s hs
    refine le_antisymm (not_lt.1 fun hlt => ?_) (hτ s hs).2
    -- an earlier time at which the distance is `s`
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (hτ s hs).1.1 (hc.mono (Icc_subset_Icc_right (hτ s hs).1.2))
      (show s ∈ Icc (dist x (γ 0)) (dist x (γ (τ s))) from ⟨by rw [h0, dist_self]; exact hs.1, hlt.le⟩)
    have hts : dist x (γ t) = s := hts
    have h2 : τ s ≤ t := csInf_le (hT s).bddBelow ⟨⟨ht.1, ht.2.trans (hτ s hs).1.2⟩, hts.ge⟩
    rw [le_antisymm ht.2 h2] at hts
    exact hlt.ne' hts
  have hl : ∀ s ∈ Icc 0 (dist x y), s ≤ Λ (τ s) - Λ 0 := fun s hs => by
    have := hΛ 0 m0 _ (hτ s hs).1 (hτ s hs).1.1
    rwa [h0, hd s hs] at this
  have hr : ∀ s ∈ Icc 0 (dist x y), dist x y - s ≤ Λ 1 - Λ (τ s) := fun s hs => by
    have h2 := hΛ _ (hτ s hs).1 1 m1 (hτ s hs).1.2
    have h3 := dist_triangle x (γ (τ s)) y
    rw [h1] at h2; rw [hd s hs] at h3; linarith
  have md : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
  refine ⟨γ ∘ τ, ?_, ?_, fun s hs t ht hst => ⟨?_, ?_⟩⟩
  · exact (dist_eq_zero.1 (hd 0 ⟨le_rfl, dist_nonneg⟩)).symm
  · have h2 := hΛ _ (hτ _ md).1 1 m1 (hτ _ md).1.2
    rw [h1] at h2
    exact h2.trans (by linarith [hl _ md])
  · have := dist_triangle x (γ (τ s)) (γ (τ t))
    rw [hd s hs, hd t ht] at this
    simp only [Function.comp_apply]; linarith
  · exact (hΛ _ (hτ s hs).1 _ (hτ t ht).1 (hmono s hs t ht hst)).trans (by linarith [hl s hs, hr t ht])

/-- A point beyond the ball of radius `r` around `x` is almost as close to this ball as its distance from `x` allows. -/
theorem AlmostShortestPaths.exists_near (h : AlmostShortestPaths X) {x y : X} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hy : dist x y ≤ r + δ) : ∃ z, dist x z ≤ r ∧ dist z y ≤ 2 * δ := by
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨x, (dist_self x).le, by linarith⟩
  by_cases hyr : dist x y ≤ r
  · exact ⟨y, hyr, by rw [dist_self]; linarith⟩
  have hε : 0 < min r (δ / 3) := lt_min hr (by linarith)
  have h1 := min_le_left r (δ / 3)
  have h2 := min_le_right r (δ / 3)
  obtain ⟨σ, h0, hσ, H⟩ := h.exists_almost x y hε
  have m0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
  have m1 : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
  have m : r - min r (δ / 3) ∈ Icc 0 (dist x y) := ⟨by linarith, by linarith [not_le.1 hyr]⟩
  refine ⟨σ (r - min r (δ / 3)), ?_, ?_⟩
  · have := (H 0 m0 _ m m.1).2
    rw [h0] at this; linarith
  · have h3 := (H _ m _ m1 m.2).2
    have h4 := dist_triangle (σ (r - min r (δ / 3))) (σ (dist x y)) y
    linarith

/-- The theorem of Hopf and Rinow for metric spaces: if the space is complete and locally compact, closed balls are
compact. The set of radii of compact balls around a point is closed, because a ball is totally bounded if the smaller
ones are, and it is open, because a compact set has a compact neighborhood. -/
theorem AlmostShortestPaths.properSpace [CompleteSpace X] [LocallyCompactSpace X] (h : AlmostShortestPaths X) :
    ProperSpace X := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact ⟨fun x => hX.elim x⟩
  let R : Set ℝ := {r | 0 ≤ r ∧ IsCompact (closedBall x r)}
  have hdown : ∀ r ∈ R, ∀ s, s ≤ r → IsCompact (closedBall x s) := fun r hr s hs =>
    hr.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hs)
  have h0 : (0 : ℝ) ∈ R := ⟨le_rfl, by rw [closedBall_zero]; exact isCompact_singleton⟩
  have key : ∀ r, 0 ≤ r → IsCompact (closedBall x r) := by
    by_contra! hn
    obtain ⟨b, hb0, hb⟩ := hn
    have hbd : BddAbove R := ⟨b, fun r hr => not_lt.1 fun h => hb (hdown r hr b h.le)⟩
    have hs0 : 0 ≤ sSup R := le_csSup hbd h0
    have hc : IsCompact (closedBall x (sSup R)) := by
      refine isCompact_iff_totallyBounded_isComplete.2 ⟨Metric.totallyBounded_iff.2 fun ε hε => ?_,
        isClosed_closedBall.isComplete⟩
      obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show sSup R - ε / 4 < sSup R by linarith)
      obtain ⟨t, ht, ht'⟩ := Metric.totallyBounded_iff.1 hr.2.totallyBounded (ε / 2) (half_pos hε)
      refine ⟨t, ht, fun y hy => ?_⟩
      rw [mem_closedBall'] at hy
      obtain ⟨z, hz, hzy⟩ := h.exists_near hr.1 (show 0 < ε / 4 by linarith) (show dist x y ≤ r + ε / 4 by linarith)
      obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 (ht' (mem_closedBall'.2 hz))
      refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
      rw [mem_ball] at hw' ⊢
      have := dist_triangle y z w
      rw [dist_comm y z] at this; linarith
    obtain ⟨δ, hδ, hc'⟩ := hc.exists_isCompact_cthickening
    have h1 : sSup R + δ / 2 ∈ R := by
      refine ⟨by linarith, hc'.of_isClosed_subset isClosed_closedBall fun y hy => ?_⟩
      obtain ⟨z, hz, hzy⟩ := h.exists_near hs0 (half_pos hδ) (mem_closedBall'.1 hy)
      refine mem_cthickening_of_dist_le y z δ _ (mem_closedBall'.2 hz) ?_
      rw [dist_comm]; linarith
    linarith [le_csSup hbd h1]
  exact .of_seq_closedBall (x := x) (l := atTop) (r := id) tendsto_id ((eventually_ge_atTop 0).mono key)

/-- The local version of `AlmostShortestPaths.shortestPaths`. The paths
approaching the optimal length eventually stay in a single compact
ball. Completeness of the ambient space is immaterial. -/
theorem AlmostShortestPaths.shortestPath_of_isCompact (h : AlmostShortestPaths X)
    {q x y : X} {r : ℝ} (hc : IsCompact (closedBall q r)) (hxy : dist q x + dist x y < r) :
    ∃ σ : ℝ → X, σ 0 = x ∧ σ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (σ s) (σ t) = |t - s| := by
  have : Nonempty X := ⟨x⟩
  choose σ h0 h1 hσ using fun n : ℕ => h.exists_almost x y (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) F (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hF
  have m0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
  have m1 : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
  have hlim : ∀ s, s ∈ Icc 0 (dist x y) → ∃ p, Tendsto (fun n => σ n s) F (𝓝 p) := fun s hs => by
    have h2 : ∀ᶠ n in F, σ n s ∈ closedBall q r := by
      filter_upwards [hε.eventually_lt_const (sub_pos.mpr hxy)] with n hn
      have h3 := (hσ n 0 m0 s hs hs.1).2
      rw [h0] at h3
      rw [mem_closedBall']
      linarith [dist_triangle q x (σ n s), hs.2]
    obtain ⟨p, -, hp⟩ := hc.ultrafilter_le_nhds (F.map fun n => σ n s) (le_principal_iff.2 (mem_map.2 h2))
    exact ⟨p, hp⟩
  choose! p hp using hlim
  have key : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), s ≤ t → dist (p s) (p t) = t - s := by
    intro s hs t ht hst
    have h2 := (hp s hs).dist (hp t ht)
    refine le_antisymm ?_ (ge_of_tendsto' h2 fun n => (hσ n s hs t ht hst).1)
    simpa using le_of_tendsto_of_tendsto' h2 (hε.const_add (t - s)) fun n => (hσ n s hs t ht hst).2
  refine ⟨p, tendsto_nhds_unique (hp 0 m0) (by simp [h0]), ?_, fun s hs t ht => ?_⟩
  · exact dist_le_zero.1 (le_of_tendsto_of_tendsto' ((hp _ m1).dist tendsto_const_nhds) hε h1)
  · rcases le_total s t with h | h
    · rw [key s hs t ht h, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, key t ht s hs h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]

/-- If closed balls are compact, almost shortest paths have a limit. -/
theorem AlmostShortestPaths.shortestPaths [ProperSpace X] (h : AlmostShortestPaths X) : ShortestPaths X := by
  intro x y
  exact h.shortestPath_of_isCompact (isCompact_closedBall x (dist x y + 1)) (by simp)

end PhysicalMemory
