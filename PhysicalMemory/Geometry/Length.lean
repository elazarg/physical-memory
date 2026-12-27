module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicalMemory.Free

/-!
# Shortest paths as limits of almost shortest paths

A compact space in which the distance is the infimum of the lengths of paths has shortest paths.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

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

theorem AlmostShortestPaths.shortestPaths [CompactSpace X] (h : AlmostShortestPaths X) : ShortestPaths X := by
  intro x y
  choose σ h0 h1 hσ using fun n : ℕ => h.exists_almost x y (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hlim : ∀ s, ∃ p, Tendsto (fun n => σ n s) F (𝓝 p) := fun s => by
    obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds (F.map fun n => σ n s) (by simp)
    exact ⟨p, hp⟩
  choose p hp using hlim
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) F (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hF
  have key : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), s ≤ t → dist (p s) (p t) = t - s := by
    intro s hs t ht hst
    have h2 := (hp s).dist (hp t)
    refine le_antisymm ?_ (ge_of_tendsto' h2 fun n => (hσ n s hs t ht hst).1)
    simpa using le_of_tendsto_of_tendsto' h2 (hε.const_add (t - s)) fun n => (hσ n s hs t ht hst).2
  refine ⟨p, tendsto_nhds_unique (hp 0) (by simp [h0]), ?_, fun s hs t ht => ?_⟩
  · exact dist_le_zero.1 (le_of_tendsto_of_tendsto' ((hp (dist x y)).dist tendsto_const_nhds) hε h1)
  · rcases le_total s t with h | h
    · rw [key s hs t ht h, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, key t ht s hs h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]

end PhysicalMemory
