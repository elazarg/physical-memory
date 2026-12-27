module

public import PhysicalMemory.Geometry.Direction

/-!
# The past of a distant event in a collapse to a point

Lemma 6 of `notes/CUTPOINTS.md`. If `ν₀ = 0`, the maps collapse to one event, and the limit order is that of Minkowski
space. If the coordinates of the events `y n` are not bounded, the limit of their pasts is a half-space.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q D : ℝ × ℝ × F} {n : ℕ} {l : Ultrafilter ℕ} {Y : ℕ → ℝ × ℝ × F}

theorem mem_dom_of_eq_zero (h0 : N.ν₀ = 0) (v : ℝ) : v ∈ N.dom := by
  change |N.ν₀ * v| < N.β
  rw [h0, zero_mul, abs_zero]; exact N.β_pos

/-- The events `Y n` escape: their coordinates have no limit along the ultrafilter. -/
def Escapes (l : Ultrafilter ℕ) (Y : ℕ → ℝ × ℝ × F) : Prop := ∀ R, ¬ Tendsto Y l (𝓝 R)

variable [FiniteDimensional ℝ F]

/-- The past of events that escape is a half-space in the limit. `P₀` is a point whose events are before them. -/
theorem exists_halfSpace (hX : ShortestPaths X) (h0 : N.ν₀ = 0) (hl : (l : Filter ℕ) ≤ atTop) {P₀ : ℝ × ℝ × F}
    (hY : ∀ᶠ n in (l : Filter ℕ), N.NearCoord n (Y n)) (hesc : Escapes l Y)
    (h : ∀ᶠ n in (l : Filter ℕ), Causal (N.event n P₀) (N.event n (Y n))) :
    ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, f ≠ 0 ∧ ∀ (P : ℝ × ℝ × F) (a : ℕ → ℝ × ℝ × F), Tendsto a l (𝓝 P) →
      ((∀ᶠ n in (l : Filter ℕ), Causal (N.event n (a n)) (N.event n (Y n))) →
        ∀ D, 0 < f (D - P) → ∀ᶠ n in (l : Filter ℕ), Causal (N.event n D) (N.event n (Y n))) ∧
      ((∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n (a n)) (N.event n (Y n))) →
        ∀ D, f (D - P) < 0 → ∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n D) (N.event n (Y n))) := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have hdom := N.mem_dom_of_eq_zero h0
  -- the coordinates `u` and `v` are not bounded
  have hL : Tendsto (fun n => 1 + |(Y n).1| + |(Y n).2.1|) l atTop := tendsto_atTop.2 fun B => by
    by_contra k
    have hB' : ∀ᶠ n in (l : Filter ℕ), 1 + |(Y n).1| + |(Y n).2.1| ≤ B :=
      (Ultrafilter.eventually_not.2 k).mono fun n k => (not_le.1 k).le
    obtain ⟨R, -, hR⟩ := N.exists_tendsto_of_uv_bounded hl hY (hdom _) h hB'
    exact hesc R hR
  obtain ⟨L, hL0, p, hp0, hp⟩ := N.exists_slopes_of_atTop hl (hdom _) hY h hL
  have hp0 := hp0 h0
  obtain ⟨h1, h2⟩ : (p 0).1 ∈ ball (C.base F v₀) ρ ∧ C.grad A (p 0) ≠ 0 := ⟨(hp 0 (hdom _)).1, (hp 0 (hdom _)).2.1⟩
  -- events that are after `Y n` do not occur
  have hafter : ∀ D, ∀ᶠ n in (l : Filter ℕ), ¬ Causal (N.event n (Y n)) (N.event n D) := fun D =>
    Ultrafilter.eventually_not.2 fun k => by
      obtain ⟨R, -, hR⟩ := N.exists_tendsto_of_between hl hY (hdom _) (hdom _) h k
      exact hesc R hR
  refine ⟨C.grad A (p 0), h2, fun P a ha => ?_⟩
  -- the estimate for `a n` and `D`
  have key : ∀ D, ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), N.args n (a n) (Y n) ∈ ball (C.base F v₀) ρ ∧
      N.args n D (Y n) ∈ ball (C.base F v₀) ρ ∧
      |(L n)⁻¹ * N.sepTo n (Y n) D - (L n)⁻¹ * N.sepTo n (Y n) (a n) - C.grad A (p 0) (D - P)| ≤ ε := by
    intro D ε hε
    have : ProperSpace (ℝ × ℝ × F) := inferInstance
    obtain ⟨r, hr⟩ : ∃ r, ‖P‖ + ‖D‖ + 1 = r := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [← hr]; positivity
    have k1 := N.eventually_approx hL0 (T := closedBall 0 r) (isCompact_closedBall _ _) (convex_closedBall _ _)
      (fun P _ => by have := (hp P (hdom _)).2.2; rwa [hp0] at this) h1 (ε := ε / (4 * r)) (by positivity)
    have k2 : ∀ᶠ n in (l : Filter ℕ), a n ∈ closedBall (0 : ℝ × ℝ × F) r :=
      ha.eventually_mem (mem_of_superset (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; linarith [norm_nonneg D])) ball_subset_closedBall)
    have k3 : D ∈ closedBall (0 : ℝ × ℝ × F) r := by
      rw [mem_closedBall_zero_iff]; linarith [norm_nonneg P]
    have k4 : Tendsto (fun n => C.grad A (p 0) (P - a n)) l (𝓝 0) := by
      have k := ((C.grad A (p 0)).continuous.tendsto _).comp (ha.const_sub P)
      rwa [sub_self, map_zero] at k
    filter_upwards [k1, k2, k4.eventually (ball_mem_nhds _ (half_pos hε))] with n a1 a2 a3
    refine ⟨(a1 _ a2 _ k3).1, (a1 _ k3 _ a2).1, ?_⟩
    have b1 := (a1 _ k3 _ a2).2
    have b2 : ‖D - a n‖ ≤ 2 * r := (norm_sub_le _ _).trans (by
      rw [mem_closedBall_zero_iff] at k3 a2; linarith)
    have b3 : ε / (4 * r) * ‖D - a n‖ ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left b2 (by positivity)).trans (le_of_eq ?_)
      field_simp; ring
    have b4 : C.grad A (p 0) (D - a n) = C.grad A (p 0) (D - P) + C.grad A (p 0) (P - a n) := by
      rw [← map_add]; congr 1; abel
    rw [dist_zero_right, Real.norm_eq_abs] at a3
    rw [b4] at b1
    have b5 := abs_le.1 (b1.trans b3)
    have b6 := abs_lt.1 a3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun hc D hD => ?_, fun hc D hD => ?_⟩
  · filter_upwards [key D _ (half_pos hD), hc, hafter D] with n k1 k2 k3
    by_contra k4
    have c1 := N.sepTo_nonneg k1.1 k2
    have c2 := N.sepTo_neg k1.2.1 k4 k3
    have c3 := mul_nonneg (inv_pos.2 (hL0 n)).le c1
    have c4 := mul_neg_of_pos_of_neg (inv_pos.2 (hL0 n)) c2
    linarith [(abs_le.1 k1.2.2).1]
  · obtain ⟨Q, hQ⟩ : ∃ Q, ∀ᶠ n in (l : Filter ℕ), Causal (N.event n (a n)) (N.event n Q) := by
      have O := N.orderLimit hX hl
      obtain ⟨Q, -, hQ⟩ := mem_closure_iff.1 (O.mem_closure_future ⟨P, hdom _⟩) univ isOpen_univ (mem_univ _)
      exact ⟨Q.1, (N.eventually_before hl ha tendsto_const_nhds (hdom _) Q.2 hQ).mono fun _ k => k.causal⟩
    filter_upwards [key D _ (half_pos (neg_pos.2 hD)), hc, hafter Q, hQ] with n k1 k2 k3 k5 k4
    have c1 := N.sepTo_nonneg k1.2.1 k4
    have c2 := N.sepTo_neg k1.1 k2 fun k => k3 (k.trans k5)
    have c3 := mul_nonneg (inv_pos.2 (hL0 n)).le c1
    have c4 := mul_neg_of_pos_of_neg (inv_pos.2 (hL0 n)) c2
    linarith [(abs_le.1 k1.2.2).2]

end Magnified

end PhysicalMemory
