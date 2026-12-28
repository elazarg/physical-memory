module

public import PhysicalMemory.CubicSide
public import PhysicalMemory.SectionMax
public import PhysicalMemory.SmallWait
public import PhysicalMemory.WaitCurvature
public import PhysicalMemory.WaitCutoff

/-!
# Curvature in the cubic term of the longest wait

A square near a maximizing tangent plane realizes each smaller
coefficient. Uniform comparison rules out every larger coefficient,
even when the four sites move with D. Taking the supremum gives the
limit for the cutoff measured by the program.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Set Filter Topology Manifold Bundle

variable {X : Type} [MetricSpace X] [Nonempty X] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {K k : ℝ}

private theorem positive_threshold (k : ℝ) :
    ∀ᶠ D in 𝓝[>] (0:ℝ), 0 ≤ (2-√2)*D + √2/48*k*D^3 := by
  let f (D : ℝ) := 2-√2 + √2/48*k*D^2
  have h : 0 < f 0 := by simp [f]
  have hc : Continuous f := by unfold f; fun_prop
  filter_upwards [self_mem_nhdsWithin,
    ((hc.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds] with D hD hp
  unfold f at hp
  linarith only [mul_pos hp (show 0 < D from hD)]

/-- Above the cubic coefficient of an upper curvature bound, the
specified read values and pause are impossible at every small scale. -/
theorem cubic_upper (hX : IsClosedRiemannian d X)
    (hK : ∀ p : X, ∀ L, SectionalCurvature d p L → L ≤ K) (hk : K < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ¬ Bounded X (2*t) ((2-√2)*(2*t) + √2/48*k*(2*t)^3) := by
  -- Choose a nonzero comparison curvature even when the maximum is zero.
  obtain ⟨L,hL,hLK,hLk⟩ : ∃ L : ℝ, L ≠ 0 ∧ K ≤ L ∧ L < k := by
    by_cases hz : K = 0
    · exact ⟨k/2, by linarith, by linarith, by linarith⟩
    exact ⟨K, hz, le_rfl, hk⟩
  have h₂ : Tendsto (fun t => 2*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul 2).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos two_pos ht
  have hsmall := small_wait hX hL (fun p l hs => (hK p l hs).trans hLK)
  filter_upwards [h₂.eventually hsmall, h₂.eventually (positive_threshold k),
    cubic_side hLk] with t hu hp hc
  intro he
  have h := hu _ hp he
  rw [show 2*t - ((2-√2)*(2*t) + √2/48*k*(2*t)^3)/2 =
    √2*t - √2/12*k*t^3 by ring] at h
  exact hc.not_ge h.le

theorem cubic_limit (hX : IsClosedRiemannian d X) {p : X} (hp : SectionalCurvature d p K)
    (hK : ∀ q : X, ∀ L, SectionalCurvature d q L → L ≤ K) :
    Tendsto (fun D : ℝ => (cutoff X D - (2-√2)*D) / D^3) (𝓝[>] 0) (𝓝 (√2/48*K)) := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  have h₂ : Tendsto (fun D => D/2) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).div_const 2).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with D hD using half_pos hD
  have hc : 0 < √2/48 := by positivity
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let k := a / (√2/48)
    have hk : k < K := (div_lt_iff₀ hc).mpr (by rwa [mul_comm K])
    have heq : √2/48*k = a := mul_div_cancel₀ _ hc.ne'
    filter_upwards [self_mem_nhdsWithin, positive_threshold k, h₂.eventually (cubic hp hk)]
      with D hD hpos he
    rw [mul_div_cancel₀ _ two_ne_zero] at he
    have h := (bounded_iff_lt_cutoff hpos).mp he
    rw [heq] at h
    exact (lt_div_iff₀ (pow_pos (show 0 < D from hD) 3)).mpr (by linarith)
  · intro b hb
    obtain ⟨k, hk, hk'⟩ := exists_between ((lt_div_iff₀ hc).mpr
      (show K * (√2/48) < b by rwa [mul_comm K]))
    have hu : √2/48*k < b := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hk'
    filter_upwards [self_mem_nhdsWithin, positive_threshold k, h₂.eventually (cubic_upper hX hK hk)]
      with D hD hpos he
    rw [mul_div_cancel₀ _ two_ne_zero, bounded_iff_lt_cutoff hpos, not_lt] at he
    exact lt_of_le_of_lt ((div_le_iff₀ (pow_pos (show 0 < D from hD) 3)).mpr
      (by linarith only [he])) hu

/-- The maximum in the formula is attained on the given manifold. -/
theorem longest_wait_asymptotic (hX : IsClosedRiemannian d X) (hd : 2 ≤ d) :
    ∃ p : X, ∃ K : ℝ, SectionalCurvature d p K ∧
      (∀ q : X, ∀ L, SectionalCurvature d q L → L ≤ K) ∧
      Tendsto (fun D : ℝ => (cutoff X D - (2-√2)*D) / D^3) (𝓝[>] 0) (𝓝 (√2/48*K)) := by
  obtain ⟨p, K, hp, hK⟩ := hX.max_section hd
  exact ⟨p,K,hp,hK,cubic_limit hX hp hK⟩

end PhysicalMemory.FourPoint
