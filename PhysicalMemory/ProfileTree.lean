module

public import PhysicalMemory.DistanceProfile
public import PhysicalMemory.NineWrites

/-!
# Distance profiles on a real tree

On a uniquely geodesic space the upper profile can occur only for
a degenerate triangle. The lower profile supplies a common point on
the three sides of a triangle. Ordering two such points along a shared
side proves the four-point condition. Conversely, the four-point
condition forces both uniqueness and the lower profile.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {X : Type} [MetricSpace X]

/-- Two intermediate points of a unique segment occur in order of
their distance from the start. -/
private theorem ordered (hs : ShortestPaths X) {p q u v : X} (hu : ¬ TwoPaths p q)
    (ha : dist p u + dist u q = dist p q) (hb : dist p v + dist v q = dist p q)
    (hle : dist p u ≤ dist p v) : dist p u + dist u v = dist p v := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := hs p v
  obtain ⟨h, h'⟩ := IsRay.ends (γ := γ) (L := dist p v) (t := dist p u) hγ ⟨dist_nonneg, hle⟩
  rw [h₀] at h
  rw [h₁] at h'
  have he : γ (dist p u) = u := by
    by_contra hne
    refine hu ⟨_, _, hne, h, ?_, ha⟩
    linarith only [h, h', hb, dist_triangle p (γ (dist p u)) q, dist_triangle (γ (dist p u)) v q]
  rw [he] at h'
  linarith

/-- The distance profile along any segment is one of the two bounds.
With unique segments this makes every triangle a tripod. -/
theorem TwoProfiles.tree (H : TwoProfiles X) (hs : ShortestPaths X)
    (hu : ∀ p q : X, ¬ TwoPaths p q) : IsRealTree X := by
  refine ⟨hs, hu, ?_⟩
  intro p q c
  obtain ⟨γ, h₀, h₁, hγ⟩ := hs p q
  have he (t : ℝ) (ht : t ∈ Icc 0 (dist p q)) :
      dist p (γ t) = t ∧ dist (γ t) q = dist p q - t := by
    simpa only [h₀, h₁] using IsRay.ends (γ := γ) hγ ht
  have h₁' := dist_triangle c p q
  have h₂' := dist_triangle c q p
  rw [dist_comm q p] at h₂'
  rcases H γ (dist p q) dist_nonneg hγ c with low | high
  · -- At the minimum both lower bounds are attained.
    let t := (dist p q + dist c p - dist c q)/2
    have ht : t ∈ Icc 0 (dist p q) := by
      unfold t
      constructor <;> linarith
    obtain ⟨hp, hq⟩ := he t ht
    have hm := low t ht
    rw [h₀, h₁, max_eq_left (by unfold t; linarith)] at hm
    refine ⟨γ t, by linarith, ?_, ?_⟩
    · rw [dist_comm (γ t) c, dist_comm p c]
      linarith
    · rw [dist_comm q (γ t), dist_comm (γ t) c, dist_comm q c]
      unfold t at *
      linarith
  · -- Both endpoints lie on the unique segment from c to the peak.
    let t := (dist p q + dist c q - dist c p)/2
    have ht : t ∈ Icc 0 (dist p q) := by
      unfold t
      constructor <;> linarith
    obtain ⟨hp, hq⟩ := he t ht
    have hm := high t ht
    rw [h₀, h₁, min_eq_left (by unfold t; linarith)] at hm
    have cp : dist c p + dist p (γ t) = dist c (γ t) := by rw [hp, hm]
    have cq : dist c q + dist q (γ t) = dist c (γ t) := by
      rw [dist_comm q (γ t), hq, hm]
      unfold t
      ring
    rcases le_total (dist c p) (dist c q) with h | h
    · have h' := ordered hs (hu _ _) cp cq h
      refine ⟨p, by simp, by simp, ?_⟩
      rw [dist_comm q p, dist_comm p c, dist_comm q c]
      exact (add_comm _ _).trans h'
    · have h' := ordered hs (hu _ _) cq cp h
      refine ⟨q, by simp, ?_, by simp⟩
      rw [dist_comm p q, dist_comm q c, dist_comm p c]
      exact (add_comm _ _).trans h'

/-- Project r and s onto the segment pq using their tripods. The order
of the projections determines which competing pairing is at least as long. -/
theorem IsRealTree.no_gap (ht : IsRealTree X) : ¬ FourPointGap X 0 := by
  rintro ⟨p, q, r, s, h₁, h₂⟩
  obtain ⟨m, hm, hpr, hqr⟩ := ht.2.2 p q r
  obtain ⟨n, hn, hps, hqs⟩ := ht.2.2 p q s
  rcases le_total (dist p m) (dist p n) with h | h
  · have hmn := ordered ht.1 (ht.2.1 p q) hm hn h
    linarith only [h₂, hm, hmn, hqr, hps, dist_triangle r m s,
      dist_triangle m n s, dist_comm r m, dist_comm q m]
  · have hnm := ordered ht.1 (ht.2.1 p q) hn hm h
    linarith only [h₁, hn, hnm, hpr, hqs, dist_triangle r m s,
      dist_triangle m n s, dist_comm r m, dist_comm q n, dist_comm n m]

/-- A strict excess above both lower bounds witnesses a four-point gap. -/
theorem lowerProfile_of_no_gap (hn : ¬ FourPointGap X 0)
    {γ : ℝ → X} {L : ℝ} (hL : 0 ≤ L) (hγ : IsRay γ 0 L) (c : X) :
    LowerProfile γ L c := by
  intro t ht
  obtain ⟨hp, hq⟩ := IsRay.ends hγ ht
  have he : dist (γ 0) (γ L) = L := (IsRay.ends hγ (right_mem_Icc.mpr hL)).1
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
    refine hn ⟨γ 0, γ L, γ t, c, ?_, ?_⟩
    · rw [dist_comm (γ L) c, dist_comm (γ t) c]
      linarith
    · rw [dist_comm (γ 0) c, dist_comm (γ L) (γ t), dist_comm (γ t) c]
      linarith
  · apply max_le
    · linarith only [hp, dist_triangle c (γ t) (γ 0), dist_comm (γ t) (γ 0)]
    · linarith only [hq, dist_triangle c (γ t) (γ L)]

theorem IsRealTree.twoProfiles (ht : IsRealTree X) : TwoProfiles X :=
  fun _ _ hL hγ c => .inl (lowerProfile_of_no_gap ht.no_gap hL hγ c)

/-- For geodesic spaces the four-point condition characterizes real trees. -/
theorem isRealTree_of_no_gap (hs : ShortestPaths X) (hn : ¬ FourPointGap X 0) :
    IsRealTree X := by
  have H : TwoProfiles X :=
    fun _ _ hL hγ c => .inl (lowerProfile_of_no_gap hn hL hγ c)
  apply H.tree hs
  rintro p q ⟨u, v, hne, he, hu, hv⟩
  have hpos := dist_pos.mpr hne
  refine hn ⟨p, q, u, v, ?_, ?_⟩
  · rw [dist_comm q v]
    linarith
  · rw [dist_comm q u]
    linarith

end PhysicalMemory
