module

public import PhysicalMemory.Geometry.Inclusion
public import PhysicalMemory.Geometry.Cut

/-!
# Samples at the ends of two shortest paths

A dense sequence of events, no two of them lightlike related, that also contains events over many places `w` that have
two shortest paths from some place `x`. If the limit of maps that preserve the order of the samples is strict, the
spaces are similar.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Bundle

variable {X : Type} [MetricSpace X]

/-- There is an event at a given place and almost at a given time that is not lightlike related to finitely many. -/
theorem exists_generic_time (s : Finset (ℝ × X)) (t : ℝ) (w : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ t' : ℝ, |t' - t| < ε ∧ ∀ p ∈ s, NotLight p (t', w) := by
  classical
  let B : Set ℝ := ↑(s.image fun p => p.1 + dist p.2 w) ∪ ↑(s.image fun p => p.1 - dist p.2 w)
  have hB : B.Finite := (Finset.finite_toSet _).union (Finset.finite_toSet _)
  obtain ⟨t', ht', ht⟩ : ((Ioo (t - ε) (t + ε)) \ B).Nonempty :=
    (Set.Ioo_infinite (by linarith : t - ε < t + ε)).sdiff hB |>.nonempty
  refine ⟨t', abs_lt.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, fun p hp => ?_⟩
  have h1 : t' ≠ p.1 + dist p.2 w := fun h => ht (.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, h.symm⟩)))
  have h2 : t' ≠ p.1 - dist p.2 w := fun h => ht (.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, h.symm⟩)))
  unfold NotLight
  rcases lt_or_gt_of_ne h1 with k1 | k1
  · rcases lt_or_gt_of_ne h2 with k2 | k2
    · refine .inr (.inl ?_)
      change dist w p.2 < p.1 - t'
      rw [dist_comm]; linarith
    · refine .inr (.inr ?_)
      change |t' - p.1| < dist p.2 w
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · refine .inl ?_
    change dist p.2 w < t' - p.1
    linarith

/-- Samples at given places, almost at given times. -/
theorem exists_samples_at (T : ℕ → ℝ × X) : ∃ e : ℕ → ℝ × X, (∀ m n, m ≠ n → NotLight (e m) (e n)) ∧
    ∀ i, ∀ ε > 0, ∃ n, (e n).2 = (T i).2 ∧ |(e n).1 - (T i).1| < ε := by
  obtain ⟨e, h1, h2⟩ := exists_seq_of_finset
    (P := fun n y => y.2 = (T n.unpair.1).2 ∧ |y.1 - (T n.unpair.1).1| < 1 / ((n.unpair.2 : ℝ) + 1))
    (r := NotLight) fun n s => by
      obtain ⟨t, k1, k2⟩ := exists_generic_time s (T n.unpair.1).1 (T n.unpair.1).2
        (show 0 < 1 / ((n.unpair.2 : ℝ) + 1) by positivity)
      exact ⟨(t, (T n.unpair.1).2), ⟨rfl, k1⟩, k2⟩
  refine ⟨e, fun m n hmn => ?_, fun i ε hε => ?_⟩
  · rcases lt_or_gt_of_ne hmn with k | k
    · exact h2 _ _ k
    · exact (h2 _ _ k).symm
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have := h1 (Nat.pair i k)
    rw [Nat.unpair_pair] at this
    exact ⟨_, this.1, this.2.trans hk⟩

/-- A dense sequence of samples that is also dense over the ends of two shortest paths. -/
theorem exists_samples_twoPaths (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] : ∃ e : ℕ → ℝ × X,
    Dense (range e) ∧ (∀ m n, m ≠ n → NotLight (e m) (e n)) ∧
    ∀ x w, TwoPaths x w → ∀ t : ℝ, ∀ ε > 0, ∃ x' w' t', TwoPaths x' w' ∧ (t', w') ∈ range e ∧ dist x' x < ε ∧
      dist w' w < ε ∧ |t' - t| < ε := by
  obtain ⟨c, hc, hcd⟩ := TopologicalSpace.exists_countable_dense {p : X × X // TwoPaths p.1 p.2}
  obtain ⟨u, hu, hud⟩ := TopologicalSpace.exists_countable_dense (ℝ × X)
  obtain ⟨τ, hτ, hτd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let A : Set (ℝ × X) := u ∪ (fun q : ℝ × {p : X × X // TwoPaths p.1 p.2} => (q.1, q.2.1.2)) '' (τ ×ˢ c)
  have hA : A.Countable := hu.union ((hτ.prod hc).image _)
  have hne : A.Nonempty := hud.nonempty.mono subset_union_left
  obtain ⟨T, hT⟩ := hA.exists_eq_range hne
  obtain ⟨e, h1, h2⟩ := exists_samples_at T
  refine ⟨e, Metric.dense_iff.2 fun x r hr => ?_, h1, fun x w hxw t ε hε => ?_⟩
  · obtain ⟨y, hy, hyu⟩ := Metric.dense_iff.1 hud x (r / 2) (half_pos hr)
    obtain ⟨i, rfl⟩ : y ∈ range T := hT ▸ .inl hyu
    obtain ⟨n, k1, k2⟩ := h2 i (r / 2) (half_pos hr)
    refine ⟨e n, ?_, mem_range_self n⟩
    have k3 : dist (e n) (T i) < r / 2 := by
      rw [Prod.dist_eq, k1, dist_self, Real.dist_eq]; exact max_lt k2 (half_pos hr)
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle (e n) (T i) x]
  · obtain ⟨⟨⟨x', w'⟩, hp⟩, hy, hpc⟩ := Metric.dense_iff.1 hcd ⟨(x, w), hxw⟩ ε hε
    obtain ⟨t₁, ht₁, htτ⟩ := Metric.dense_iff.1 hτd t (ε / 2) (half_pos hε)
    obtain ⟨i, hi⟩ : (t₁, w') ∈ range T := hT ▸ .inr ⟨(t₁, ⟨(x', w'), hp⟩), ⟨htτ, hpc⟩, rfl⟩
    obtain ⟨n, k1, k2⟩ := h2 i (ε / 2) (half_pos hε)
    rw [hi] at k1 k2
    have hy : dist ((x', w') : X × X) (x, w) < ε := hy
    rw [Prod.dist_eq, max_lt_iff] at hy
    refine ⟨x', w', (e n).1, hp, ⟨n, Prod.ext rfl k1⟩, hy.1, hy.2, ?_⟩
    rw [mem_ball, Real.dist_eq] at ht₁
    calc |(e n).1 - t| ≤ |(e n).1 - t₁| + |t₁ - t| := abs_sub_le _ _ _
      _ < ε := by linarith

end PhysicalMemory
