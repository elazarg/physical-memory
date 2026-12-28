module

public import PhysicalMemory.DistanceProfile

/-!
# Two distinct shortest paths give the two halves of a circle

For spaces with the two distance profiles of `notes/RING.md`, one
disagreement forces the upper profile along the opposite path. This
separates the paths at every interior parameter, so the same formula
holds for every pair of points on opposite paths.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {X : Type} [MetricSpace X]

namespace TwoProfiles

private theorem opposite (H : TwoProfiles X) {L s : ℝ} {α β : ℝ → X}
    (hα : IsRay α 0 L) (hβ : IsRay β 0 L) (h₀ : α 0 = β 0) (h₁ : α L = β L)
    (hs : s ∈ Icc 0 L) (hne : α s ≠ β s) :
    ∀ t ∈ Icc 0 L, dist (α s) (β t) = min (s+t) (2*L-s-t) := by
  have hL := hs.1.trans hs.2
  have hleft : dist (α s) (β 0) = s := by
    rw [← h₀, dist_comm, hα _ ⟨le_rfl, hL⟩ _ hs, sub_zero, abs_of_nonneg hs.1]
  have hright : dist (α s) (β L) = L-s := by
    rw [← h₁, hα _ hs _ ⟨hL, le_rfl⟩, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  rcases H β L hL hβ (α s) with h | h
  · have he := h s hs
    rw [hleft, hright, sub_self, sub_self, max_self] at he
    exact (hne (dist_eq_zero.mp he)).elim
  intro t ht
  rw [h t ht, hleft, hright, show L-s+(L-t) = 2*L-s-t by ring]

/-- In the presence of the two profiles, two different shortest paths
between the same endpoints form an isometric circle of circumference 2L. -/
theorem arcs (H : TwoProfiles X) (hs : ShortestPaths X) {p q : X} (ht : TwoPaths p q) :
    ∃ L : ℝ, 0 < L ∧ ∃ α β : ℝ → X, IsRay α 0 L ∧ IsRay β 0 L ∧
      ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (α s) (β t) = min (s+t) (2*L-s-t) := by
  obtain ⟨α, β, hα, hβ, hp, hp', hq, hq', u, hu, hd⟩ := ht.exists_rays hs
  let L := dist p q
  have h₀ := hp.trans hp'.symm
  have h₁ := hq.trans hq'.symm
  have hupp := H.opposite hα hβ h₀ h₁ hu hd
  have hpos := dist_pos.mpr hd
  rw [hupp u hu, lt_min_iff] at hpos
  change 0 < u+u ∧ 0 < 2*L-u-u at hpos
  have hL : 0 < L := by linarith
  refine ⟨L, hL, α, β, hα, hβ, ?_⟩
  intro s hs'
  rcases hs'.1.eq_or_lt with h | h
  · intro t ht
    rw [← h, h₀, hβ _ ⟨le_rfl, hL.le⟩ _ ht, sub_zero, abs_of_nonneg ht.1,
      min_eq_left (by linarith [ht.2]), zero_add]
  rcases hs'.2.eq_or_lt with h' | h'
  · intro t ht
    rw [h', h₁, dist_comm, hβ _ ht _ ⟨hL.le, le_rfl⟩, abs_of_nonneg (sub_nonneg.mpr ht.2),
      min_eq_right (by linarith [ht.1])]
    ring
  apply H.opposite hα hβ h₀ h₁ hs'
  intro heq
  have he' := hupp s hs'
  rw [← heq, hα _ hu _ hs'] at he'
  change |s-u| = min (u+s) (2*L-u-s) at he'
  exact (ne_of_lt (show |s-u| < min (u+s) (2*L-u-s) by
    rw [lt_min_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)) he'

end TwoProfiles

end PhysicalMemory
