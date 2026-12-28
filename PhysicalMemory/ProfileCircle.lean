module

public import PhysicalMemory.DistanceProfile

/-!
# Two shortest arcs form an intrinsic circle

Use positive and negative representatives of the same circle for the
two arcs. Distances determine the resulting map even at the two shared
endpoints, where either representative is available.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {L : ℝ}

/-- Every point lies on the positive or negative half of the circle. -/
theorem circle_arc_cases (hL : 0 < L) (u : AddCircle (2*L)) :
    ∃ s ∈ Icc 0 L, u = ↑s ∨ u = ↑(-s) := by
  have : Fact (0 < 2*L) := ⟨by positivity⟩
  let v := AddCircle.equivIco (2*L) (-L) u
  have hv : (v.val : AddCircle (2*L)) = u := AddCircle.coe_equivIco
  have hb : -L ≤ v.val ∧ v.val < -L + 2*L := v.property
  rcases le_total 0 v.val with h | h
  · exact ⟨v.val, ⟨h, by linarith⟩, .inl hv.symm⟩
  · exact ⟨-v.val, ⟨by linarith, by linarith⟩, .inr (by rw [neg_neg, hv])⟩

/-- Distances within a semicircle are ordinary interval distances. -/
theorem circle_dist_short (hL : 0 < L) {s t : ℝ} (h : |t-s| ≤ L) :
    dist (s : AddCircle (2*L)) (t : AddCircle (2*L)) = |t-s| := by
  rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  apply (AddCircle.norm_coe_eq_abs_iff _ (by positivity : 2*L ≠ 0)).mpr
  rw [abs_of_pos (by positivity : 0 < 2*L)]
  linarith

/-- On different semicircles take the shorter route through either end. -/
theorem circle_dist_across (hL : 0 < L) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (s : AddCircle (2*L)) ((-t : ℝ) : AddCircle (2*L)) = min (s+t) (2*L-s-t) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨ht₀, ht₁⟩ := ht
  rcases le_total (s+t) L with h | h
  · rw [circle_dist_short hL (abs_le.mpr (by constructor <;> linarith)),
      abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    ring
  · rw [← AddCircle.coe_add_period (2*L) (-t),
      circle_dist_short hL (abs_le.mpr (by constructor <;> linarith)),
      abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring

variable {X : Type} [MetricSpace X]

/-- The embedding agrees with both parametrizations, including their ends. -/
theorem circle_of_arcs_with_values (hL : 0 < L) {α β : ℝ → X}
    (ha : IsRay α 0 L) (hb : IsRay β 0 L)
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (α s) (β t) = min (s+t) (2*L-s-t)) :
    ∃ f : AddCircle (2*L) → X, Isometry f ∧
      ∀ s ∈ Icc 0 L, f ↑s = α s ∧ f ↑(-s) = β s := by
  let R (u : AddCircle (2*L)) (x : X) :=
    ∃ s ∈ Icc 0 L, (u = ↑s ∧ x = α s) ∨ (u = ↑(-s) ∧ x = β s)
  have total (u) : ∃ x, R u x := by
    obtain ⟨s, hs, he | he⟩ := circle_arc_cases hL u
    · exact ⟨α s, s, hs, .inl ⟨he, rfl⟩⟩
    · exact ⟨β s, s, hs, .inr ⟨he, rfl⟩⟩
  have distances {u v x y} (hu : R u x) (hv : R v y) : dist x y = dist u v := by
    obtain ⟨s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hu <;>
      obtain ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hv
    · exact (ha s hs t ht).trans (circle_dist_short hL
        (abs_le.mpr (by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))).symm
    · exact (h s hs t ht).trans (circle_dist_across hL hs ht).symm
    · rw [dist_comm, dist_comm _ (t : AddCircle (2*L)), h t ht s hs, circle_dist_across hL ht hs]
    · rw [hb s hs t ht, circle_dist_short hL
        (abs_le.mpr (by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))]
      rw [neg_sub_neg, abs_sub_comm]
  choose f hf using total
  have agree {u x} (hx : R u x) : f u = x :=
    dist_eq_zero.mp ((distances (hf u) hx).trans (dist_self _))
  exact ⟨f, isometry_iff_dist_eq.mpr (fun u v => distances (hf u) (hf v)), fun s hs =>
    ⟨agree ⟨s, hs, .inl ⟨rfl, rfl⟩⟩, agree ⟨s, hs, .inr ⟨rfl, rfl⟩⟩⟩⟩

/-- Two shortest arcs with the upper distance profile contain an
isometric copy of the circle of circumference twice their length. -/
theorem circle_of_arcs (hL : 0 < L) {α β : ℝ → X} (ha : IsRay α 0 L) (hb : IsRay β 0 L)
    (h : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (α s) (β t) = min (s+t) (2*L-s-t)) :
    ∃ f : AddCircle (2*L) → X, Isometry f :=
  (circle_of_arcs_with_values hL ha hb h).imp fun _ hf => hf.1

end PhysicalMemory
