module

public import PhysicalMemory.BoundedWait

/-!
# The observed wait cutoff

The test demands a wait strictly longer than a given nonnegative h.
Adjoin zero to the achievable thresholds before taking the supremum,
so the cutoff is zero when no positive wait is possible.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Set

variable {X : Type} [MetricSpace X] [Nonempty X] {D h : ℝ}

noncomputable def cutoff (X : Type) [MetricSpace X] [Nonempty X] (D : ℝ) : ℝ :=
  sSup (insert 0 {h | 0 ≤ h ∧ Bounded X D h})

/-- The cutoff is determined by the read values and the timed pause.
Equality never suffices, even if the placement is allowed to vary. -/
theorem bounded_iff_lt_cutoff (hh : 0 ≤ h) : Bounded X D h ↔ h < cutoff X D := by
  let S := insert (0 : ℝ) {s | 0 ≤ s ∧ Bounded X D s}
  have hS : S.Nonempty := ⟨0, Or.inl rfl⟩
  constructor
  · have hb : BddAbove S := by
      refine ⟨max 0 D, ?_⟩
      rintro s (rfl | ⟨hs, he⟩)
      · exact le_max_left _ _
      · exact (bounded_lt hs he).le.trans (le_max_right _ _)
    rintro ⟨E, hab, hcx, hw, hr⟩
    obtain ⟨s, hs, hs'⟩ := exists_between (show h < E.issue 3 - E.issue 2 by linarith)
    exact hs.trans_le (le_csSup hb (.inr ⟨hh.trans hs.le, E, hab, hcx, by linarith, hr⟩))
  · intro hc
    by_contra hn
    apply hc.not_ge
    refine csSup_le hS ?_
    rintro s (rfl | ⟨_, E, hab, hcx, hw, hr⟩)
    · exact hh
    exact le_of_not_gt fun hs => hn ⟨E, hab, hcx, by linarith, hr⟩

end PhysicalMemory.FourPoint
