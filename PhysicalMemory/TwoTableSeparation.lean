module

public import PhysicalMemory.TwoTable
public import PhysicalMemory.TwoTableLower
public import PhysicalMemory.TwoTableSchedule
public import PhysicalMemory.TwoTableUpper

/-!
# Tagged reads detect the two ends of the interval

This closes the converse in `notes/TWOBYTWO.md`. The threshold test itself
works for arbitrary delay tables, even when the row differences vary.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

variable {D E : Table Bool Bool} {p q r s : ℝ}

namespace Test

/-- With k = n + 1 rounds the observed tags are possible exactly when
k times the round trip at x is less than the available time at y,
including the difference in clock offsets between x and y. -/
theorem threshold (n : ℕ) (D : Table Bool Bool) :
    (∃ t, (code n).Valid D t ∧ (code n).Produces D t values) ↔
      (n + 1 : ℝ) * short D < budget D := by
  constructor
  · rintro ⟨t, ht, hv⟩
    exact necessary ht hv
  · intro h
    let k : ℝ := n + 1
    have hk : 0 < 6*k := by unfold k; positivity
    let ε := (budget D - k * short D) / (6*k)
    have hε : 0 < ε := div_pos (sub_pos.mpr h) hk
    have eq : ε * (6*k) = budget D - k * short D := div_mul_cancel₀ _ hk.ne'
    refine ⟨issue D ε, valid D hε, produces hε ?_⟩
    change k * short D < budget D at h
    change k * step D ε < budget D
    unfold step
    linarith

end Test

theorem Layout.threshold (hD : Layout D p q) (n : ℕ) :
    (∃ t, (Test.code n).Valid D t ∧ (Test.code n).Produces D t Test.values) ↔
      (n + 1 : ℝ) * p < q := by
  have hx : Test.short D = p := hD.2 false false
  have hy : Test.budget D = q := by
    have y : D.send false true + D.back false true = q := hD.2 false true
    unfold Test.budget Test.offset
    linarith [hD.1]
  rw [Test.threshold, hx, hy]

private theorem Layout.transfer (hD : Layout D p q) (hE : Layout E r s)
    (inc : Includes D E) (n : ℕ) (h : (n + 1 : ℝ) * p < q) : (n + 1 : ℝ) * r < s := by
  obtain ⟨t, ht, hv⟩ := (hD.threshold n).mpr h
  exact (hE.threshold n).mp (inc (Test.code n) (Test.tagged n) t Test.values ht hv)

/-- Within this layout, tagged reads alone detect whether the ratio
lies in the indistinguishable interval. -/
theorem Family.includes_iff (hD : Family D p q) (hE : Layout E r s) :
    (Includes D E ∧ Includes E D) ↔ r < s ∧ s ≤ 2*r := by
  constructor
  · rintro ⟨he, hd⟩
    obtain ⟨_, hl, hr, hD'⟩ := hD
    constructor
    · simpa using hD'.transfer hE he 0 (by simpa using hl)
    · by_contra! h
      have := hE.transfer hD' hd 1 (by norm_num; linarith)
      norm_num at this
      linarith
  · rintro ⟨hl, hr⟩
    have h : Family E r s := ⟨by linarith, hl, hr, hE⟩
    exact ⟨(hD.full h).includes, (h.full hD).includes⟩

theorem Family.full_iff (hD : Family D p q) (hE : Layout E r s) :
    (Full D E ∧ Full E D) ↔ r < s ∧ s ≤ 2*r := by
  constructor
  · rintro ⟨he, hd⟩
    exact (hD.includes_iff hE).mp ⟨he.includes, hd.includes⟩
  · rintro ⟨hl, hr⟩
    have h : Family E r s := ⟨by linarith, hl, hr, hE⟩
    exact ⟨hD.full h, h.full hD⟩

end PhysicalMemory.Fixed.Two
