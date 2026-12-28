module

public import PhysicalMemory.RelayPattern

/-! # Operation count of the speed test -/

@[expose] public section

namespace PhysicalMemory.Relay

/-- Each round trip contributes two distinct edges. Each hit costs two
operations, and each miss costs three. -/
theorem card (a b : ℕ) : Nat.card (pattern a b).program.Op = 4*a + 6*b + 10 := by
  have hh : Function.Injective (hit (a := a) (b := b)) := by
    rintro ⟨(_|i), (_|_)⟩ ⟨(_|j), (_|_)⟩ h <;>
      simp [hit, start, mirror, finish, early] at h ⊢ <;> tauto
  have hm : Function.Injective (miss (a := a) (b := b)) := by
    rintro ⟨(_|i), (_|_)⟩ ⟨(_|j), (_|_)⟩ h <;>
      simp [miss, start, mirror, finish, late] at h ⊢ <;> tauto
  rw [Pattern.card_op]
  change 2 * Nat.card (Set.range (hit (a := a) (b := b))) +
    3 * Nat.card (Set.range (miss (a := a) (b := b))) = _
  rw [← Nat.card_congr (Equiv.ofInjective _ hh), ← Nat.card_congr (Equiv.ofInjective _ hm)]
  simp [Edge, Nat.card_eq_fintype_card]
  omega

end PhysicalMemory.Relay
