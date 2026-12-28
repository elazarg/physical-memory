module

public import PhysicalMemory.TableAffine
public import PhysicalMemory.TableObserve
public import PhysicalMemory.TableRows
public import PhysicalMemory.TableColumns

/-!
# Reconstructing a fixed table from tagged reads

The positive-round-trip theorem of `notes/INVERSE.md`. Finite comparisons
of three rows or columns determine ratios by rational cuts. Overlapping
pairs fix a common scale. The resulting clock changes transport even
programs with repeated write values, preserving all landing orders.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

private theorem third {T : Type} [Finite T] (h : 3 ≤ Nat.card T) (x y : T) :
    ∃ z, z ≠ x ∧ z ≠ y := by
  classical
  let := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at h
  by_contra! hn
  have sub : Finset.univ ⊆ ({x,y} : Finset T) := by
    intro z _
    by_cases e : z = x
    · simp [e]
    · simp [hn z e]
  have ht := (Finset.card_le_card sub).trans (Finset.card_insert_le x {y})
  rw [Finset.card_univ, Finset.card_singleton] at ht
  omega

variable {I R : Type} [Finite I] [Finite R] [Nontrivial I] [Nontrivial R] {D E : Table I R}

/-- One-sided inclusion already determines the table. Only the source
table needs the positive round-trip hypothesis. -/
theorem reconstruct (size : 3 ≤ Nat.card I ∨ 3 ≤ Nat.card R) (hd : D.Positive) :
    Includes D E ↔ Affine D E := by
  refine ⟨fun h => ?_, fun h => h.full.includes⟩
  rcases size with hi | hr
  · exact (h.transfers.rows hd (third hi)).affine hd
  · exact (h.transfers.columns hd (third hr)).affine hd

/-- A tagged read outcome in every finite experiment recovers even
the orders of writes which no read observes. -/
theorem full_iff (size : 3 ≤ Nat.card I ∨ 3 ≤ Nat.card R) (hd : D.Positive) :
    Includes D E ↔ Full D E ∧ Full E D := by
  refine ⟨fun h => ?_, fun h => h.1.includes⟩
  have ha := (reconstruct size hd).mp h
  exact ⟨ha.full, ha.symm.full⟩

end PhysicalMemory.Fixed
