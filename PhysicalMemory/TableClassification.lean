module

public import PhysicalMemory.TableOverlap
public import PhysicalMemory.SparseCompare
public import PhysicalMemory.SingleClockExample

/-!
# Classification of fixed tables allowing zero delays

The corollary in `notes/INVERSE.md`. The sole additional identification
is between tables supported on the same connection, with both directions
positive. For symmetric tables that case too amounts to a change of scale.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} [Finite I] [Finite R] {D E : Table I R}

private theorem transport
    (h : Affine D E ∨ ∃ i x, D.Single i x ∧ E.Single i x) : Full D E ∧ Full E D := by
  rcases h with ha | ⟨_, _, hd, he⟩
  · exact ⟨ha.full, ha.symm.full⟩
  · exact ⟨single_full hd he, single_full he hd⟩

theorem classify (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R) :
    (Includes D E ∧ Includes E D) ↔ Affine D E ∨ ∃ i x, D.Single i x ∧ E.Single i x := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  have : Nonempty R := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card R)).1
  constructor
  · rintro ⟨h,g⟩
    by_cases hd : D.Two
    · exact .inl (h.transfers.overlap g.transfers hi hr hd)
    have he : ¬ E.Two := fun ht => hd (g.transfers.two hi hr ht)
    exact sparse_compare hi hr (Table.sparse hd) (Table.sparse he) h g
  · intro h
    obtain ⟨f,g⟩ := transport h
    exact ⟨f.includes, g.includes⟩

theorem classify_full (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R) :
    (Includes D E ∧ Includes E D) ↔ Full D E ∧ Full E D :=
  ⟨fun h => transport ((classify hi hr).mp h), fun h => ⟨h.1.includes, h.2.includes⟩⟩

theorem symmetric_classification (hi : 3 ≤ Nat.card I) (hr : 3 ≤ Nat.card R)
    (hs : ∀ i x, D.send i x = D.back i x) (ht : ∀ i x, E.send i x = E.back i x) :
    (Includes D E ∧ Includes E D) ↔
    ∃ a : ℝ, 0 < a ∧ ∀ i x, E.send i x = a * D.send i x ∧ E.back i x = a * D.back i x := by
  rw [classify hi hr]
  constructor
  · rintro (ha | ⟨i, x, hd, he⟩)
    · exact ha.symmetric_scale hs ht
    refine ⟨_, div_pos he.2.1 hd.2.1, fun j y => ?_⟩
    rw [← hs j y, ← ht j y, and_self]
    by_cases hn : j ≠ i ∨ y ≠ x
    · rw [(he.1 j y hn).1, (hd.1 j y hn).1, mul_zero]
    · push Not at hn
      rw [hn.1, hn.2, div_mul_cancel₀ _ hd.2.1.ne']
  · rintro ⟨a,ha,h⟩
    exact .inl ⟨a, fun _ => 0, fun _ => 0, ha, fun i x => by simpa using h i x⟩

end PhysicalMemory.Fixed
