module

public import PhysicalMemory.FixedProgram

/-!
# Changes of clocks on a fixed table

The forward construction in `notes/INVERSE.md` works for any table,
including zero round trips, and for any write values. No spatial
positions or triangle inequalities are needed.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} {D E : Table I R}

theorem Affine.symm (h : Affine D E) : Affine E D := by
  obtain ⟨a, p, q, ha, he⟩ := h
  refine ⟨a⁻¹, fun i => -p i / a, fun x => -q x / a, inv_pos.mpr ha, fun i x => ?_⟩
  rw [(he i x).1, (he i x).2]
  constructor <;> field_simp <;> ring

/-- When the two directions have equal delays on each table, all
delays are determined up to the same positive scale. -/
theorem Affine.symmetric_scale (h : Affine D E)
    (hd : ∀ i x, D.send i x = D.back i x) (he : ∀ i x, E.send i x = E.back i x) :
    ∃ a : ℝ, 0 < a ∧ ∀ i x, E.send i x = a * D.send i x ∧ E.back i x = a * D.back i x := by
  obtain ⟨a, p, q, ha, h⟩ := h
  refine ⟨a, ha, fun i x => ?_⟩
  have eq := h i x
  rw [hd i x, he i x] at eq ⊢
  constructor <;> linarith

/-- Issue times acquire the thread offset. Both the landing of a write
and the view of a read acquire the register offset. Thus pending writes
and all comparisons between landings are preserved. -/
theorem Affine.full [Finite I] [Finite R] (h : Affine D E) : Full D E := by
  obtain ⟨a, p, q, ha, he⟩ := h
  intro C t v ht hv
  let u (i : C.Op) := a * t i + p (C.thread i)
  have mark (i : C.Op) : C.mark E u i = a * C.mark D t i + q (C.reg i) := by
    unfold Code.mark u
    rw [(he _ _).1, (he _ _).2]
    split <;> ring
  have compare (i j : C.Op) (hr : C.reg i = C.reg j) :
      C.mark D t i ≤ C.mark D t j ↔ C.mark E u i ≤ C.mark E u j := by
    rw [mark, mark, hr, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]
  refine ⟨u, ⟨?_, ?_⟩, ?_, fun i j _ _ => compare i j⟩
  · intro i j hi hj
    unfold u
    rw [hi]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (ht.ordered i j hi hj) ha) _
  · intro i j hi hj hr hn heq
    exact ht.distinct i j hi hj hr hn (le_antisymm ((compare i j hr).2 heq.le)
      ((compare j i hr.symm).2 heq.ge))
  · intro i hi
    apply ReadsValue.congr _ _ (hv i hi)
    · exact fun w hw => compare w i ((C.isWrite.mp hw).2)
    · exact fun w w' hw hw' _ _ =>
        (compare w w' ((C.isWrite.mp hw).2.trans (C.isWrite.mp hw').2.symm)).1

end PhysicalMemory.Fixed
