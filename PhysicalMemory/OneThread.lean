module

public import PhysicalMemory.FixedRead

/-!
# Fixed tables with one thread

Every read returns the last earlier write to its register, forwarding it
when it is still pending. The issue schedule therefore works for every
choice of delays, including zero delays.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} [Finite I] [Finite R] [Subsingleton I]

/-- With at most one thread, changing the table preserves read values and
the full write order at each register, even with repeated write values. -/
theorem one_thread (D E : Table I R) : Full D E := by
  intro C t v ht hv
  have mono : StrictMono t := fun i j hij => ht.ordered i j (Subsingleton.elim _ _) hij
  have land (A : Table I R) (i j : C.Op) (wi : C.write i = true) (wj : C.write j = true)
      (reg : C.reg i = C.reg j) : C.mark A t i ≤ C.mark A t j ↔ i ≤ j := by
    simp only [Code.mark, wi, wj, ite_true, reg, Subsingleton.elim (C.thread i) (C.thread j),
      add_le_add_iff_right, mono.le_iff_le]
  refine ⟨t, ⟨ht.ordered, ?_⟩, ?_, fun i j wi wj reg =>
    (land D i j wi wj reg).trans (land E i j wi wj reg).symm⟩
  · intro i j wi wj reg hne he
    exact hne (le_antisymm ((land E i j wi wj reg).mp he.le)
      ((land E j i wj wi reg.symm).mp he.ge))
  intro i hi
  let W (w : C.Op) := C.program.IsWrite w (C.reg i)
  have prior (A : Table I R) (w : C.Op) (hw : W w) (hk : C.mark A t w ≤ C.mark A t i) :
      C.program.Before w i := by
    have ww := (C.isWrite.mp hw).1
    have ne : w ≠ i := by rintro rfl; simp [ww] at hi
    have le : t w ≤ t i := by
      simp only [Code.mark, ww, hi, ite_true, Bool.false_eq_true, ite_false] at hk
      linarith [A.send_nonneg (C.thread w) (C.reg w), A.back_nonneg (C.thread i) (C.reg i)]
    exact ⟨Subsingleton.elim (C.thread w) (C.thread i), lt_of_le_of_ne (mono.le_iff_le.mp le) ne⟩
  have common : ∃ a, ∀ A : Table I R, C.Returns A t i a := by
    by_cases earlier : ∃ w, W w ∧ C.program.Before w i
    · obtain ⟨w, ⟨hw, hb⟩, hm⟩ := Set.exists_max_image
        {w | W w ∧ C.program.Before w i} id (Set.toFinite _) earlier
      have last (A : Table I R) (u : C.Op) (hu : W u) (bu : C.program.Before u i) :
          C.mark A t u ≤ C.mark A t w := by
        obtain ⟨wu, ru⟩ := C.isWrite.mp hu
        obtain ⟨ww, rw⟩ := C.isWrite.mp hw
        exact (land A u w wu ww (ru.trans rw.symm)).mpr (hm u ⟨hu, bu⟩)
      obtain ⟨a, ha⟩ := hw
      refine ⟨a, fun A => ?_⟩
      by_cases known : C.mark A t w ≤ C.mark A t i
      · exact .inr ⟨fun u hu bu => (last A u hu bu).trans known,
          .inl ⟨w, ha, known, fun u hu ku => last A u hu (prior A u hu ku)⟩⟩
      · exact .inl ⟨w, ha, hb, known, fun u hu bu _ => hm u ⟨hu, bu⟩⟩
    · exact ⟨0, fun A => .inr ⟨fun u hu bu => False.elim (earlier ⟨u, hu, bu⟩),
        .inr ⟨rfl, fun u hu ku => earlier ⟨u, hu, prior A u hu ku⟩⟩⟩⟩
  obtain ⟨a, ha⟩ := common
  rw [(C.existsUnique_returns ht i).unique (hv i hi) (ha D)]
  exact ha E

end PhysicalMemory.Fixed
