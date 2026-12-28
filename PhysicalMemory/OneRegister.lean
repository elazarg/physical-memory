module

public import PhysicalMemory.FixedProgram
import PhysicalMemory.PatternProgram

/-!
# One fixed register

Order each operation by the later of its mark and the last landing of
an earlier write in its thread. Forwarding then becomes an ordinary read
of the latest landing. Separate the resulting times far enough to realize
this order for any new delays, placing tied reads just after the write.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

namespace OneRegister

/-- Separate distinct keys enough for both the issue and mark offsets.
The scale exceeds every ratio that could reverse a strict comparison. -/
private theorem spread {A : Type} [Finite A] (k o z : A → ℝ) :
    ∃ f : ℝ → ℝ, ∀ i j, k i < k j →
      f (k i) + o i < f (k j) + o j ∧ f (k i) + z i < f (k j) + z j := by
  let ratio (p : A × A) :=
    max (o p.1 - o p.2) (z p.1 - z p.2) / (k p.2 - k p.1)
  obtain ⟨b, hb⟩ := (Set.finite_range ratio).bddAbove
  refine ⟨fun x => (b+1)*x, fun i j h => ?_⟩
  have bound : max (o i - o j) (z i - z j) / (k j - k i) < b + 1 :=
    lt_of_le_of_lt (hb (Set.mem_range_self (f := ratio) (i,j))) (lt_add_one _)
  obtain ⟨ho,hz⟩ := max_lt_iff.mp ((div_lt_iff₀ (sub_pos.mpr h)).mp bound)
  constructor <;> linarith only [ho,hz]

variable {I R : Type} [Finite I] [Finite R] {C : Code I R} {D : Table I R} {t : C.Op → ℝ}

private structure Keys (C : Code I R) (D : Table I R) (t k : C.Op → ℝ) : Prop where
  mark : ∀ i, C.mark D t i ≤ k i
  own : ∀ i w, C.write w = true → C.program.Before w i → C.mark D t w ≤ k i
  attained : ∀ i, k i = C.mark D t i ∨
    ∃ w, C.write w = true ∧ C.program.Before w i ∧ k i = C.mark D t w

private theorem keys (C : Code I R) (D : Table I R) (t : C.Op → ℝ) :
    ∃ k, Keys C D t k := by
  let S (i : C.Op) := {w | w = i ∨ C.write w = true ∧ C.program.Before w i}
  choose last mem greatest using fun i : C.Op =>
    Set.exists_max_image (S i) (C.mark D t) (Set.toFinite _) ⟨i,.inl rfl⟩
  refine ⟨fun i => C.mark D t (last i), fun i => greatest i i (.inl rfl),
    fun i w hw hb => greatest i w (.inr ⟨hw,hb⟩), fun i => ?_⟩
  rcases mem i with h | ⟨hw,hb⟩
  · exact .inl (congrArg (C.mark D t) h)
  · exact .inr ⟨last i,hw,hb,rfl⟩

variable [Subsingleton R] {k : C.Op → ℝ}

private theorem mark_before (ht : C.Valid D t) {i j : C.Op} (hb : C.program.Before i j)
    (h : C.write i = false ∨ C.write j = true) : C.mark D t i < C.mark D t j := by
  have th : C.thread i = C.thread j := hb.1
  have lt := ht.ordered i j th hb.2
  unfold Code.mark
  rw [th, Subsingleton.elim (C.reg i) (C.reg j)]
  cases hi : C.write i <;> cases hj : C.write j <;> simp [hi,hj] at h ⊢
  all_goals linarith only [lt, D.send_nonneg (C.thread j) (C.reg j),
    D.back_nonneg (C.thread j) (C.reg j)]

private theorem Keys.lt_write (hk : Keys C D t k) (ht : C.Valid D t)
    {i j : C.Op} (hb : C.program.Before i j) (hj : C.write j = true) :
    k i < C.mark D t j := by
  rcases hk.attained i with h | ⟨w,_,hw,h⟩
  · exact h.trans_lt (mark_before ht hb (.inr hj))
  · exact h.trans_lt (mark_before ht ⟨hw.1.trans hb.1, hw.2.trans hb.2⟩ (.inr hj))

private theorem Keys.write (hk : Keys C D t k) (ht : C.Valid D t)
    {w : C.Op} (hw : C.write w = true) : k w = C.mark D t w := by
  rcases hk.attained w with h | ⟨i,_,hb,h⟩
  · exact h
  · exact le_antisymm (h.le.trans ((hk.mark i).trans (hk.lt_write ht hb hw).le)) (hk.mark w)

private theorem Keys.monotone (hk : Keys C D t k) (ht : C.Valid D t)
    {i j : C.Op} (hb : C.program.Before i j) : k i ≤ k j := by
  rcases hk.attained i with h | ⟨w,hw,hw',h⟩
  · cases hi : C.write i with
    | true => exact h.le.trans (hk.own j i hi hb)
    | false => exact h.le.trans ((mark_before ht hb (.inl hi)).le.trans (hk.mark j))
  · exact h.le.trans (hk.own j w hw ⟨hw'.1.trans hb.1, hw'.2.trans hb.2⟩)

/-- Keep write marks at the rescaled keys. A small increasing offset at
reads resolves ties in thread order, including ties with a write. -/
private theorem Keys.schedule (hk : Keys C D t k) (ht : C.Valid D t) (E : Table I R) :
    ∃ u, C.Valid E u ∧ ∀ w i, C.write w = true →
      (C.mark E u w ≤ C.mark E u i ↔ C.mark D t w ≤ k i) := by
  obtain ⟨g, hg, pos⟩ := exists_strictMono_between (A := C.Op) (one_pos : (0 : ℝ) < 1)
  let z (i : C.Op) := if C.write i then 0 else g i
  let o (i : C.Op) := if C.write i then -E.send (C.thread i) (C.reg i)
    else g i + E.back (C.thread i) (C.reg i)
  obtain ⟨f, gap⟩ := spread k o z
  let u (i : C.Op) := f (k i) + o i
  have mark (i) : C.mark E u i = f (k i) + z i := by
    cases hi : C.write i <;> simp [Code.mark, u, o, z, hi, add_assoc]
  have cmp (w i : C.Op) (hw : C.write w = true) :
      C.mark E u w ≤ C.mark E u i ↔ C.mark D t w ≤ k i := by
    rw [mark, mark, ← hk.write ht hw]
    rcases lt_trichotomy (k w) (k i) with h | h | h
    · exact iff_of_true (gap w i h).2.le h.le
    · rw [h, add_le_add_iff_left]
      cases hi : C.write i <;> simp [z, hw, hi, (pos i).1.le]
    · exact iff_of_false (gap i w h).2.not_ge h.not_ge
  refine ⟨u, ⟨?_, ?_⟩, cmp⟩
  · intro i j th lt
    have hb : C.program.Before i j := ⟨th,lt⟩
    rcases (hk.monotone ht hb).eq_or_lt with h | h
    · have hj : C.write j = false := by
        cases hw : C.write j
        · rfl
        exfalso
        exact (hk.lt_write ht hb hw).not_ge ((hk.mark j).trans h.ge)
      unfold u
      rw [h, add_lt_add_iff_left]
      cases hi : C.write i
      · simpa [o, hi, hj, th, Subsingleton.elim (C.reg i) (C.reg j)] using hg lt
      · simp only [o, hi, hj, ↓reduceIte, Bool.false_eq_true]
        linarith only [(pos j).1, E.send_nonneg (C.thread i) (C.reg i),
          E.back_nonneg (C.thread j) (C.reg j)]
    · exact (gap i j h).1
  · intro i j wi wj eq ne h
    apply ht.distinct i j wi wj eq ne
    exact le_antisymm (((cmp i j wi).mp h.le).trans (hk.write ht wj).le)
      (((cmp j i wj).mp h.ge).trans (hk.write ht wi).le)

end OneRegister


open OneRegister in
/-- With at most one register the delays are unobservable, even when the
entire landing order must be preserved and write tags can repeat. -/
theorem one_register_full {I R : Type} [Finite I] [Finite R] [Subsingleton R]
    (D E : Table I R) : Full D E := by
  intro C t v ht hv
  obtain ⟨k,hk⟩ := keys C D t
  obtain ⟨u,hu,cmp⟩ := hk.schedule ht E
  have land : C.SameLandings D E t u := by
    intro i j wi wj _
    rw [cmp i j wi, hk.write ht wj]
  refine ⟨u,hu,?_,land⟩
  intro r hr
  rcases hv r hr with ⟨w,hw,hb,hn,last⟩ | ⟨seen,_⟩
  · -- Forwarding. The chosen local write attains the key of the read.
    have wr := (C.write_iff.mp hw).1
    have own : ∀ i, C.program.IsWrite i (C.reg r) → C.program.Before i r →
        C.mark E u i ≤ C.mark E u r := by
      intro i hi hi'
      exact (cmp i r (C.isWrite.mp hi).1).mpr (hk.own r i (C.isWrite.mp hi).1 hi')
    have bound : k r ≤ C.mark D t w := by
      rcases hk.attained r with h | ⟨i,wi,bi,h⟩
      · exact h.le.trans (le_of_not_ge hn)
      rw [h]
      by_cases hi : C.mark D t i ≤ C.mark D t r
      · exact hi.trans (le_of_not_ge hn)
      rcases (last i (C.isWrite.mpr ⟨wi,Subsingleton.elim _ _⟩) bi hi).eq_or_lt with eq | lt
      · exact (congrArg (C.mark D t) eq).le
      · exact (mark_before ht ⟨bi.1.trans hb.1.symm, lt⟩ (.inr wr)).le
    refine .inr ⟨own, .inl ⟨w,hw,own w ⟨_,hw⟩ hb,fun i hi hi' => ?_⟩⟩
    have wi := (C.isWrite.mp hi).1
    exact (land i w wi wr (Subsingleton.elim _ _)).mp (((cmp i r wi).mp hi').trans bound)
  · -- No pending local writes. The original view already equals the key.
    have kr : k r = C.mark D t r := by
      rcases hk.attained r with h | ⟨i,wi,bi,h⟩
      · exact h
      exact le_antisymm
        (h.le.trans (seen i (C.isWrite.mpr ⟨wi,Subsingleton.elim _ _⟩) bi)) (hk.mark r)
    refine ReadsValue.congr ?_ ?_ (hv r hr)
    · intro w hw
      rw [cmp w r (C.isWrite.mp hw).1, kr]
    · intro i j hi hj _ _
      exact (land i j (C.isWrite.mp hi).1 (C.isWrite.mp hj).1 (Subsingleton.elim _ _)).mp

end PhysicalMemory.Fixed
