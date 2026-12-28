module

public import PhysicalMemory.DistanceRatioProgram

/-!
# Comparing two round trips with no shared thread

The disjoint-pairs case of Theorem 2 in `notes/COMPLETE.md`. A and B
exchange p pairs of messages. C and F use q pairs of links in reverse
chronological order. An extra message A → C and an extra link C → A
join these walks. Each link is verified by a read at its first writer.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

open Action
open DistanceRatio (Visits)

abbrev Cell (p q : ℕ) := (Fin p ⊕ Fin q ⊕ Unit) × Bool
abbrev Ops (p q : ℕ) :=
  ((Visits (p+1) ⊕ₗ Visits p) ⊕ₗ (Visits (q+1) ⊕ₗ Visits q)) ⊕ₗ (Fin (q+1) ⊕ₗ Fin q)

variable {p q : ℕ}

abbrev message (i : Fin p) (k : Bool) : Cell p q := (.inl i, k)
abbrev link (j : Fin q) (k : Bool) : Cell p q := (.inr (.inl j), k)
abbrev bridge (k : Bool) : Cell p q := (.inr (.inr ()), k)

abbrev opA (i : Fin (p+1)) (k : Bool) : Ops p q := toLex (.inl (toLex (.inl (toLex (.inl (toLex (i,k)))))))
abbrev opB (i : Fin p) (k : Bool) : Ops p q := toLex (.inl (toLex (.inl (toLex (.inr (toLex (i,k)))))))
abbrev opC (j : Fin (q+1)) (k : Bool) : Ops p q := toLex (.inl (toLex (.inr (toLex (.inl (toLex (j,k)))))))
abbrev opF (j : Fin q) (k : Bool) : Ops p q := toLex (.inl (toLex (.inr (toLex (.inr (toLex (j,k)))))))
abbrev lastC (j : Fin (q+1)) : Ops p q := toLex (.inr (toLex (.inl j)))
abbrev lastF (j : Fin q) : Ops p q := toLex (.inr (toLex (.inr j)))

def blocks {α : Type} (a : Fin (p+1) → Bool → α) (b : Fin p → Bool → α)
    (c : Fin (q+1) → Bool → α) (f : Fin q → Bool → α)
    (u : Fin (q+1) → α) (v : Fin q → α) (o : Ops p q) : α :=
  Sum.elim (fun m => Sum.elim
    (fun n => Sum.elim (fun i => a (ofLex i).1 (ofLex i).2)
      (fun i => b (ofLex i).1 (ofLex i).2) (ofLex n))
    (fun n => Sum.elim (fun j => c (ofLex j).1 (ofLex j).2)
      (fun j => f (ofLex j).1 (ofLex j).2) (ofLex n)) (ofLex m))
    (fun n => Sum.elim u v (ofLex n)) (ofLex o)

/-- In each visit false denotes the incoming operation and true the
outgoing operation. The final two blocks are the reads on C and F. -/
abbrev program (p q : ℕ) : Program where
  Thread := Fin 4
  Reg := Cell p q
  Op := Ops p q
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := blocks (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 3) (fun _ => 2) (fun _ => 3)
  act := blocks
    (fun i k => if k then
      Fin.lastCases (motive := fun _ => Action (Cell p q))
        (write (bridge false) 1) (fun j => write (message j false) 1) i
      else Fin.cases (motive := fun _ => Action (Cell p q))
        (write (bridge true) 1) (fun j => read (message j true)) i)
    (fun i k => if k then write (message i true) 1 else read (message i false))
    (fun i k => if k then
      Fin.cases (motive := fun _ => Action (Cell p q))
        (write (bridge true) 0) (fun j => write (link j false) 0) i
      else Fin.lastCases (motive := fun _ => Action (Cell p q))
        (read (bridge false)) (fun j => write (link j true) 1) i)
    (fun j k => if k then write (link j true) 0 else write (link j false) 1)
    (Fin.lastCases (motive := fun _ => Action (Cell p q))
      (read (bridge true)) (fun j => read (link j false)))
    (fun j => read (link j true))

theorem card (p q : ℕ) : Nat.card (program p q).Op = 4*p + 6*q + 5 := by
  change Nat.card ((((Fin (p+1) × Bool) ⊕ (Fin p × Bool)) ⊕ ((Fin (q+1) × Bool) ⊕
    (Fin q × Bool))) ⊕ (Fin (q+1) ⊕ Fin q)) = _
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, hb]
  omega

theorem operations {P : Ops p q → Prop}
    (a : ∀ i k, P (opA i k)) (b : ∀ i k, P (opB i k)) (c : ∀ i k, P (opC i k))
    (f : ∀ i k, P (opF i k)) (u : ∀ j, P (lastC j)) (v : ∀ j, P (lastF j))
    (o : Ops p q) : P o := by
  obtain ⟨x|y, rfl⟩ := toLex.surjective o
  · obtain ⟨x|y, rfl⟩ := toLex.surjective x
    · obtain ⟨i|i, rfl⟩ := toLex.surjective x
      · exact a (ofLex i).1 (ofLex i).2
      · exact b (ofLex i).1 (ofLex i).2
    · obtain ⟨i|i, rfl⟩ := toLex.surjective y
      · exact c (ofLex i).1 (ofLex i).2
      · exact f (ofLex i).1 (ofLex i).2
  · obtain ⟨i|i, rfl⟩ := toLex.surjective y
    · exact u i
    · exact v i

theorem sendB (i : Fin p) : (program p q).act (opA i.castSucc true) =
    write (message i false) 1 := by simp [program, blocks, opA]

theorem fromB (i : Fin p) : (program p q).act (opA i.succ false) =
    read (message i true) := by simp [program, blocks, opA]

theorem sendF (j : Fin q) : (program p q).act (opC j.succ true) =
    write (link j false) 0 := by simp [program, blocks, opC]

theorem fromF (j : Fin q) : (program p q).act (opC j.castSucc false) =
    write (link j true) 1 := by simp [program, blocks, opC]

theorem sendC : (program p q).act (opA (Fin.last p) true) = write (bridge false) 1 := by simp [program, blocks, opA]

theorem fromA : (program p q).act (opC (Fin.last q) false) = read (bridge false) := by simp [program, blocks, opC]

theorem readCF (j : Fin q) : (program p q).act (lastC j.castSucc) = read (link j false) :=
  by simp [program, blocks, lastC]

theorem readCA : (program p q).act (lastC (Fin.last q)) = read (bridge true) := by simp [program, blocks, lastC]

private theorem actions {P : Ops p q → Action (Cell p q) → Prop}
    (ain : P (opA 0 false) (write (bridge true) 1))
    (ba : ∀ i : Fin p, P (opA i.succ false) (read (message i true)))
    (aout : P (opA (Fin.last p) true) (write (bridge false) 1))
    (ab : ∀ i : Fin p, P (opA i.castSucc true) (write (message i false) 1))
    (bin : ∀ i, P (opB i false) (read (message i false)))
    (bout : ∀ i, P (opB i true) (write (message i true) 1))
    (cin : P (opC (Fin.last q) false) (read (bridge false)))
    (fc : ∀ j : Fin q, P (opC j.castSucc false) (write (link j true) 1))
    (cout : P (opC 0 true) (write (bridge true) 0))
    (cf : ∀ j : Fin q, P (opC j.succ true) (write (link j false) 0))
    (fin : ∀ j, P (opF j false) (write (link j false) 1))
    (fout : ∀ j, P (opF j true) (write (link j true) 0))
    (ca : P (lastC (Fin.last q)) (read (bridge true)))
    (rc : ∀ j : Fin q, P (lastC j.castSucc) (read (link j false)))
    (rf : ∀ j, P (lastF j) (read (link j true)))
    (o) : P o ((program p q).act o) := by
  revert o
  apply operations
  · rintro i (_|_) <;> revert i
    · refine Fin.cases ain ?_
      intro i; rw [fromB]; exact ba i
    · apply Fin.lastCases
      · rw [sendC]; exact aout
      · intro i; rw [sendB]; exact ab i
  · rintro i (_|_)
    exacts [bin i, bout i]
  · rintro j (_|_) <;> revert j
    · apply Fin.lastCases
      · rw [fromA]; exact cin
      · intro j; rw [fromF]; exact fc j
    · refine Fin.cases cout ?_
      intro j; rw [sendF]; exact cf j
  · rintro j (_|_)
    exacts [fin j, fout j]
  · apply Fin.lastCases
    · rw [readCA]; exact ca
    · intro j; rw [readCF]; exact rc j
  · exact rf

private def writers : Cell p q → Ops p q → Prop
  | (.inl i, false), o => o = opA i.castSucc true
  | (.inl i, true), o => o = opB i true
  | (.inr (.inl j), false), o => o = opC j.succ true ∨ o = opF j false
  | (.inr (.inl j), true), o => o = opF j true ∨ o = opC j.castSucc false
  | (.inr (.inr _), false), o => o = opA (Fin.last p) true
  | (.inr (.inr _), true), o => o = opC 0 true ∨ o = opA 0 false

private theorem only (o r) (h : (program p q).IsWrite o r) : writers r o := by
  obtain ⟨v,h⟩ := h
  refine actions (P := fun o x => x = write r v → writers r o)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o h
  all_goals
    intro i
    first | intro h; cases h | cases i
  all_goals first | rfl | exact Or.inl rfl | exact Or.inr rfl

theorem writesAB (i : Fin p) : ∀ w, (program p q).IsWrite w (message i false) →
    w = opA i.castSucc true := fun w hw => only w _ hw

theorem writesBA (i : Fin p) : ∀ w, (program p q).IsWrite w (message i true) →
    w = opB i true := fun w hw => only w _ hw

theorem writesAC : ∀ w, (program p q).IsWrite w (bridge false) →
    w = opA (Fin.last p) true := fun w hw => only w _ hw

theorem pairCF (j : Fin q) :
    WritePair (program p q) (link j false) (opC j.succ true) (opF j false) 0 1 :=
  ⟨sendF j, rfl, fun w hw => only w _ hw, by decide⟩

theorem pairFC (j : Fin q) :
    WritePair (program p q) (link j true) (opF j true) (opC j.castSucc false) 0 1 :=
  ⟨rfl, fromF j, fun w hw => only w _ hw, by decide⟩

theorem pairCA :
    WritePair (program p q) (bridge true) (opC 0 true) (opA 0 false) 0 1 :=
  ⟨rfl, rfl, fun w hw => only w _ hw, by decide⟩

theorem allReads {P : Ops p q → Cell p q → Prop}
    (ab : ∀ i, P (opB i false) (message i false))
    (ba : ∀ i : Fin p, P (opA i.succ false) (message i true))
    (ac : P (opC (Fin.last q) false) (bridge false))
    (cf : ∀ j : Fin q, P (lastC j.castSucc) (link j false))
    (fc : ∀ j, P (lastF j) (link j true))
    (ca : P (lastC (Fin.last q)) (bridge true))
    (o r) (hr : (program p q).act o = read r) : P o r := by
  refine actions (P := fun o x => x = read r → P o r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o hr
  all_goals
    intro i
    first | intro h; cases h | cases i
  exacts [ba i, ab i, ac, ca, cf i, fc i]

end PhysicalMemory.DisjointRatio
