module

public import PhysicalMemory.FourPoint

/-!
# Comparing multiples of two round trips

The shared-thread case of Theorem 2 in `notes/COMPLETE.md` and the
last-value version in `notes/ORDERS.md`. Number A's visits chronologically
from 0 to p + q − 1. Each visit has an incoming operation and an outgoing
one. Departures 0 through p − 1 send messages via B, returning q places
later. The remaining departures use links via C, returning p places
earlier. Thus the destination visits are a cyclic shift by q. This also
works when p and q have a common factor.
-/

@[expose] public section

namespace PhysicalMemory.DistanceRatio

open Action

/-- Two cells per round trip. A message cell has a single write, a
link cell has two. The boolean is true on the return leg. -/
abbrev Cell (p q : ℕ) := (Fin p ⊕ Fin q) × Bool

abbrev message {p q : ℕ} (i : Fin p) (k : Bool) : Cell p q := (.inl i, k)
abbrev link {p q : ℕ} (j : Fin q) (k : Bool) : Cell p q := (.inr j, k)

/-- Only the version observing reads alone needs the last reads. -/
abbrev tailSize (q : ℕ) (reads : Bool) := if reads then q else 0

def index {q : ℕ} {reads : Bool} (i : Fin (tailSize q reads)) : Fin q :=
  i.castLE (by cases reads <;> simp [tailSize])

abbrev Visits (n : ℕ) := Fin n ×ₗ Bool
abbrev Ops (p q : ℕ) (reads : Bool) :=
  Visits (p+q) ⊕ₗ Visits p ⊕ₗ Visits q ⊕ₗ Visits (tailSize q reads)

variable {p q : ℕ} {reads : Bool}

abbrev viaB (q : ℕ) (i : Fin p) : Fin (p+q) := Fin.cast (Nat.add_comm q p) (Fin.natAdd q i)
abbrev viaC (p : ℕ) (j : Fin q) : Fin (p+q) := Fin.cast (Nat.add_comm q p) (Fin.castAdd p j)

def incoming (i : Fin (p+q)) : Action (Cell p q) :=
  Fin.addCases (motive := fun _ => Action (Cell p q))
    (fun j => write (link j true) 1) (fun j => read (message j true)) (Fin.cast (Nat.add_comm p q) i)

def outgoing (i : Fin (p+q)) : Action (Cell p q) :=
  Fin.addCases (motive := fun _ => Action (Cell p q))
    (fun j => write (message j false) 1) (fun j => write (link j false) 0) i

/-- A, B, C have thread numbers 0, 1, 2. In the optional last block,
A and C each read back the cells on which they wrote 0. -/
abbrev program (p q : ℕ) (reads : Bool) : Program where
  Thread := Fin 3
  Reg := Cell p q
  Op := Ops p q reads
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread o := Sum.elim (fun _ => 0) (fun u =>
    Sum.elim (fun _ => 1) (fun v =>
      Sum.elim (fun _ => 2) (fun w => if (ofLex w).2 then 2 else 0) (ofLex v)) (ofLex u)) (ofLex o)
  act o := Sum.elim
    (fun a => if (ofLex a).2 then outgoing (ofLex a).1 else incoming (ofLex a).1) (fun u =>
    Sum.elim (fun b => if (ofLex b).2 then write (message (ofLex b).1 true) 1
      else read (message (ofLex b).1 false)) (fun v =>
    Sum.elim (fun c => if (ofLex c).2 then write (link (ofLex c).1 true) 0
      else write (link (ofLex c).1 false) 1)
      (fun w => read (link (index (ofLex w).1) (ofLex w).2)) (ofLex v)) (ofLex u)) (ofLex o)

theorem card (p q : ℕ) (reads : Bool) :
    Nat.card (program p q reads).Op = 4*p + (if reads then 6 else 4)*q := by
  change Nat.card ((Fin (p+q) × Bool) ⊕ (Fin p × Bool) ⊕ (Fin q × Bool) ⊕
    (Fin (tailSize q reads) × Bool)) = _
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, hb]
  cases reads <;> simp [tailSize] <;> omega

abbrev opA (i : Fin (p+q)) (k : Bool) : Ops p q reads := toLex (.inl (toLex (i,k)))
abbrev opB (i : Fin p) (k : Bool) : Ops p q reads := toLex (.inr (toLex (.inl (toLex (i,k)))))
abbrev opC (j : Fin q) (k : Bool) : Ops p q reads := toLex (.inr (toLex (.inr (toLex (.inl (toLex (j,k)))))))
abbrev lastRead (j : Fin (tailSize q reads)) (k : Bool) : Ops p q reads :=
  toLex (.inr (toLex (.inr (toLex (.inr (toLex (j,k)))))))

theorem beforeA (i : Fin (p+q)) : (program p q reads).Before (opA i false) (opA i true) :=
  ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.right i (by decide))⟩

theorem beforeB (i : Fin p) : (program p q reads).Before (opB i false) (opB i true) :=
  ⟨rfl, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.right i (by decide)))⟩

theorem beforeC (j : Fin q) : (program p q reads).Before (opC j false) (opC j true) :=
  ⟨rfl, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr
    (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.right j (by decide))))⟩

theorem sendB (i : Fin p) : (program p q reads).act (opA (Fin.castAdd q i) true) =
    write (message i false) 1 := by
  change outgoing _ = _
  exact Fin.addCases_left i

theorem fromB (i : Fin p) : (program p q reads).act (opA (viaB q i) false) =
    read (message i true) := by
  change incoming _ = _
  exact Fin.addCases_right i

theorem sendC (j : Fin q) : (program p q reads).act (opA (Fin.natAdd p j) true) =
    write (link j false) 0 := by
  change outgoing _ = _
  exact Fin.addCases_right j

theorem fromC (j : Fin q) : (program p q reads).act (opA (viaC p j) false) =
    write (link j true) 1 := by
  change incoming _ = _
  exact Fin.addCases_left j

theorem operations {P : Ops p q reads → Prop}
    (a : ∀ i k, P (opA i k)) (b : ∀ i k, P (opB i k)) (c : ∀ i k, P (opC i k))
    (z : ∀ i k, P (lastRead i k)) (o : Ops p q reads) : P o := by
  obtain ⟨u|v, rfl⟩ := toLex.surjective o
  · exact a (ofLex u).1 (ofLex u).2
  obtain ⟨u|v, rfl⟩ := toLex.surjective v
  · exact b (ofLex u).1 (ofLex u).2
  obtain ⟨u|v, rfl⟩ := toLex.surjective v
  · exact c (ofLex u).1 (ofLex u).2
  exact z (ofLex v).1 (ofLex v).2

theorem allReads {P : Ops p q reads → Cell p q → Prop}
    (ab : ∀ i : Fin p, P (opB i false) (message i false))
    (ba : ∀ i : Fin p, P (opA (viaB q i) false) (message i true))
    (last : ∀ i k, P (lastRead i k) (link (index i) k))
    (o r) (hr : (program p q reads).act o = read r) : P o r := by
  revert o
  apply operations
  · rintro i (_|_) hr
    · have h : ∀ j : Fin (q+p), (program p q reads).act (opA (Fin.cast (Nat.add_comm q p) j) false) =
          read r → P (opA (Fin.cast (Nat.add_comm q p) j) false) r := by
        apply Fin.addCases
        · intro j hj; rw [fromC] at hj; cases hj
        · intro j hj; rw [fromB] at hj; cases hj; exact ba j
      exact h (Fin.cast (Nat.add_comm p q) i) hr
    · revert i
      apply Fin.addCases
      · intro i hi; rw [sendB] at hi; cases hi
      · intro i hi; rw [sendC] at hi; cases hi
  · rintro i (_|_) hr <;> cases hr
    exact ab i
  · rintro j (_|_) hr <;> cases hr
  · intro i k hr; cases hr; exact last i k

private def writers : Cell p q → Ops p q reads → Prop
  | (.inl i, false), o => o = opA (Fin.castAdd q i) true
  | (.inl i, true), o => o = opB i true
  | (.inr j, false), o => o = opA (Fin.natAdd p j) true ∨ o = opC j false
  | (.inr j, true), o => o = opC j true ∨ o = opA (viaC p j) false

private theorem only (o r) (h : (program p q reads).IsWrite o r) : writers r o := by
  obtain ⟨v,h⟩ := h
  revert o
  apply operations
  · rintro i (_|_) hi
    · have aux : ∀ j : Fin (q+p), (program p q reads).act (opA (Fin.cast (Nat.add_comm q p) j) false) =
          write r v → writers r (opA (reads := reads) (Fin.cast (Nat.add_comm q p) j) false) := by
        apply Fin.addCases
        · intro j hj; rw [fromC] at hj; cases hj; exact .inr rfl
        · intro j hj; rw [fromB] at hj; cases hj
      exact aux (Fin.cast (Nat.add_comm p q) i) hi
    · revert i
      apply Fin.addCases
      · intro i hi; rw [sendB] at hi; cases hi; rfl
      · intro i hi; rw [sendC] at hi; cases hi; exact .inl rfl
  · rintro i (_|_) hi <;> cases hi
    rfl
  · rintro j (_|_) hj <;> cases hj
    · exact .inr rfl
    · exact .inl rfl
  · intro i k hi; cases hi

theorem writesAB (i : Fin p) : ∀ w, (program p q reads).IsWrite w (message i false) →
    w = opA (Fin.castAdd q i) true := fun w hw => only w _ hw

theorem writesBA (i : Fin p) : ∀ w, (program p q reads).IsWrite w (message i true) →
    w = opB i true := fun w hw => only w _ hw

theorem pairAC (j : Fin q) :
    WritePair (program p q reads) (link j false) (opA (Fin.natAdd p j) true) (opC j false) 0 1 :=
  ⟨sendC j, rfl, fun w hw => only w _ hw, by decide⟩

theorem pairCA (j : Fin q) :
    WritePair (program p q reads) (link j true) (opC j true) (opA (viaC p j) false) 0 1 :=
  ⟨rfl, fromC j, fun w hw => only w _ hw, by decide⟩

end PhysicalMemory.DistanceRatio
