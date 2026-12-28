module

public import PhysicalMemory.DisjointRatioProgram
public import PhysicalMemory.DisjointRatioSum

/-!
# What the comparison of disjoint pairs forces

A visit starts with an incoming operation and ends with an outgoing one.
Program order makes the time bounds strict even when a read sees its
message at the first possible moment. No register position is fixed.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

variable {X : Type} [Nonempty X] {D : Delays X}

section

variable {P : Program} {r : P.Reg} {u w i j : P.Op} {E : Execution P D.world}

private theorem message_step (hr : E.Returns r i 1) (hw : ∀ v, P.IsWrite v r → v = w)
    (hb : P.Before u w) (hn : ¬ P.Before w i) :
    E.issue u + D (E.line (P.thread u)) (E.line (P.thread i)) < E.issue i := by
  have hk := (E.known_iff _ _ _).1 (hr.remote one_ne_zero (fun v h => hw v ⟨_,h⟩) hn).1
  unfold Execution.landing at hk
  rw [hb.1]
  have ht : E.issue u < E.issue w := E.time_lt _ _ hb
  linarith only [ht, hk, D.triangle (E.line (P.thread w)) (E.regLine r) (E.line (P.thread i))]

private theorem link_step (hr : E.Returns r j 1) (hw : WritePair P r w i 0 1)
    (hb : P.Before u w) (hj : P.Before w j) (hn : ¬ P.Before i j) :
    E.issue u < E.issue i + D (E.line (P.thread i)) (E.line (P.thread u)) := by
  have unique : ∀ v, P.act v = .write r 1 → v = i := by
    intro v hv
    rcases hw.only v ⟨1,hv⟩ with rfl | h
    · exact False.elim (zero_ne_one (Action.write.inj (hw.first.symm.trans hv)).2)
    · exact h
  have h := (hr.remote one_ne_zero unique hn).2 _ ⟨0,hw.first⟩ hj
  unfold Execution.landing at h
  rw [hb.1]
  have ht : E.issue u < E.issue w := E.time_lt _ _ hb
  linarith only [ht, h, D.triangle (E.line (P.thread i)) (E.line (P.thread w)) (E.regLine r)]

end

variable {p q : ℕ} {E : Execution (program p q) D.world}

private theorem beforeA (i : Fin (p+1)) : (program p q).Before (opA i false) (opA i true) :=
  ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr
    (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.right i (by decide))))⟩

private theorem beforeB (i : Fin p) : (program p q).Before (opB i false) (opB i true) :=
  ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr
    (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.right i (by decide))))⟩

private theorem beforeC (j : Fin (q+1)) : (program p q).Before (opC j false) (opC j true) :=
  ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr
    (Sum.Lex.inl_lt_inl_iff.mpr (Prod.Lex.right j (by decide))))⟩

private theorem beforeF (j : Fin q) : (program p q).Before (opF j false) (opF j true) :=
  ⟨rfl, Sum.Lex.inl_lt_inl_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr
    (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.right j (by decide))))⟩

/-- The outward message and return link use the same directed A-to-C
delay. It cancels when the bounds are added. -/
theorem necessary (hr : E.Produces (fun _ => 1)) :
    let A := E.line 0
    let B := E.line 1
    let C := E.line 2
    let F := E.line 3
    (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D C F + D F C) := by
  apply balance (fun i => E.issue (opA i false)) (fun j => E.issue (opC j false)) _ _
    (D (E.line 0) (E.line 2))
  · intro i
    have ab := message_step (hr (opB i false) (message i false) rfl) (writesAB i)
      (beforeA i.castSucc) (by intro h; cases h.1)
    have ba := message_step (hr (opA i.succ false) _ (fromB i)) (writesBA i)
      (beforeB i) (by intro h; cases h.1)
    rw [← add_assoc]
    exact (add_lt_add_left ab _).trans ba
  · intro j
    have cf := link_step (hr (lastC j.castSucc) _ (readCF j)) (pairCF j)
      (beforeC j.succ) ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩ (by intro h; cases h.1)
    have fc := link_step (hr (lastF j) (link j true) rfl) (pairFC j)
      (beforeF j) ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩ (by intro h; cases h.1)
    rw [sub_lt_iff_lt_add, ← add_assoc]
    exact cf.trans (add_lt_add_left fc _)
  · exact message_step (hr (opC (Fin.last q) false) _ fromA) writesAC
      (beforeA (Fin.last p)) (by intro h; cases h.1)
  · exact link_step (hr (lastC (Fin.last q)) _ readCA) pairCA
      (beforeC 0) ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩ (by intro h; cases h.1)

end PhysicalMemory.DisjointRatio
