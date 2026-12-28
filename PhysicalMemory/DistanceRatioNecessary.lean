module

public import PhysicalMemory.DistanceRatioProgram
public import PhysicalMemory.DistanceRatioSum

/-!
# What the rational comparison forces

Both tests imply the same two bounds on the times of visits to A.
For links the first writer can either read back 1 or rely on a final
value of 1. No placement hypothesis is used for the registers.
-/

@[expose] public section

namespace PhysicalMemory.DistanceRatio

open Action

variable {X : Type} [Nonempty X] {D : Delays X}

section

variable {P : Program} {r : P.Reg} {u w i : P.Op} {E : Execution P D.world}

private theorem unique_one (hw : WritePair P r u w 0 1) :
    ∀ j, P.act j = write r 1 → j = w := by
  intro j hj
  rcases hw.only j ⟨1,hj⟩ with rfl | h
  · exact False.elim (zero_ne_one (Action.write.inj (hw.first.symm.trans hj)).2)
  · exact h

private theorem final_order (hw : WritePair P r u w 0 1) (hf : E.Final r 1) :
    E.landing r u ≤ E.landing r w := by
  obtain ⟨j, hj, _, hm⟩ := hf.resolve_right (fun h => one_ne_zero h.1)
  obtain rfl := unique_one hw j hj
  exact (E.land_le _ _ _).1 (hm u ⟨0,hw.first⟩)

private theorem read_order (hw : WritePair P r u w 0 1) (hr : E.Returns r i 1)
    (hb : P.Before u i) (hn : ¬ P.Before w i) : E.landing r u ≤ E.landing r w :=
  (hr.remote one_ne_zero (unique_one hw) hn).2 _ ⟨0,hw.first⟩ hb

private theorem message_delay (hr : E.Returns r i 1) (hw : ∀ j, P.IsWrite j r → j = w)
    (hn : ¬ P.Before w i) :
    E.issue w + D (E.line (P.thread w)) (E.line (P.thread i)) ≤ E.issue i := by
  have hk := (E.known_iff _ _ _).1 (hr.remote one_ne_zero (fun j h => hw j ⟨_,h⟩) hn).1
  unfold Execution.landing at hk
  linarith only [hk, D.triangle (E.line (P.thread w)) (E.regLine r) (E.line (P.thread i))]

private theorem link_delay (h : E.landing r u ≤ E.landing r w) :
    E.issue u ≤ E.issue w + D (E.line (P.thread w)) (E.line (P.thread u)) := by
  unfold Execution.landing at h
  linarith only [h, D.triangle (E.line (P.thread w)) (E.line (P.thread u)) (E.regLine r)]

end

variable {p q : ℕ} {reads : Bool} {E : Execution (program p q reads) D.world}

private theorem linkAC (hr : E.Produces (fun _ => 1))
    (hf : reads = false → ∀ j : Fin q, ∀ k, E.Final (link j k) 1) (j : Fin q) :
    E.landing (link j false) (opA (Fin.natAdd p j) true) ≤ E.landing (link j false) (opC j false) := by
  cases reads
  · exact final_order (pairAC j) (hf rfl j false)
  · refine read_order (pairAC j) (hr (lastRead (q := q) (reads := true) j false) _ rfl)
      ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩ ?_
    intro h; cases h.1

private theorem linkCA (hr : E.Produces (fun _ => 1))
    (hf : reads = false → ∀ j : Fin q, ∀ k, E.Final (link j k) 1) (j : Fin q) :
    E.landing (link j true) (opC j true) ≤ E.landing (link j true) (opA (viaC p j) false) := by
  cases reads
  · exact final_order (pairCA j) (hf rfl j true)
  · refine read_order (pairCA j) (hr (lastRead (q := q) (reads := true) j true) _ rfl)
      ⟨rfl, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _))⟩ ?_
    intro h; cases h.1

/-- A's own program order supplies strictness on each trip.
The triangle law removes all dependence on the register sites. -/
theorem necessary (hp : 0 < p) (hq : 0 < q) (hr : E.Produces (fun _ => 1))
    (hf : reads = false → ∀ j : Fin q, ∀ k, E.Final (link j k) 1) :
    let A := E.line 0
    let B := E.line 1
    let C := E.line 2
    (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A) := by
  let A := E.line 0
  let B := E.line 1
  let C := E.line 2
  have before (u v) (h : (program p q reads).Before u v) : E.issue u < E.issue v := E.time_lt _ _ h
  apply balance hp hq (fun i => E.issue (opA i false))
  · intro i
    have ab := message_delay (hr (opB i false) (message i false) rfl) (writesAB i) (by intro h; cases h.1)
    have ba := message_delay (hr (opA (viaB q i) false) _ (fromB i)) (writesBA i) (by intro h; cases h.1)
    change E.issue (opA (Fin.castAdd q i) true) + D A B ≤ E.issue (opB i false) at ab
    change E.issue (opB i true) + D B A ≤ E.issue (opA (viaB q i) false) at ba
    change E.issue (opA (Fin.castAdd q i) false) + (D A B + D B A) < E.issue (opA (viaB q i) false)
    linarith only [ab, ba, before _ _ (beforeA (Fin.castAdd q i)), before _ _ (beforeB i)]
  · intro j
    have ac := link_delay (linkAC hr hf j)
    have ca := link_delay (linkCA hr hf j)
    change E.issue (opA (Fin.natAdd p j) true) ≤ E.issue (opC j false) + D C A at ac
    change E.issue (opC j true) ≤ E.issue (opA (viaC p j) false) + D A C at ca
    change E.issue (opA (Fin.natAdd p j) false) - (D A C + D C A) < E.issue (opA (viaC p j) false)
    linarith only [ac, ca, before _ _ (beforeA (Fin.natAdd p j)), before _ _ (beforeC j)]

end PhysicalMemory.DistanceRatio
