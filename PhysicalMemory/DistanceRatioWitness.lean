module

public import PhysicalMemory.DistanceRatioProgram
public import PhysicalMemory.DistanceRatioSchedule

/-!
# Placing the rational comparison program

Place every bit with the sender of the corresponding message or link.
The two versions have the same schedule up to the optional final reads.
-/

@[expose] public section

namespace PhysicalMemory.DistanceRatio

variable {p q : ℕ} {reads : Bool} {X : Type}

/-- Each register is at the thread that starts its leg of the trip. -/
def sites (A B C : X) (r : Cell p q) : X :=
  if r.2 then Sum.elim (fun _ => B) (fun _ => C) r.1 else A

private def times (a : Fin (p+q) → Bool → ℝ) (b : Fin p → Bool → ℝ)
    (c : Fin q → Bool → ℝ) (z : Fin q → ℝ) (o : Ops p q reads) : ℝ :=
  Sum.elim (fun i => a (ofLex i).1 (ofLex i).2) (fun u =>
    Sum.elim (fun i => b (ofLex i).1 (ofLex i).2) (fun v =>
      Sum.elim (fun i => c (ofLex i).1 (ofLex i).2)
        (fun i => z (index (ofLex i).1)) (ofLex v)) (ofLex u)) (ofLex o)

private theorem ordered_times {a : Fin (p+q) → Bool → ℝ} {b : Fin p → Bool → ℝ}
    {c : Fin q → Bool → ℝ} {z : Fin q → ℝ}
    (ha : Ordered a) (hb : Ordered b) (hc : Ordered c) (hz : StrictMono z)
    (hA : ∀ i j k, a i k < z j) (hC : ∀ i j k, c i k < z j) :
    ∀ i j, (program p q reads).Before i j → times a b c z i < times a b c z j := by
  apply operations <;> intro i k <;> apply operations <;> intro j l h
  · exact ha i j k l (Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp h.2))
  · exact absurd (show (0 : Fin 3) = 1 from h.1) (by decide)
  · exact absurd (show (0 : Fin 3) = 2 from h.1) (by decide)
  · exact hA i (index j) k
  · exact (Sum.Lex.not_inr_lt_inl h.2).elim
  · exact hb i j k l (Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h.2)))
  · exact absurd (show (1 : Fin 3) = 2 from h.1) (by decide)
  · exact absurd (show (1 : Fin 3) = if l then 2 else 0 from h.1) (by cases l <;> decide)
  · exact (Sum.Lex.not_inr_lt_inl h.2).elim
  · exact (Sum.Lex.not_inr_lt_inl (Sum.Lex.inr_lt_inr_iff.mp h.2)).elim
  · exact hc i j k l (Prod.Lex.lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp
      (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h.2))))
  · exact hC i (index j) k
  · exact (Sum.Lex.not_inr_lt_inl h.2).elim
  · exact (Sum.Lex.not_inr_lt_inl (Sum.Lex.inr_lt_inr_iff.mp h.2)).elim
  · exact (Sum.Lex.not_inr_lt_inl (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h.2))).elim
  · have he : (if k then 2 else 0 : Fin 3) = (if l then 2 else 0) := h.1
    have hk : k = l := by cases k <;> cases l <;> first | rfl | contradiction
    have hlt : i < j ∨ (i = j ∧ k < l) := Prod.Lex.lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp
      (Sum.Lex.inr_lt_inr_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h.2)))
    exact hz (show index i < index j from hlt.resolve_right fun h' => h'.2.ne hk)

/-- The same placements give all the required reads and final values.
Only the longer program reads back the two links of each trip. -/
theorem sufficient {X : Type} [Nonempty X] (D : Delays X) (A B C : X) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (reads : Bool)
    (h : (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A)) :
    ∃ E : Execution (program p q reads) D.world, E.line = ![A,B,C] ∧ E.regLine = sites A B C ∧
      E.Produces (fun _ => 1) ∧ (∀ j : Fin q, ∀ k, E.Final (link j k) 1) := by
  obtain ⟨a, b, c, z, ha, hb, hc, hz, hA, hC, ab, ba, ac, ca, hu, hv⟩ := schedule D A B C hp hq h
  let t : Ops p q reads → ℝ := times a b c z
  let land (r : Cell p q) (i : Ops p q reads) :=
    t i + D (![A,B,C] ((program p q reads).thread i)) (sites A B C r)
  have lac (j : Fin q) :
      land (link j false) (opA (Fin.natAdd p j) true) < land (link j false) (opC j false) := by
    change a (Fin.natAdd p j) true + D A A < c j false + D C A
    rw [D.self, add_zero]
    exact ac j
  have lca (j : Fin q) :
      land (link j true) (opC j true) < land (link j true) (opA (viaC p j) false) := by
    change c j true + D C C < a (viaC p j) false + D A C
    rw [D.self, add_zero]
    exact ca j
  let E := Execution.ofTimes (P := program p q reads) D ![A,B,C] (sites A B C) t
    (ordered_times ha hb hc hz hA hC) (by
      rintro ⟨i|j,k⟩ <;> cases k
      · exact fun u w hu hw hne => (hne ((writesAB i u hu).trans (writesAB i w hw).symm)).elim
      · exact fun u w hu hw hne => (hne ((writesBA i u hu).trans (writesBA i w hw).symm)).elim
      · exact (pairAC j).distinct (l := land (link j false)) (lac j)
      · exact (pairCA j).distinct (l := land (link j true)) (lca j))
  refine ⟨E, rfl, rfl, ?_, ?_⟩
  · intro i r hr
    refine allReads (P := fun i r => E.Returns r i 1) ?_ ?_ ?_ i r hr
    · intro i
      refine Execution.returns_of_unique (sendB i) (writesAB i) ((E.known_iff _ _ _).2 ?_)
      change a (Fin.castAdd q i) true + D A A + D A B ≤ b i false
      rw [D.self, add_zero]
      exact ab i
    · intro i
      refine Execution.returns_of_unique (w := opB i true) rfl (writesBA i) ((E.known_iff _ _ _).2 ?_)
      change b i true + D B B + D B A ≤ a (viaB q i) false
      rw [D.self, add_zero]
      exact ba i
    · rintro j (_|_)
      · refine (pairAC (index j)).read_second (lac (index j)) ((E.known_iff _ _ _).2 ?_)
        change c (index j) false + D C A + D A A ≤ z (index j)
        rw [D.self, add_zero]
        exact hu _
      · refine (pairCA (index j)).read_second (lca (index j)) ((E.known_iff _ _ _).2 ?_)
        change a (viaC p (index j)) false + D A C + D C C ≤ z (index j)
        rw [D.self, add_zero]
        exact hv _
  · rintro j (_|_)
    · exact (pairAC j).final (lac j)
    · exact (pairCA j).final (lca j)

end PhysicalMemory.DistanceRatio
