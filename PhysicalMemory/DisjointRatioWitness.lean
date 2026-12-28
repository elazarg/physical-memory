module

public import PhysicalMemory.DisjointRatioProgram
public import PhysicalMemory.DisjointRatioSchedule

/-!
# Running the comparison of disjoint pairs

Place each register at the thread sending the message or starting the
link. The message from A to C and the link from C to A then have the
same directed delay term in their timing bounds.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

open DistanceRatio (Ordered)

variable {p q : ℕ}

/-- Each trip uses the two sites of its endpoints. The extra message
starts at A and the extra link starts at C. -/
def sites {X : Type} (A B C F : X) (r : Cell p q) : X :=
  match r.1 with
  | .inl _ => if r.2 then B else A
  | .inr (.inl _) => if r.2 then F else C
  | .inr (.inr _) => if r.2 then C else A

private theorem ordered_times {a : Fin (p+1) → Bool → ℝ} {b : Fin p → Bool → ℝ}
    {c : Fin (q+1) → Bool → ℝ} {f : Fin q → Bool → ℝ} {z : Fin (q+1) → ℝ}
    (ha : Ordered a) (hb : Ordered b) (hc : Ordered c) (hf : Ordered f) (hz : StrictMono z)
    (hC : ∀ i j k, c i k < z j) (hF : ∀ i j k, f i k < z j) :
    let t := blocks a b c f z (fun j => z j.castSucc)
    ∀ i j, (program p q).Before i j → t i < t j := by
  intro t i j h
  induction i using operations <;> induction j using operations <;>
    simp [Program.Before, program, blocks, opA, opB, opC, opF, lastC, lastF,
      Prod.Lex.lt_iff] at h
  · exact ha _ _ _ _ h
  · exact hb _ _ _ _ h
  · exact hc _ _ _ _ h
  · exact hC _ _ _
  · exact hf _ _ _ _ h
  · exact hF _ _ _
  · exact hz h
  · exact hz (Fin.castSucc_lt_castSucc_iff.mpr h)

/-- Every strict comparison is witnessed with the registers at thread sites. -/
theorem sufficient {X : Type} [Nonempty X] (D : Delays X) (A B C F : X) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (h : (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D C F + D F C)) :
    ∃ E : Execution (program p q) D.world, E.line = ![A,B,C,F] ∧ E.regLine = sites A B C F ∧
      E.Produces (fun _ => 1) := by
  obtain ⟨a, b, c, f, z, ha, hb, hc, hf, hz, hC, hF, ab, ba, cf, fc, hu, hv, ac, ca, hw⟩ :=
    schedule D A B C F hp hq h
  let t := blocks a b c f z (fun j => z j.castSucc)
  let land (r : Cell p q) (i : Ops p q) :=
    t i + D (![A,B,C,F] ((program p q).thread i)) (sites A B C F r)
  have lcf (j : Fin q) :
      land (link j false) (opC j.succ true) < land (link j false) (opF j false) := by
    change c j.succ true + D C C < f j false + D F C
    rw [D.self, add_zero]
    exact cf j
  have lfc (j : Fin q) :
      land (link j true) (opF j true) < land (link j true) (opC j.castSucc false) := by
    change f j true + D F F < c j.castSucc false + D C F
    rw [D.self, add_zero]
    exact fc j
  have lca : land (bridge true) (opC 0 true) < land (bridge true) (opA 0 false) := by
    change c 0 true + D C C < a 0 false + D A C
    rw [D.self, add_zero]
    exact ca
  let E := Execution.ofTimes (P := program p q) D ![A,B,C,F] (sites A B C F) t
    (ordered_times ha hb hc hf hz hC hF) (by
      rintro ⟨i|j|⟨⟩,k⟩ <;> cases k
      · exact fun u w h₁ h₂ hne => (hne ((writesAB i u h₁).trans (writesAB i w h₂).symm)).elim
      · exact fun u w h₁ h₂ hne => (hne ((writesBA i u h₁).trans (writesBA i w h₂).symm)).elim
      · exact (pairCF j).distinct (l := land (link j false)) (lcf j)
      · exact (pairFC j).distinct (l := land (link j true)) (lfc j)
      · exact fun u w h₁ h₂ hne => (hne ((writesAC u h₁).trans (writesAC w h₂).symm)).elim
      · exact pairCA.distinct (l := land (bridge true)) lca)
  refine ⟨E, rfl, rfl, ?_⟩
  intro i r hr
  refine allReads (P := fun i r => E.Returns r i 1) ?_ ?_ ?_ ?_ ?_ ?_ i r hr
  · intro i
    refine Execution.returns_of_unique (sendB i) (writesAB i) ((E.known_iff _ _ _).2 ?_)
    change a i.castSucc true + D A A + D A B ≤ b i false
    rw [D.self, add_zero]
    exact ab i
  · intro i
    refine Execution.returns_of_unique (w := opB i true) rfl (writesBA i) ((E.known_iff _ _ _).2 ?_)
    change b i true + D B B + D B A ≤ a i.succ false
    rw [D.self, add_zero]
    exact ba i
  · refine Execution.returns_of_unique sendC writesAC ((E.known_iff _ _ _).2 ?_)
    change a (Fin.last p) true + D A A + D A C ≤ c (Fin.last q) false
    rw [D.self, add_zero]
    exact ac
  · intro j
    refine (pairCF j).read_second (lcf j) ((E.known_iff _ _ _).2 ?_)
    change f j false + D F C + D C C ≤ z j.castSucc
    rw [D.self, add_zero]
    exact hu j
  · intro j
    refine (pairFC j).read_second (lfc j) ((E.known_iff _ _ _).2 ?_)
    change c j.castSucc false + D C F + D F F ≤ z j.castSucc
    rw [D.self, add_zero]
    exact hv j
  · refine pairCA.read_second lca ((E.known_iff _ _ _).2 ?_)
    change a 0 false + D A C + D C C ≤ z (Fin.last q)
    rw [D.self, add_zero]
    exact hw

end PhysicalMemory.DisjointRatio
