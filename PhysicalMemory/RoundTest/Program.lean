module

public import PhysicalMemory.RoundTest.Round
public import PhysicalMemory.RoundTest.Pattern

/-!
# A fixed program characterizes the round three-sphere
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Manifold Bundle

theorem size : Nat.card pattern.program.Op = 979 := by
  rw [Pattern.card_op]
  exact congrArg₂ (fun x y : ℕ => 2*x + 3*y) count_reach count_miss

theorem size_at_writer : Nat.card pattern.programAtWriter.Op = 732 := by
  rw [Pattern.card_op_atWriter]
  exact congrArg₂ (fun x y : ℕ => 2*(x+y)) count_reach count_miss

variable {X : Type} [MetricSpace X] [Nonempty X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]

theorem program_iff (hX : IsClosedRiemannian 3 X) :
    ¬ Possible (World.moving X) pattern.program pattern.intended ↔
      Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) := by
  rw [Pattern.possible_iff_occurs, pattern_iff hX.shortestPaths, round_iff hX]

theorem at_writer_iff (hX : IsClosedRiemannian 3 X) :
    ¬ PossibleAtWriter (World.moving X) pattern.programAtWriter pattern.intendedAtWriter ↔
      Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) := by
  rw [Pattern.possibleAtWriter_iff_occurs, pattern_iff hX.shortestPaths, round_iff hX]

variable {Q : Pattern} {e : Event ≃ Q.Event}

private theorem misses (h : Q.Forces e before) :
    247 ≤ Nat.card {x : Q.Event × Q.Event // Q.Misses x.1 x.2} := by
  rw [← count_miss]
  apply Nat.card_le_card_of_injective (fun x => ⟨(e x.val.1,e x.val.2),h.miss x.property⟩)
  intro i j he
  exact Subtype.ext (Prod.ext (e.injective (congrArg (fun x => x.val.1) he))
    (e.injective (congrArg (fun x => x.val.2) he)))

/-- A chain can place at most one target after a given source. All other
positive pairs need an explicit arrival. -/
private theorem reaches (h : Q.Forces e before) :
    119 ≤ Nat.card {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} := by
  classical
  let R := {x : Q.Event × Q.Event // Q.Reaches x.1 x.2}
  let A := {x : Source × Target // hit x.1 x.2 = true}
  let f (x : A) : R ⊕ Source :=
    if he : Q.chain (e (.inl x.val.1)) = Q.chain (e (.inr x.val.2)) then .inr x.val.1
    else .inl ⟨(e (.inl x.val.1),e (.inr x.val.2)),
      h.reach x.property (by rintro (z|w) <;> simp [before]) he⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨x,y⟩,hxy⟩ ⟨⟨z,w⟩,hzw⟩
    simp only [f]
    split_ifs with h₁ h₂
    · intro hh
      obtain rfl := Sum.inr.inj hh
      have hc := h₁.symm.trans h₂
      rcases lt_trichotomy (e (.inr y)) (e (.inr w)) with hl | he | hl
      · exact (h.accepts.chain _ _ hc hl).elim
      · obtain rfl := Sum.inr.inj (e.injective he)
        rfl
      · exact (h.accepts.chain _ _ hc.symm hl).elim
    · simp
    · simp
    · intro hh
      have he := congrArg Subtype.val (Sum.inl.inj hh)
      obtain rfl := Sum.inl.inj (e.injective (congrArg Prod.fst he))
      obtain rfl := Sum.inr.inj (e.injective (congrArg Prod.snd he))
      rfl
  have hb : Nat.card A ≤ Nat.card (R ⊕ Source) := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, show Nat.card Source = 14 by rw [Nat.card_eq_fintype_card]; decide,
      show Nat.card A = 133 from count_hit] at hb
  change 119 ≤ Nat.card R
  omega

/-- Optimality within the two pattern compilers, when the pattern has
these same labelled events and forces their order without using geometry. -/
theorem pattern_lower (h : Q.Forces e before) :
    979 ≤ Nat.card Q.program.Op ∧ 732 ≤ Nat.card Q.programAtWriter.Op := by
  rw [Pattern.card_op, Pattern.card_op_atWriter]
  have hr := reaches h
  have hm := misses h
  omega

end PhysicalMemory.RoundTest
