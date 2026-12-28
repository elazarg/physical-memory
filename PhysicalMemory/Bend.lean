module

public import PhysicalMemory.BendNecessary
public import PhysicalMemory.BendWeighted
public import PhysicalMemory.BendOrder
public import PhysicalMemory.BendKeys
public import PhysicalMemory.BendMarks

/-!
# The 55-operation bend test at rest

The observations are only the read values. In the witness the helper
sits at the centre and each directed link bit sits with its reader.
The obstruction permits arbitrary positions for all seven registers.
-/

@[expose] public section

namespace PhysicalMemory.Bend

variable {X : Type} [MetricSpace X] [Nonempty X] {o A B C : X} {t x e : ℝ}

theorem card_program : Nat.card program.Op = 55 := Nat.card_fin _

theorem bits : Nat.card program.Thread = 4 ∧ Nat.card program.Reg = 7 ∧
    ∀ i r v, program.act i = .write r v → v ≤ 1 := by
  refine ⟨Nat.card_fin _, Nat.card_fin _, ?_⟩
  intro i r v h
  fin_cases i <;> cases h <;> decide

/-- Replay the specified schedule for every sufficiently small positive e. -/
theorem sufficient_at (h : Placement o A B C t x) (he : 0 < e) (he' : e ≤ x*t/10000)
    (hab : 100*e < dist A B - 3*dist A o)
    (hbc : 100*e < dist B C - 3*dist B o/2)
    (hca : 100*e < dist C A - 3*dist C o/2) :
    ∃ E : Execution program (Delays.metric X).world,
      E.line = ![A,B,C,o] ∧ E.regLine = ![o,A,B,B,C,C,A] ∧
      E.issue = times t x e ∧ E.Produces values :=
  replay _ _ _ _ slots_valid (ordered h.ht h.hx h.hx' he he')
    (mark_order h (keys h he he' hab hbc hca))

/-- The excesses above the three thresholds can be arbitrarily small. -/
theorem sufficient (h : Placement o A B C t x) :
    ∃ E : Execution program (World.rest X),
      E.line = ![A,B,C,o] ∧ E.regLine = ![o,A,B,B,C,C,A] ∧ E.Produces values := by
  have pos : 0 < min (x*t/10000) (min ((dist A B - 3*dist A o)/100)
      (min ((dist B C - 3*dist B o/2)/100) ((dist C A - 3*dist C o/2)/100))) :=
    lt_min (div_pos (mul_pos h.hx h.ht) (by norm_num))
      (lt_min (div_pos h.hAB.1 (by norm_num))
        (lt_min (div_pos h.hBC.1 (by norm_num)) (div_pos h.hCA.1 (by norm_num))))
  obtain ⟨ε, he, hε⟩ := exists_between pos
  simp only [lt_min_iff] at hε
  obtain ⟨E, hu, hv, _, hr⟩ :=
    sufficient_at h he hε.1.le (by linarith) (by linarith) (by linarith)
  exact ⟨E, hu, hv, hr⟩

theorem Placement.possible (h : Placement o A B C t x) :
    Possible (World.rest X) program values := by
  obtain ⟨E, _, _, hr⟩ := sufficient h
  exact ⟨E, hr⟩

/-- Every thread and every bit lies in the open ball of radius 4t. -/
theorem Placement.near (h : Placement o A B C t x) {ρ : ℝ} (hρ : 4*t ≤ ρ) :
    ∃ E : Execution program (World.rest X), E.Produces values ∧
      (∀ i, E.line i ∈ Metric.ball o ρ) ∧ ∀ r, E.regLine r ∈ Metric.ball o ρ := by
  have a : A ∈ Metric.ball o ρ := Metric.mem_ball.mpr (by linarith [h.hA, h.ht])
  have b : B ∈ Metric.ball o ρ := Metric.mem_ball.mpr (by linarith [h.hB, mul_pos h.hx h.ht])
  have c : C ∈ Metric.ball o ρ := Metric.mem_ball.mpr (by linarith [h.hC, mul_pos h.hx h.ht, h.ht])
  have d : o ∈ Metric.ball o ρ := Metric.mem_ball_self (by linarith [h.ht])
  obtain ⟨E, hl, hr, hv⟩ := sufficient h
  refine ⟨E, hv, ?_, ?_⟩
  · rw [hl]
    intro i
    fin_cases i <;> first | exact a | exact b | exact c | exact d
  · rw [hr]
    intro r
    fin_cases r <;> first | exact a | exact b | exact c | exact d

theorem not_possible (h : Weighted X) : ¬ Possible (World.rest X) program values := by
  rintro ⟨E, hr⟩
  exact obstruction h _ _ _ _ (necessary (E := E) hr)

theorem not_possible_inner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ¬ Possible (World.rest V) program values :=
  not_possible (weighted_inner V)

end PhysicalMemory.Bend
