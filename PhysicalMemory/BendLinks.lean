module

public import PhysicalMemory.BendProgram

/-!
# Centre steps and directed links of the bend test

A remote one read after a local zero must have landed strictly later
than the zero. For two successive links on the same bit, program order
separates the two replies, so each remote write is used exactly once.
-/

@[expose] public section

namespace PhysicalMemory.Bend

private theorem after_zero {X : Type} [Nonempty X] {D : Delays X} {P : Program}
    {E : Execution P D.world} {r : P.Reg} {z i : P.Op}
    (hz : P.act z = .write r 0) (hr : E.Returns r i 1) (hb : P.Before z i)
    (remote : ∀ j, P.act j = .write r 1 → P.thread z ≠ P.thread j) :
    ∃ w, P.act w = .write r 1 ∧ E.Known r w i ∧ E.landing r z < E.landing r w := by
  rcases hr with ⟨w, hw, hwi, _⟩ | ⟨ho, ⟨w, hw, hk, hm⟩ | ⟨h0, _⟩⟩
  · exact False.elim (remote w hw (hb.1.trans hwi.1.symm))
  · have kz := ho z ⟨0, hz⟩ hb
    have le := hm z ⟨0, hz⟩ kz
    refine ⟨w, hw, hk, lt_of_le_not_ge ((E.land_le _ _ _).mp le) ?_⟩
    intro h
    have he := Execution.land_inj ⟨0, hz⟩ ⟨1, hw⟩ kz hk
      (le_antisymm le ((E.land_le _ _ _).mpr h))
    exact remote w hw (congrArg P.thread he)
  · exact False.elim (one_ne_zero h0)

private theorem center_value (j : Fin 55) (v : ℕ) (h : program.act j = .write 0 v) :
    v = if program.thread j = 3 then 1 else 0 := by
  fin_cases j <;> cases h <;> rfl

variable {X : Type} [MetricSpace X] [Nonempty X]
  {E : Execution program (Delays.metric X).world}

/-- The identity of the helper write is immaterial to the round-trip bound. -/
theorem center (h : E.Produces values) (z i : Fin 55)
    (hz : program.act z = .write 0 0) (hi : program.act i = .read 0)
    (hb : program.Before z i) :
    E.issue z + 2 * @dist X _ (E.line (program.thread z)) (E.regLine 0) < E.issue i := by
  have remote (j : Fin 55) (hj : program.act j = .write 0 1) : program.thread z ≠ program.thread j := by
    intro he
    have hv := center_value z 0 hz
    rw [he] at hv
    exact zero_ne_one (hv.trans (center_value j 1 hj).symm)
  obtain ⟨w, _, hk, hl⟩ := after_zero hz (show E.Returns 0 i 1 from h i 0 hi) hb remote
  have gap := lt_of_lt_of_le (add_lt_add_left hl _) ((E.known_iff _ _ _).mp hk)
  rw [← hb.1] at gap
  let A : X := E.line (program.thread z)
  let x : X := E.regLine 0
  change E.issue z + dist A x + dist x A < E.issue i at gap
  change E.issue z + 2 * dist A x < E.issue i
  rw [dist_comm x] at gap
  linarith only [gap]

private theorem gain {r : Fin 7} {z w : Fin 55} (hl : E.landing r z < E.landing r w) :
    E.issue z < E.issue w + @dist X _ (E.line (program.thread z)) (E.line (program.thread w)) := by
  let A : X := E.line (program.thread z)
  let B : X := E.line (program.thread w)
  let x : X := E.regLine r
  change E.issue z + dist A x < E.issue w + dist B x at hl
  change E.issue z < E.issue w + dist A B
  rw [dist_comm A B]
  linarith only [hl, dist_triangle B A x]

theorem link (h : E.Produces values) (r : Fin 7) (z i w : Fin 55)
    (hz : program.act z = .write r 0) (hi : program.act i = .read r)
    (hb : program.Before z i) (hne : program.thread z ≠ program.thread w)
    (honly : ∀ j : Fin 55, program.act j = .write r 1 → j = w) :
    E.issue z < E.issue w + @dist X _ (E.line (program.thread z)) (E.line (program.thread w)) := by
  obtain ⟨u, hu, _, hl⟩ := after_zero hz (show E.Returns r i 1 from h i r hi) hb
    (fun j hj => by rw [honly j hj]; exact hne)
  rw [honly u hu] at hl
  exact gain hl

/-- The two known writes must be the two remote ones in their issue order. -/
theorem links (h : E.Produces values) (r : Fin 7) (z i w z' i' w' : Fin 55)
    (hz : program.act z = .write r 0) (hi : program.act i = .read r)
    (hb : program.Before z i)
    (hz' : program.act z' = .write r 0) (hi' : program.act i' = .read r)
    (hb' : program.Before z' i')
    (hc : program.Before i z') (hw : program.Before w w')
    (hne : program.thread z ≠ program.thread w)
    (honly : ∀ j : Fin 55, program.act j = .write r 1 → j = w ∨ j = w') :
    E.issue z < E.issue w + @dist X _ (E.line (program.thread z)) (E.line (program.thread w)) ∧
    E.issue z' < E.issue w' + @dist X _ (E.line (program.thread z')) (E.line (program.thread w')) := by
  have remote (j : Fin 55) (hj : program.act j = .write r 1) : program.thread z ≠ program.thread j := by
    rcases honly j hj with rfl | rfl
    · exact hne
    · exact fun he => hne (he.trans hw.1.symm)
  have remote' (j : Fin 55) (hj : program.act j = .write r 1) : program.thread z' ≠ program.thread j :=
    fun he => remote j hj (hb.1.trans (hc.1.trans he))
  obtain ⟨u, hu, hk, lu⟩ := after_zero hz (show E.Returns r i 1 from h i r hi) hb remote
  obtain ⟨v, hv, _, lv⟩ := after_zero hz' (show E.Returns r i' 1 from h i' r hi') hb' remote'
  have luv := (E.prior_lands hk hc).trans lv
  have lw : E.landing r w < E.landing r w' := by
    unfold Execution.landing
    rw [hw.1]
    exact add_lt_add_left (E.time_lt w w' hw) _
  have pair : u = w ∧ v = w' := by
    rcases honly u hu with h₁ | h₁ <;> rcases honly v hv with h₂ | h₂ <;> rw [h₁, h₂] at luv
    · exact False.elim (lt_irrefl _ luv)
    · exact ⟨h₁, h₂⟩
    · exact False.elim (lt_asymm lw luv)
    · exact False.elim (lt_irrefl _ luv)
  rw [pair.1] at lu
  rw [pair.2] at lv
  exact ⟨gain lu, gain lv⟩

end PhysicalMemory.Bend
