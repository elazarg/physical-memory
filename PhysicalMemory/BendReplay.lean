module

public import PhysicalMemory.BendProgram

/-!
# Replaying a fixed order of reads and landings

Each register has a local order of write landings and read views. A
schedule preserving these comparisons, as well as issue order on each
thread, preserves the returned values including forwarding.
-/

@[expose] public section

namespace PhysicalMemory.Bend

/-- The ranks distinguish writes to each cell and give the requested read values. -/
def MarksValid (r : Fin 55 → ℕ) : Prop :=
  (∀ x i j, program.IsWrite i x → program.IsWrite j x → i ≠ j → r i ≠ r j) ∧
    (∀ i x, program.act i = .read x →
      ReadsValue program i x 1 (fun w => r w ≤ r i) (fun u w => r u ≤ r w))

variable {X : Type} [MetricSpace X]

/-- On a register's clock, a write has its landing time and a read has
the latest time from which a signal can reach the read. -/
noncomputable def mark (a : Fin 4 → X) (b : Fin 7 → X) (s : Fin 55 → ℝ) (i : Fin 55) : ℝ :=
  match program.act i with
  | .write x _ => s i + dist (a (program.thread i)) (b x)
  | .read x => s i - dist (a (program.thread i)) (b x)

/-- Transfer the rank certificate to an actual execution on resting sites. -/
theorem replay [Nonempty X] (a : Fin 4 → X) (b : Fin 7 → X) (s : Fin 55 → ℝ) (r : Fin 55 → ℕ)
    (hr : MarksValid r) (ho : ∀ i j : Fin 55, program.Before i j → s i < s j)
    (hm : ∀ i j : Fin 55, ∀ x : Fin 7, (program.IsWrite i x ∨ program.act i = .read x) →
      (program.IsWrite j x ∨ program.act j = .read x) →
      (r i ≤ r j ↔ mark a b s i ≤ mark a b s j)) :
    ∃ E : Execution program (Delays.metric X).world, E.line = a ∧ E.regLine = b ∧
      E.issue = s ∧ E.Produces values := by
  have write (w : Fin 55) (x : Fin 7) (hw : program.IsWrite w x) :
      mark a b s w = s w + dist (a (program.thread w)) (b x) := by
    obtain ⟨v, hv⟩ := hw
    rw [mark, hv]
  have land (x : Fin 7) (u w : Fin 55) (hu : program.IsWrite u x) (hw : program.IsWrite w x) :
      r u ≤ r w ↔ s u + dist (a (program.thread u)) (b x) ≤
        s w + dist (a (program.thread w)) (b x) := by
    rw [hm u w x (.inl hu) (.inl hw), write u x hu, write w x hw]
  let E := Execution.ofTimes (P := program) (Delays.metric X) a b s ho (by
    intro x u w hu hw hn heq
    exact hr.1 x u w hu hw hn (le_antisymm ((land x u w hu hw).2 heq.le)
      ((land x w u hw hu).2 heq.ge)))
  refine ⟨E, rfl, rfl, rfl, ?_⟩
  intro i x hi
  apply ReadsValue.congr _ _ (hr.2 i x hi)
  · intro w hw
    rw [hm w i x (.inl hw) (.inr hi), write w x hw, mark, hi, E.known_iff]
    change _ ≤ s i - dist (a (program.thread i)) (b x) ↔
      s w + dist (a (program.thread w)) (b x) + dist (b x) (a (program.thread i)) ≤ s i
    rw [dist_comm (b x), le_sub_iff_add_le]
  · intro u w hu hw _ _ hle
    exact (E.land_le x u w).2 ((land x u w hu hw).1 hle)

end PhysicalMemory.Bend
