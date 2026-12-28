module

public import PhysicalMemory.BendSchedule
public import PhysicalMemory.BendReplay

/-!
# The finite check of read answers

Each source is the write in the immediately preceding slot. All prior
local writes have landed by the corresponding view, so none forwards.
-/

@[expose] public section

namespace PhysicalMemory.Bend

private def source (i : Fin 55) : Fin 55 := sorted (slot i - 1)

private theorem write_slot (i : Fin 55) (x : Fin 7) (hi : program.IsWrite i x) :
    sorted (slot i) = i := by
  fin_cases i <;> first | rfl | obtain ⟨_, h⟩ := hi; cases h

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
private theorem reads :
    ∀ (i : Fin 55) (x : Fin 7), program.act i = .read x →
      program.act (source i) = .write x 1 ∧ slot (source i) ≤ slot i ∧
      ∀ j : Fin 55, program.IsWrite j x →
        (program.Before j i → slot j ≤ slot i) ∧ (slot j ≤ slot i → slot j ≤ slot (source i)) := by
  unfold Program.Before
  decide +kernel

theorem slots_valid : MarksValid (fun i => (slot i).val) := by
  constructor
  · intro x i j hi hj hn he
    apply hn
    exact (write_slot i x hi).symm.trans
      ((congrArg sorted (Fin.ext he)).trans (write_slot j x hj))
  · intro i x hi
    obtain ⟨hw, hk, h⟩ := reads i x hi
    exact .inr ⟨fun j hj hb => (h j hj).1 hb,
      .inl ⟨source i, hw, hk, fun j hj hj' => (h j hj).2 hj'⟩⟩

end PhysicalMemory.Bend
