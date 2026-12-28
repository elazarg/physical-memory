module

public import PhysicalMemory.BendCertificate

/-!
# Reading from the ordered list of views

Check forwarding and read answers on the finite list of slots. Then
identify the real times represented by the slots at the chosen sites.
The offset added to each register cancels in every comparison.
-/

@[expose] public section

namespace PhysicalMemory.Bend

variable {X : Type} [MetricSpace X] {o A B C : X} {t x e : ℝ}

private def reg (i : Fin 55) : Fin 7 :=
  match program.act i with
  | .read r | .write r _ => r

private theorem reg_eq (i : Fin 55) (r : Fin 7) (hi : program.IsWrite i r ∨ program.act i = .read r) :
    reg i = r := by
  rcases hi with ⟨_, h⟩ | h <;> rw [reg, h]

set_option maxHeartbeats 4000000 in
private theorem key_eq (h : Placement o A B C t x) (e : ℝ) (i : Fin 55) :
    key o A B C t e (sorted (slot i)) =
      mark ![A,B,C,o] ![o,A,B,B,C,C,A] (times t x e) i + (reg i).val*100*t := by
  fin_cases i <;>
    dsimp [sorted, slot, key, times, mark, reg, program, Program.numbered] <;>
    norm_num [
      dist_comm B A, dist_comm C B, dist_comm A C, h.hA, h.hB, h.hC] <;> ring

theorem mark_order (h : Placement o A B C t x)
    (hk : StrictMono (fun i => key o A B C t e (sorted i)))
    (i j : Fin 55) (r : Fin 7)
    (hi : program.IsWrite i r ∨ program.act i = .read r)
    (hj : program.IsWrite j r ∨ program.act j = .read r) :
    (slot i).val ≤ (slot j).val ↔
      mark ![A,B,C,o] ![o,A,B,B,C,C,A] (times t x e) i ≤
      mark ![A,B,C,o] ![o,A,B,B,C,C,A] (times t x e) j := by
  have bound := hk.le_iff_le (a := slot i) (b := slot j)
  rw [key_eq h, key_eq h, reg_eq i r hi, reg_eq j r hj, add_le_add_iff_right] at bound
  exact bound.symm

end PhysicalMemory.Bend
