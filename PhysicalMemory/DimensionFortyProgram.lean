module

public import PhysicalMemory.DimensionTestProgram

/-!
# Forty operations testing dimension and excluding the sphere

In the test of `notes/COMPACT.md`, thread Z takes over all four singleton
writes, after first writing 1 to a fresh register w. Each triple thread
ends by reading 0 from w. The other operations keep their order.
-/

@[expose] public section

namespace PhysicalMemory.DimensionForty

/-- Embed the original 35 operations between the new write and the four reads. -/
def old (i : Fin 35) : Fin 40 := (i.castAdd 4).succ

def thread : Fin 11 → Fin 8 := ![0,0,0,0,1,2,3,4,5,6,7]

def action : Action (Fin 10) → Action (Fin 11)
  | .write r v => .write r.castSucc v
  | .read r => .read r.castSucc

def extend {α : Type} (first : α) (f : Fin 35 → α) (last : Fin 4 → α) : Fin 40 → α :=
  Fin.cons first (Fin.append f last)

abbrev program := Program.numbered
  (extend 0 (thread ∘ DimensionTest.program.thread) ![1,2,3,7])
  (extend (.write 10 1) (action ∘ DimensionTest.program.act) (fun _ => .read 10))

def values : Fin 40 → ℕ := extend 0 DimensionTest.values (fun _ => 0)

theorem card_program : Nat.card program.Op = 40 := Nat.card_fin _

end PhysicalMemory.DimensionForty
