module

public import PhysicalMemory.FixedProgram

/-!
# Mixed roles on a two-by-two table

For k = n + 1, B writes y and then writes x k times. A reads each
successive tag at x, with a local write between each pair of reads.
A then reads the initial value at y. The local writes are what force
the next external write to wait until after the preceding read.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two.Test

inductive Op (n : ℕ)
  | first
  | b (i : Fin (n+1))
  | a (j : Fin n)
  | readX (i : Fin (n+1))
  | last

variable {n : ℕ}

def rank : Op n → ℕ
  | .first => 0
  | .b i => 3*i.val+1
  | .a j => 3*j.val+5
  | .readX i => 3*i.val+3
  | .last => 3*n+4

theorem rank_inj : Function.Injective (rank (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [rank] <;> omega

instance : LinearOrder (Op n) := LinearOrder.lift' rank rank_inj

theorem rank_lt {i j : Op n} : i < j ↔ rank i < rank j := Iff.rfl

instance : Finite (Op n) := by
  let f : Op n → Fin (3*n+5) := fun i =>
    ⟨rank i, by cases i <;> simp [rank] <;> omega⟩
  exact Finite.of_injective f (fun _ _ h => rank_inj (congrArg Fin.val h))

def thread : Op n → Bool
  | .first | .b _ => true
  | _ => false

def reg : Op n → Bool
  | .first | .last => true
  | _ => false

def write : Op n → Bool
  | .first | .b _ | .a _ => true
  | _ => false

abbrev code (n : ℕ) : Code Bool Bool where
  Op := Op n
  finite := inferInstance
  order := inferInstance
  thread := thread
  reg := reg
  write := write
  tag := fun i => rank i + 1

theorem tagged (n : ℕ) : (code n).Tagged :=
  ⟨fun _ _ => Nat.succ_ne_zero _, fun _ _ _ _ h => rank_inj (Nat.succ.inj h)⟩

def values : Op n → ℕ
  | .readX i => rank (.b i) + 1
  | _ => 0

def short (D : Table Bool Bool) : ℝ := D.send false false + D.back false false

def offset (D : Table Bool Bool) : ℝ := D.send false false - D.send true false

def budget (D : Table Bool Bool) : ℝ := D.send true true + D.back false true + offset D

theorem short_nonneg (D : Table Bool Bool) : 0 ≤ short D :=
  add_nonneg (D.send_nonneg _ _) (D.back_nonneg _ _)

def step (D : Table Bool Bool) (ε : ℝ) : ℝ := short D + 3*ε

def issue (D : Table Bool Bool) (ε : ℝ) : Op n → ℝ
  | .first => -ε
  | .b i => (i.val : ℝ) * step D ε
  | .a j => (j.succ.val : ℝ) * step D ε - ε - offset D
  | .readX i => (i.val : ℝ) * step D ε + short D + ε - offset D
  | .last => (n : ℝ) * step D ε + short D + 2*ε - offset D

end PhysicalMemory.Fixed.Two.Test
