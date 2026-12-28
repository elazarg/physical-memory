module

public import PhysicalMemory.Speed
public import Mathlib.Tactic.DeriveFintype

/-!
# Programs for counting echoes

The family in `notes/SHORT.md` uses three values on x and a bit on y.
The integer m counts the extra rounds. Thread U writes zero to x between
two consecutive reads of 2. Thread V sends all m+1 copies of 2.
-/

@[expose] public section

namespace PhysicalMemory.Echo

open Action

inductive Op (m : ℕ) where
  | helper
  | start
  | miss
  | hit (i : Fin (m+1))
  | reset (i : Fin m)
  | flash
  | tag (i : Fin (m+1))
  | stop
  | done
  deriving Fintype

variable {m : ℕ}

def thread : Op m → Fin 3
  | .helper => 0
  | .start | .miss | .hit _ | .reset _ => 1
  | .flash | .tag _ | .stop | .done => 2

def reg : Op m → Bool
  | .start | .stop | .done => true
  | _ => false

def act : Op m → Action Bool
  | .helper => write false 1
  | .start => write true 1
  | .miss | .hit _ | .flash => read false
  | .reset _ => write false 0
  | .tag _ => write false 2
  | .stop => write true 0
  | .done => read true

def values : Op m → ℕ
  | .hit _ => 2
  | .flash | .done => 1
  | _ => 0

def rank : Op m → ℕ
  | .helper => 0
  | .start => 1
  | .miss => 2
  | .hit i => 3 + 2*i.val
  | .reset i => 4 + 2*i.val
  | .flash => 4 + 2*m
  | .tag i => 5 + 2*m + i.val
  | .stop => 6 + 3*m
  | .done => 7 + 3*m

theorem rank_inj : Function.Injective (rank (m := m)) := by
  intro i j he
  cases i <;> cases j <;> simp [rank] at he ⊢ <;> omega

instance : LinearOrder (Op m) := LinearOrder.lift' rank rank_inj

abbrev program (m : ℕ) : Program where
  Thread := Fin 3
  Reg := Bool
  Op := Op m
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := thread
  act := act

theorem before_iff {i j : Op m} :
    (program m).Before i j ↔ thread i = thread j ∧ rank i < rank j := Iff.rfl

/-- Intended order on each register, counting a write at its landing and
a read at its view of the cell. It will be realized by the positive schedule. -/
def slot : Op m → ℕ
  | .helper => 1
  | .start => 1
  | .miss => 0
  | .hit i => 4 + 3*i.val
  | .reset i => 5 + 3*i.val
  | .flash => 2
  | .tag i => 3 + 3*i.val
  | .stop => 0
  | .done => 2

/-- Effective times when x and the helper are on the middle line,
U at rest, and y together with the receding V. -/
noncomputable def mark (K : ℝ) (t : Op m → ℝ) : Op m → ℝ
  | .helper => t .helper
  | .start => t .start + 1
  | .miss => t .miss
  | .hit i => t (.hit i)
  | .reset i => t (.reset i) + 1
  | .flash => t .flash
  | .tag i => K * t (.tag i)
  | .stop => t .stop
  | .done => t .done

end PhysicalMemory.Echo
