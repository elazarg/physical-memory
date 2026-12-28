module

public import PhysicalMemory.FourPoint
public import PhysicalMemory.IntegerSchedule

/-!
# Negative curvature in 55 operations

The four threads are A, B, C, H. Registers are numbered O, AB, BA,
BC, CB, CA, AC. Within each thread the operations are in the order
of `notes/BEND.md`. Each read asks for the value one.
-/

@[expose] public section

namespace PhysicalMemory.Bend

open Action

abbrev program := Program.numbered (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 3, 3, 3, 3, 3, 3, 3] : Fin 55 → Fin 4)
  (![write 2 1, write 0 0, write 5 1, write 6 0, read 0, write 0 0,
    read 6, read 0, write 0 0, read 0, write 1 0, read 1,
    write 5 1, write 6 0, read 6, write 4 1, write 0 0, write 1 1,
    write 2 0, read 2, read 0, write 0 0, write 4 1, write 3 0,
    read 3, read 0, write 0 0, read 0, write 3 0, read 3,
    write 6 1, write 0 0, write 3 1, write 4 0, read 0, write 0 0,
    read 4, write 6 1, write 5 0, read 5, read 0, write 0 0,
    read 0, write 5 0, read 5, write 3 1, write 4 0, read 4,
    write 0 1, write 0 1, write 0 1, write 0 1, write 0 1, write 0 1,
    write 0 1] : Fin 55 → Action (Fin 7))

def values : Fin 55 → ℕ := fun _ => 1

def Weighted (X : Type) [MetricSpace X] : Prop :=
  ∀ o A B C : X, 4*dist A B^2 + 4*dist B C^2 + 16*dist C A^2 ≤
    9*(4*dist A o^2 + dist B o^2 + 4*dist C o^2)

variable {X : Type} [MetricSpace X]

def Conditions (o A B C : X) : Prop :=
  3*dist A o < dist A B ∧ 3*dist B o < 2*dist B C ∧ 3*dist C o < 2*dist C A

/-- Metric data needed by the schedule, in physical units at scale t. -/
structure Placement (o A B C : X) (t x : ℝ) : Prop where
  ht : 0 < t
  hx : 0 < x
  hx' : x ≤ 1/100
  hA : dist A o = t
  hB : dist B o = (4-2*x/3)*t
  hC : dist C o = (2-x/6)*t
  hAB : 0 < dist A B - 3*dist A o ∧ dist A B - 3*dist A o < t/10
  hBC : 0 < dist B C - 3*dist B o/2 ∧ dist B C - 3*dist B o/2 < t/10
  hCA : 0 < dist C A - 3*dist C o/2 ∧ dist C A - 3*dist C o/2 < t/10

end PhysicalMemory.Bend
