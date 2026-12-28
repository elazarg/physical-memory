module

public import PhysicalMemory.SeventeenProgram

/-!
# Strict schedules for the seventeen operations

Write times are shifted forward to their landings and read times
back to the state they see. List adjacent comparisons on each
thread and on each register. The two reads of x=1 are unordered.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

def Schedule (ax ay az bx by' bz cx cy cz : ℝ) (t : Fin 17 → ℝ) : Prop :=
  t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧
  t 6 < t 7 ∧ t 7 < t 8 ∧ t 8 < t 9 ∧ t 9 < t 10 ∧ t 10 < t 11 ∧
  t 12 < t 13 ∧ t 13 < t 14 ∧ t 14 < t 15 ∧ t 15 < t 16 ∧
  t 1 + ax < t 7 - bx ∧ t 1 + ax < t 14 - cx ∧
  t 7 - bx < t 8 + bx ∧ t 14 - cx < t 8 + bx ∧
  t 8 + bx < t 2 - ax ∧ t 2 - ax < t 3 + ax ∧ t 3 + ax < t 9 - bx ∧
  t 11 - by' < t 0 + ay ∧ t 0 + ay < t 13 + cy ∧ t 13 + cy < t 4 - ay ∧
  t 5 - az < t 12 + cz ∧ t 12 + cz < t 6 + bz ∧
  t 6 + bz < t 15 - cz ∧ t 15 - cz < t 16 + cz ∧ t 16 + cz < t 10 - bz

end PhysicalMemory.Seventeen
