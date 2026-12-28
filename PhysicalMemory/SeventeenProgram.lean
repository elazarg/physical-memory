module

public import PhysicalMemory.FourPoint

/-!
# The seventeen-operation test

The read values from `notes/MINIMAL.md`. Operations are numbered in
thread order, with A, B, C and x, y, z both indexed from zero.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

open Action

abbrev program := Program.numbered (![0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2] : Fin 17 → Fin 3)
  (![write 1 1, write 0 1, read 0, write 0 3, read 1, read 2,
    write 2 2, read 0, write 0 2, read 0, read 2, read 1,
    write 2 1, write 1 2, read 0, read 2, write 2 3] : Fin 17 → Action (Fin 3))

def values : Fin 17 → ℕ := ![0,0,2,0,2,0,0,1,0,3,3,0,0,0,1,2,0]

end PhysicalMemory.Seventeen
