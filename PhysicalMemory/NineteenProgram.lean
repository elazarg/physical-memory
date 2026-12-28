module

public import PhysicalMemory.Delays

/-!
# The nineteen operations for a closed loop

The read outcome from Theorem 2 of `notes/MINIMAL.md`. The operations
are numbered from zero, first A, then B, then C. Cells x, y, z are 0, 1, 2.
-/

@[expose] public section

namespace PhysicalMemory.Nineteen

open Action

abbrev program := Program.numbered
  (![0,0,0,0,0,0,0, 1,1,1,1,1,1, 2,2,2,2,2,2] : Fin 19 → Fin 3)
  (![write 0 1, write 2 4, write 1 1, read 1, write 0 2, read 0, read 1,
    read 2, write 2 2, read 1, read 0, read 2, read 2,
    write 1 2, write 1 3, write 2 1, read 0, write 0 3, write 2 3] : Fin 19 → Action (Fin 3))

def values : Fin 19 → ℕ := ![0,0,0,2,0,3,2, 1,0,2,0,3,4, 0,0,0,1,0,0]

end PhysicalMemory.Nineteen
