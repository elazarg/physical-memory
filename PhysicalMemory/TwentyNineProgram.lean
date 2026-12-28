module

public import PhysicalMemory.FourPoint

/-!
# Twenty-nine operations testing distances from a branch point

The read-value program of `notes/ORDERS.md`, including all six bracketed
reads. Threads A, B, C occupy consecutive blocks of lengths 10, 10 and 9.
Registers o, x, y, z have indices 0, 1, 2, 3.
-/

@[expose] public section

namespace PhysicalMemory.TwentyNine

open Action

abbrev program := Program.numbered
  (![0,0,0,0,0,0,0,0,0,0, 1,1,1,1,1,1,1,1,1,1, 2,2,2,2,2,2,2,2,2] : Fin 29 → Fin 3)
  (![read 0, write 0 3, read 0, write 0 6, write 1 1, read 1, write 3 2, write 1 3, write 0 8, read 1,
    write 0 2, write 0 4, write 1 2, write 2 1, read 0, write 0 7, read 0, write 0 9, read 2, read 0,
    write 2 2, write 0 1, read 0, write 1 4, write 0 5, read 0, write 0 10, write 3 1, read 3] :
    Fin 29 → Action (Fin 4))

def values : Fin 29 → ℕ :=
  ![2,0,4,0,0,2,0,0,0,4, 0,0,0,0,6,0,8,0,2,10, 0,0,2,0,0,6,0,0,2]

end PhysicalMemory.TwentyNine
