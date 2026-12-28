module

public import PhysicalMemory.IntegerSchedule

/-!
# Thirty-five operations testing dimension

The program and read outcome of `notes/COMPACT.md`, in the order used by
`checks/compact_check.py`. The four singletons are numbered 0 through 3.
Registers 4 through 9 correspond to pairs 01, 12, 23, 03, 02, 13.
Three pair threads continue directly to a triple containing their pair.
Each triple ends by missing the one singleton outside it.
-/

@[expose] public section

namespace PhysicalMemory.DimensionTest

open Action

abbrev program := Program.numbered
  (![0,1,2,3, 4,4,4,4,4,4, 5,5,5,5,5,5, 6,6,6,6,6,6,
    7,7,7, 8,8,8, 9,9,9, 10,10,10,10] : Fin 35 → Fin 11)
  (![write 0 1, write 1 1, write 2 1, write 3 1,
    read 0, read 1, write 4 1, read 8, read 5, read 3,
    read 1, read 2, write 5 1, read 9, read 6, read 0,
    read 2, read 3, write 6 1, read 8, read 7, read 1,
    read 0, read 3, write 7 1,
    read 0, read 2, write 8 1,
    read 1, read 3, write 9 1,
    read 4, read 7, read 9, read 2] : Fin 35 → Action (Fin 10))

def values : Fin 35 → ℕ :=
  ![0,0,0,0, 1,1,0,1,1,0, 1,1,0,1,1,0, 1,1,0,1,1,0, 1,1,0, 1,1,0, 1,1,0, 1,1,1,0]

def writer : Fin 10 → Fin 35 := ![0,1,2,3,6,12,18,24,27,30]

theorem writes (r : Fin 10) : program.act (writer r) = write r 1 := by
  revert r
  decide +kernel

theorem unique (r : Fin 10) (w : Fin 35) : program.IsWrite w r → w = writer r := by
  revert r w
  decide +kernel

end PhysicalMemory.DimensionTest
