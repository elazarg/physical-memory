module

public import PhysicalMemory.TableAffine

/-!
# Tables with a single delayed connection

An inactive thread-register pair has zero delay in both directions.
`Table.Only` also allows the table to vanish everywhere. The exceptional
case `Table.Single` requires both directions at the one pair to take time.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type}

def Table.Only (D : Table I R) (i : I) (x : R) : Prop :=
  ∀ j y, (j ≠ i ∨ y ≠ x) → D.send j y = 0 ∧ D.back j y = 0

def Table.Single (D : Table I R) (i : I) (x : R) : Prop :=
  D.Only i x ∧ 0 < D.send i x ∧ 0 < D.back i x

end PhysicalMemory.Fixed
