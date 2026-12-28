module

public import PhysicalMemory.Program
public import Mathlib.Tactic.Linarith

/-!
# Fixed read and write delays

A table specifies the two delays for each thread and register. No placement
or triangle inequality is required. The indices stay fixed across programs.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

structure Table (I R : Type) where
  send : I → R → ℝ
  back : I → R → ℝ
  send_nonneg : ∀ i x, 0 ≤ send i x
  back_nonneg : ∀ i x, 0 ≤ back i x

variable {I R : Type}

def Table.Positive (D : Table I R) : Prop := ∀ i x, 0 < D.send i x + D.back i x

def Affine (D E : Table I R) : Prop :=
  ∃ (a : ℝ) (p : I → ℝ) (q : R → ℝ), 0 < a ∧
    ∀ i x, E.send i x = a * D.send i x + q x - p i ∧
      E.back i x = a * D.back i x + p i - q x

def ColPairs (D E : Table I R) : Prop :=
  ∀ i j, i ≠ j → ∃ a b : ℝ, 0 < a ∧ ∀ x,
    -E.back i x - E.send j x = a * (-D.back i x - D.send j x) + b ∧
    E.send i x - E.send j x = a * (D.send i x - D.send j x) + b ∧
    E.send i x + E.back j x = a * (D.send i x + D.back j x) + b

def RowPairs (D E : Table I R) : Prop :=
  ∀ x y, x ≠ y → ∃ a b : ℝ, 0 < a ∧ ∀ i,
    -E.back i x - E.send i y = a * (-D.back i x - D.send i y) + b ∧
    E.send i x - E.send i y = a * (D.send i x - D.send i y) + b ∧
    E.send i x + E.back i y = a * (D.send i x + D.back i y) + b

end PhysicalMemory.Fixed
