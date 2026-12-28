module

public import PhysicalMemory.Calibration
public import PhysicalMemory.Table

/-!
# Recovering a table from calibrated pairs

Use a reference thread. Each comparison with another thread has the same
scale, determined by one positive round trip of the reference thread.
The column offsets are the remaining differences along the reference
row. Transposition gives the other orientation.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} {D E : Table I R}

private def transpose (D : Table I R) : Table R I where
  send x i := D.send i x
  back x i := D.back i x
  send_nonneg x i := D.send_nonneg i x
  back_nonneg x i := D.back_nonneg i x

/-- Recover all triples for each pair of threads by comparing the two
outer marks in two different columns with any mark in a third column. -/
theorem ColPairs.of_triples [Nontrivial R] (third : ∀ x y : R, ∃ z, z ≠ x ∧ z ≠ y)
    (hd : D.Positive)
    (cmp : ∀ i j, i ≠ j → ∀ x y z, x ≠ y → z ≠ x → z ≠ y →
      D.send i x + D.back j x ≠ -D.back i y - D.send j y → ∀ v v' : ℝ,
      ((v = -D.back i z - D.send j z ∧ v' = -E.back i z - E.send j z) ∨
       (v = D.send i z - D.send j z ∧ v' = E.send i z - E.send j z) ∨
       (v = D.send i z + D.back j z ∧ v' = E.send i z + E.back j z)) →
      ∃ a b : ℝ, 0 < a ∧ E.send i x + E.back j x = a * (D.send i x + D.back j x) + b ∧
        -E.back i y - E.send j y = a * (-D.back i y - D.send j y) + b ∧ v' = a * v + b) :
    ColPairs D E := by
  intro i j hij
  apply calibrate (fun x => -D.back i x - D.send j x) (fun x => D.send i x - D.send j x)
    (fun x => D.send i x + D.back j x) (fun x => -E.back i x - E.send j x)
    (fun x => E.send i x - E.send j x) (fun x => E.send i x + E.back j x) third _ (cmp i j hij)
  intro x
  constructor <;> linarith [hd i x, hd j x]

/-- The same calibration for each pair of registers. -/
theorem RowPairs.of_triples [Nontrivial I] (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    (hd : D.Positive)
    (cmp : ∀ x y, x ≠ y → ∀ i j k, i ≠ j → k ≠ i → k ≠ j →
      D.send i x + D.back i y ≠ -D.back j x - D.send j y → ∀ v v' : ℝ,
      ((v = -D.back k x - D.send k y ∧ v' = -E.back k x - E.send k y) ∨
       (v = D.send k x - D.send k y ∧ v' = E.send k x - E.send k y) ∨
       (v = D.send k x + D.back k y ∧ v' = E.send k x + E.back k y)) →
      ∃ a b : ℝ, 0 < a ∧ E.send i x + E.back i y = a * (D.send i x + D.back i y) + b ∧
        -E.back j x - E.send j y = a * (-D.back j x - D.send j y) + b ∧ v' = a * v + b) :
    RowPairs D E :=
  ColPairs.of_triples (D := transpose D) (E := transpose E) third (fun x i => hd i x) cmp

/-- Matching every pair of threads up to an affine map forces one common scale
and one clock offset per thread and register. -/
theorem ColPairs.affine [Nontrivial I] [Nontrivial R] (h : ColPairs D E) (hd : D.Positive) :
    Affine D E := by
  obtain ⟨u, w, huw⟩ := exists_pair_ne I
  obtain ⟨z⟩ := (inferInstance : Nonempty R)
  obtain ⟨a, _, ha, base⟩ := h u w huw
  have row (x : R) : E.send u x + E.back u x = a * (D.send u x + D.back u x) := by
    obtain ⟨lo, mid, _⟩ := base x
    linarith
  let q := fun x => E.send u x - a * D.send u x
  have offsets (i : I) : ∃ b : ℝ, ∀ x, E.send i x = a * D.send i x + q x - b ∧
      E.back i x = a * D.back i x + b - q x := by
    by_cases hi : u = i
    · subst i
      refine ⟨0, fun x => ?_⟩
      unfold q
      constructor <;> linarith [row x]
    obtain ⟨c, b, _, pair⟩ := h u i hi
    have he : c = a := by
      apply mul_right_cancel₀ (hd u z).ne'
      obtain ⟨lo, mid, _⟩ := pair z
      linarith [row z]
    subst c
    refine ⟨b, fun x => ?_⟩
    obtain ⟨_, mid, high⟩ := pair x
    unfold q
    constructor <;> linarith
  choose p hp using offsets
  exact ⟨a, p, q, ha, hp⟩

/-- With pairs of registers the same argument exchanges the roles of
row and column offsets and reverses their signs. -/
theorem RowPairs.affine [Nontrivial I] [Nontrivial R] (h : RowPairs D E) (hd : D.Positive) :
    Affine D E := by
  obtain ⟨a, p, q, ha, he⟩ := ColPairs.affine (D := transpose D) (E := transpose E)
    h (fun x i => hd i x)
  refine ⟨a, fun i => -q i, fun x => -p x, ha, fun i x => ?_⟩
  have hw := he x i
  dsimp [transpose] at hw
  constructor <;> linarith

end PhysicalMemory.Fixed
