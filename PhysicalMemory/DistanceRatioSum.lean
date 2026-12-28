module

public import PhysicalMemory.FourPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adding the two kinds of round trip

The starts are grouped into p message trips and q link trips. The ends
use the same slots in the opposite grouping. Hence the sum of times
cancels, whether or not p and q are coprime.
-/

@[expose] public section

namespace PhysicalMemory.DistanceRatio

/-- The strict gains on all trips force a strict comparison of round trips. -/
theorem balance {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a : Fin (p+q) → ℝ) (R S : ℝ)
    (hm : ∀ i : Fin p, a (Fin.castAdd q i) + R < a (Fin.cast (Nat.add_comm q p) (Fin.natAdd q i)))
    (hl : ∀ j : Fin q, a (Fin.natAdd p j) - S < a (Fin.cast (Nat.add_comm q p) (Fin.castAdd p j))) :
    (p : ℝ) * R < (q : ℝ) * S := by
  have m := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (Fin p)).Nonempty from ⟨⟨0, hp⟩, Finset.mem_univ _⟩)
    (fun i _ => hm i)
  have l := Finset.sum_lt_sum_of_nonempty
    (show (Finset.univ : Finset (Fin q)).Nonempty from ⟨⟨0, hq⟩, Finset.mem_univ _⟩)
    (fun j _ => hl j)
  have h := (finCongr (Nat.add_comm q p)).sum_comp a
  rw [Fin.sum_univ_add, Fin.sum_univ_add a] at h
  simp only [finCongr_apply] at h
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at m l
  linarith

end PhysicalMemory.DistanceRatio
