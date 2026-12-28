module

public import PhysicalMemory.FourPoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adding round trips on disjoint pairs

Each sequence of visits telescopes. The outward message and the return
link contribute opposite copies of the same directed delay.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

/-- The two strict inequalities joining the pairs suffice even when one
of the sequences is empty. -/
theorem balance {p q : ℕ} (a : Fin (p+1) → ℝ) (c : Fin (q+1) → ℝ) (R S d : ℝ)
    (hm : ∀ i : Fin p, a i.castSucc + R < a i.succ)
    (hl : ∀ j : Fin q, c j.succ - S < c j.castSucc)
    (hac : a (Fin.last p) + d < c (Fin.last q)) (hca : c 0 < a 0 + d) :
    (p : ℝ) * R < (q : ℝ) * S := by
  have m := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hm i).le)
  have l := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hl j).le)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at m l
  linarith only [m, l, hac, hca, Fin.sum_univ_castSucc a, Fin.sum_univ_succ a,
    Fin.sum_univ_castSucc c, Fin.sum_univ_succ c]

end PhysicalMemory.DisjointRatio
