module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous bounds from nonnegative mixed moments

For bounded variables on a finite space, nonnegativity of all mixed
moments forces positive mass where every variable exceeds a prescribed
negative threshold. The lower bound is uniform in the space and law,
and quantitative in the number of variables. See LOCAL-STATES.md.
-/

@[expose] public section

namespace PhysicalMemory.Knowledge.Moments

open Finset

variable {I Ω : Type} [Fintype Ω]

/-- The product indexed by a list, allowing repeated variables. -/
noncomputable def monomial (X : I → Ω → ℝ) (l : List I) (z : Ω) : ℝ :=
  (l.map fun i ↦ X i z).prod

/-- Include moments of all degrees. The weights need not sum to one. -/
def Positive (w : Ω → ℝ) (X : I → Ω → ℝ) : Prop :=
  ∀ l, 0 ≤ ∑ z, w z * monomial X l z


/-- Total mass meeting all the thresholds at once. -/
noncomputable def mass (w : Ω → ℝ) (X : I → Ω → ℝ) (η : I → ℝ) (S : Finset I) : ℝ := by
  classical
  exact ∑ z, if ∀ i ∈ S, -η i ≤ X i z then w z else 0

variable {X : I → Ω → ℝ} {w : Ω → ℝ} {η : I → ℝ}

/-- Multiplication by a polynomial with nonnegative coefficients
keeps the moments nonnegative. Here we only need powers of 1+X. -/
private theorem tilt (mom : Positive w X) (i : I) (m : ℕ) :
    Positive (fun z ↦ w z * (1 + X i z) ^ m) X ∧
    ∑ z, w z ≤ ∑ z, w z * (1 + X i z) ^ m := by
  induction m with
  | zero => simpa using mom
  | succ m ih =>
    constructor
    · intro l
      refine le_trans (add_nonneg (ih.1 l) (ih.1 (i :: l))) ?_
      rw [← sum_add_distrib]
      refine le_of_eq (sum_congr rfl fun z _ ↦ ?_)
      simp only [monomial, List.map_cons, List.prod_cons, pow_succ]
      ring
    · refine le_trans (le_add_of_nonneg_right (ih.1 [i]) |>.trans' ih.2) ?_
      rw [← sum_add_distrib]
      refine le_of_eq (sum_congr rfl fun z _ ↦ ?_)
      simp only [monomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,pow_succ]
      ring

private noncomputable def weighted (w : Ω → ℝ) (X : I → Ω → ℝ) (m : I → ℕ)
    (S : Finset I) (z : Ω) : ℝ := w z * ∏ i ∈ S, (1 + X i z) ^ m i

variable {m : I → ℕ} {S : Finset I}

omit [Fintype Ω] in
private theorem weighted_insert [DecidableEq I] (i : I) (hi : i ∉ S) :
    weighted w X m (insert i S) =
      fun z ↦ weighted w X m S z * (1 + X i z) ^ m i := by
  funext z
  rw [weighted,prod_insert hi,weighted]
  ring

private theorem weight_all (mom : Positive w X) (m : I → ℕ) (S : Finset I) :
    Positive (weighted w X m S) X ∧ ∑ z, w z ≤ ∑ z, weighted w X m S z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have eq : weighted w X m ∅ = w := funext fun _ ↦ by simp [weighted]
    simpa [eq] using mom
  | @insert i S hi ih =>
    rw [weighted_insert i hi]
    have hp := tilt ih.1 i (m i)
    exact ⟨hp.1, ih.2.trans hp.2⟩

omit [Fintype Ω] in
private theorem wpos (hw : ∀ z, 0 ≤ w z) (low : ∀ i z, -1 ≤ X i z)
    (z : Ω) : 0 ≤ weighted w X m S z :=
  mul_nonneg (hw z) (prod_nonneg fun i _ ↦ pow_nonneg (by linarith [low i z]) _)

private theorem bad (mom : Positive w X) (hw : ∀ z, 0 ≤ w z)
    (low : ∀ i z, -1 ≤ X i z) (hη : ∀ i, η i ≤ 1) (i : I) (hi : i ∈ S) :
    (∑ z, if X i z < -η i then weighted w X m S z else 0) ≤
      (1 - η i) ^ m i * ∑ z, weighted w X m S z := by
  classical
  have h : weighted w X m S = fun z ↦ weighted w X m (S.erase i) z * (1 + X i z) ^ m i :=
    by simpa only [insert_erase hi] using
      (weighted_insert (w := w) (X := X) (m := m) i (notMem_erase i S))
  rw [h]
  have hm := tilt (weight_all mom m (S.erase i)).1 i (m i)
  have h₀ : 0 ≤ (1 - η i) ^ m i := pow_nonneg (by linarith [hη i]) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm.2 h₀)
  rw [mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [mul_comm ((1-η i)^m i)]
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [low i z]) (by linarith) _)
      (wpos hw low _)
  · exact mul_nonneg (wpos hw low _) h₀

/-- Simultaneous bounds by tilting every variable at once. With r variables
and a common positive threshold η, one can take all exponents of order
log(r+1) and keep at least half the tilted mass. -/
theorem joint (w : Ω → ℝ) (X : I → Ω → ℝ) (S : Finset I) (m : I → ℕ) (η : I → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hb : ∀ i z, -1 ≤ X i z ∧ X i z ≤ 1) (mom : Positive w X)
    (hη : ∀ i, η i ≤ 1) :
    (1 - ∑ i ∈ S, (1 - η i) ^ m i) * (∑ z, w z) ≤
      (2 : ℝ) ^ (∑ i ∈ S, m i) * mass w X η S := by
  classical
  have low (i : I) (z : Ω) := (hb i z).1
  let W := weighted w X m S
  have total : (∑ z, W z) ≤
      (2 : ℝ) ^ (∑ i ∈ S, m i) * mass w X η S +
        (∑ i ∈ S, (1 - η i) ^ m i) * (∑ z, W z) := by
    rw [sum_mul]
    refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun i hi ↦ bad mom hw low hη i hi))
    unfold mass
    rw [sum_comm (s := S),mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ ↦ ?_
    by_cases h : ∀ i ∈ S, -η i ≤ X i z
    · rw [ite_eq_left h,mul_comm]
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun i _ ↦ by
        split; exact wpos hw low z; exact le_rfl)
      rw [← prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun i _ ↦ pow_nonneg (by linarith [low i z]) _) (fun i _ ↦
        pow_le_pow_left₀ (by linarith [low i z]) (by linarith [(hb i z).2]) _)) (hw z)
    · rw [ite_eq_right h, mul_zero,zero_add]
      push Not at h
      obtain ⟨i,hi,he⟩ := h
      refine le_trans ?_ (single_le_sum (fun j _ ↦ by
        split; exact wpos hw low z; exact le_rfl) hi)
      rw [ite_eq_left he]
  by_cases he : 0 ≤ 1 - ∑ i ∈ S, (1 - η i) ^ m i
  · refine le_trans (mul_le_mul_of_nonneg_left (weight_all mom m S).2 he) ?_
    change (1 - _) * (∑ z, W z) ≤ _
    linarith only [total]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge he)
      (sum_nonneg fun z _ ↦ hw z)) (mul_nonneg (by positivity) (sum_nonneg fun z _ ↦ by
        split; exact hw z; exact le_rfl))

end PhysicalMemory.Knowledge.Moments
