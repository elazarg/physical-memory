module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Labels on a grid in a cube

The combinatorial part of the Borsuk--Ulam theorem, which is Tucker's lemma in the form of Ky Fan. The cube `[-N,
N]^k` is cut into simplices. The points of the grid have labels in `Fin n × Bool`, read as `±1, …, ±n`. Modulo two we
count the simplices whose labels have distinct absolute values and alternating signs. Suppose that the labels on
opposite sides of the cubes are related as in `Labels`, and that neighboring points never have opposite labels
(`Compatible`). Then the count is one for every `k ≤ n`. But for `k = n` it is zero, since `n + 1` labels cannot have
distinct absolute values. So some neighboring points have opposite labels (`Labels.not_compatible`).

Copied and changed from `PaperLib/Topology/BorsukUlam/KuhnParity.lean` and `SphereLabeling.lean` in
<https://github.com/google-deepmind/formal-papers>, revision `a83cc06`, under the Apache License 2.0. The changes: the
labels are arbitrary functions on the grid that satisfy the conditions of `Labels`, and do not come from a map between
spheres.
-/

@[expose] public section

namespace PhysicalMemory.Parity

/-- `isBoolAlt b s` recursively checks whether `s : Fin m → Bool` alternates starting with `b`. -/
def isBoolAlt : {m : ℕ} → Bool → (Fin m → Bool) → Bool
  | 0, _, _ => true
  | _ + 1, b, s => (s 0 == b) && isBoolAlt (!b) (s ∘ Fin.succ)

/-- `boolAltZMod2 b s` is the `ZMod 2`-valued indicator of an alternating boolean sequence
starting with `b`. -/
def boolAltZMod2 {m : ℕ} (b : Bool) (s : Fin m → Bool) : ZMod 2 :=
  if isBoolAlt b s then 1 else 0

@[simp]
theorem isBoolAlt_zero (b : Bool) (s : Fin 0 → Bool) : isBoolAlt b s = true := rfl

/-- Recursive unfolding formula for `isBoolAlt` on `Fin (m + 1) → Bool`. -/
@[simp]
theorem isBoolAlt_succ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool) :
    isBoolAlt b s = ((s 0 == b) && isBoolAlt (!b) (s ∘ Fin.succ)) := rfl

/-- Negating every entry of `s : Fin m → Bool` flips the starting bit `b` of
`isBoolAlt`. -/
@[simp]
theorem isBoolAlt_not : ∀ {m : ℕ} (b : Bool) (s : Fin m → Bool),
    isBoolAlt b (fun i ↦ !(s i)) = isBoolAlt (!b) s
  | 0, _, _ => rfl
  | _ + 1, b, s => by
    have h0 : ((!s 0) == b) = (s 0 == !b) := by cases s 0 <;> cases b <;> rfl
    have htail : (fun i ↦ !(s i)) ∘ Fin.succ = fun i ↦ !((s ∘ Fin.succ) i) := rfl
    simp only [isBoolAlt, h0, htail, isBoolAlt_not (!b) (s ∘ Fin.succ), Bool.not_not]

/-- Negating every entry of `s : Fin m → Bool` flips the starting bit `b` of
`boolAltZMod2`. -/
@[simp]
theorem boolAltZMod2_not {m : ℕ} (b : Bool) (s : Fin m → Bool) :
    boolAltZMod2 b (fun i ↦ !(s i)) = boolAltZMod2 (!b) s := by
  simp [boolAltZMod2]

/-- On `Fin (m + 1) → Bool`, `boolAltZMod2 b s` equals `boolAltZMod2 (!b) (s ∘ Fin.succ)` when
`s 0 == b` and `0` otherwise. -/
theorem boolAltZMod2_succ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool) :
    boolAltZMod2 b s = if s 0 == b then boolAltZMod2 (!b) (s ∘ Fin.succ) else 0 := by
  unfold boolAltZMod2; rw [isBoolAlt_succ]; cases s 0 == b <;> rfl

/-- For any `s : Fin (m + 1) → Bool`, `boolAltZMod2 b s + boolAltZMod2 (!b) s` equals the sum over
`j : Fin (m + 1)` of `boolAltZMod2 b (s ∘ j.succAbove)` in `ZMod 2`. -/
theorem boolAltZMod2_add_not : ∀ {m : ℕ} (b : Bool) (s : Fin (m + 1) → Bool),
    boolAltZMod2 b s + boolAltZMod2 (!b) s =
      ∑ j : Fin (m + 1), boolAltZMod2 b (s ∘ j.succAbove)
  | 0, b, s => by
    rw [Fin.sum_univ_one]
    rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;>
      cases b <;> simp [boolAltZMod2, h0]
  | m + 1, b, s => by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero]
    have hsucc : ∀ j : Fin (m + 1),
        boolAltZMod2 b (s ∘ j.succ.succAbove) =
          if s 0 == b then boolAltZMod2 (!b) ((s ∘ Fin.succ) ∘ j.succAbove) else 0 := by
      intro j
      have h0 : (s ∘ j.succ.succAbove) 0 = s 0 := rfl
      have htail : (s ∘ j.succ.succAbove) ∘ Fin.succ = (s ∘ Fin.succ) ∘ j.succAbove := by
        ext i; simp [Function.comp]
      rw [boolAltZMod2_succ, h0, htail]
    simp_rw [hsucc]
    by_cases hb : s 0 == b
    · have hb' : (s 0 == !b) = false := by revert hb; cases s 0 <;> cases b <;> decide
      have lhs1 : boolAltZMod2 b s = boolAltZMod2 (!b) (s ∘ Fin.succ) := by
        simp [boolAltZMod2_succ, hb]
      have lhs2 : boolAltZMod2 (!b) s = 0 := by simp [boolAltZMod2_succ, hb']
      simp only [hb, ↓reduceIte, lhs1, lhs2, add_zero]
      have ih := boolAltZMod2_add_not (!b) (s ∘ Fin.succ)
      rw [Bool.not_not] at ih
      rw [← ih, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · have lhs1 : boolAltZMod2 b s = 0 := by simp [boolAltZMod2_succ, hb]
      have hb_false : (s 0 == b) = false := Bool.eq_false_iff.mpr hb
      have hb' : (s 0 == !b) = true := by revert hb_false; cases s 0 <;> cases b <;> decide
      have lhs2 : boolAltZMod2 (!b) s = boolAltZMod2 b (s ∘ Fin.succ) := by
        simp [boolAltZMod2_succ, hb']
      simp [hb, lhs1, lhs2]

/-- `labelAltZMod2 b τ` is the `ZMod 2`-valued indicator checking whether a tuple of signed labels
`τ : Fin m → Fin n × Bool` has pairwise distinct coordinates in `Fin n` whose signs, when sorted
in increasing order of coordinate, alternate starting with `b`. -/
def labelAltZMod2 {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) : ZMod 2 :=
  if Function.Injective (fun i ↦ (τ i).1) then
    boolAltZMod2 b (fun i ↦ (τ (Tuple.sort (fun j ↦ (τ j).1) i)).2)
  else
    0

/-- Negating the boolean signs in `τ : Fin m → Fin n × Bool` flips the starting bit `b` of
`labelAltZMod2`. -/
@[simp]
theorem labelAltZMod2_not {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool) :
    labelAltZMod2 b (fun i ↦ ((τ i).1, !(τ i).2)) = labelAltZMod2 (!b) τ := by
  unfold labelAltZMod2
  split_ifs with hinj
  · exact boolAltZMod2_not b _
  · rfl

/-- When the first-coordinate map `i ↦ (τ i).1` is not injective, `labelAltZMod2 b τ = 0`. -/
theorem labelAltZMod2_eq_zero_of_not_injective {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    (h : ¬ Function.Injective (fun i ↦ (τ i).1)) : labelAltZMod2 b τ = 0 := by
  simp [labelAltZMod2, h]

/-- When two distinct indices `i₁ ≠ i₂` share the same coordinate `(τ i₁).1 = (τ i₂).1`,
`labelAltZMod2 b τ = 0`. -/
theorem labelAltZMod2_eq_zero_of_apply_eq {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (heq : (τ i₁).1 = (τ i₂).1) : labelAltZMod2 b τ = 0 :=
  labelAltZMod2_eq_zero_of_not_injective b (fun hinj ↦ hne (hinj heq))

/-- By the Pigeonhole Principle (`n < n + 1`), every tuple `τ : Fin (n + 1) → Fin n × Bool` has
`labelAltZMod2 b τ = 0`. -/
@[simp]
theorem labelAltZMod2_succ_eq_zero {n : ℕ} (b : Bool) (τ : Fin (n + 1) → Fin n × Bool) :
    labelAltZMod2 b τ = 0 := by
  obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ (τ i).1)
    (by simp)
  exact labelAltZMod2_eq_zero_of_apply_eq b hne heq

/-- `labelAltZMod2 b` is invariant under permuting the vertex indices of `τ` by any
`π : Equiv.Perm (Fin m)`. -/
theorem labelAltZMod2_comp_perm {m n : ℕ} (b : Bool) (τ : Fin m → Fin n × Bool)
    (π : Equiv.Perm (Fin m)) : labelAltZMod2 b (τ ∘ π) = labelAltZMod2 b τ := by
  unfold labelAltZMod2
  by_cases hc : Function.Injective (fun i ↦ (τ i).1)
  · have hcπ : Function.Injective (fun i ↦ ((τ ∘ π) i).1) := hc.comp π.injective
    simp only [hcπ, hc, ↓reduceIte]
    let c : Fin m → Fin n := fun i ↦ (τ i).1
    have hsort : (c ∘ π) ∘ Tuple.sort (c ∘ π) = c ∘ Tuple.sort c :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hperm : π ∘ Tuple.sort (c ∘ π) = Tuple.sort c := hc.comp_left hsort
    exact congrArg (boolAltZMod2 b) (funext fun i ↦
      congrArg (fun j ↦ (τ j).2) (congrFun hperm i))
  · have hcπ : ¬ Function.Injective (fun i ↦ ((τ ∘ π) i).1) :=
      fun h ↦ hc fun i j hij ↦ π.symm.injective (h (by simpa using hij))
    simp only [hcπ, hc, ↓reduceIte]

/-- When `i ↦ (τ i).1` is monotone, `labelAltZMod2 b τ` reduces directly to `boolAltZMod2 b` on
`i ↦ (τ i).2` if `i ↦ (τ i).1` is injective and `0` otherwise. -/
theorem labelAltZMod2_of_monotone {m n : ℕ} (b : Bool) {τ : Fin m → Fin n × Bool}
    (hmono : Monotone (fun i ↦ (τ i).1)) :
    labelAltZMod2 b τ =
      if Function.Injective (fun i ↦ (τ i).1) then boolAltZMod2 b (fun i ↦ (τ i).2) else 0 := by
  unfold labelAltZMod2
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono]
  rfl

/-- In `ZMod 2`, a sum over a finite set `s` whose summand takes equal values at two distinct
elements `a ≠ b` in `s` and vanishes everywhere else equals `0`. -/
theorem sum_zmod2_eq_zero_of_pair {α : Type*} (s : Finset α) (f : α → ZMod 2)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hfab : f a = f b)
    (hother : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) : ∑ x ∈ s, f x = 0 := by
  classical
  have hsub : {a, b} ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact Finset.mem_singleton.mp hx ▸ hb
  rw [← Finset.sum_subset hsub (fun x hx hnot ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hother x hx hnot.1 hnot.2), Finset.sum_pair hab, hfab, CharTwo.add_self_eq_zero]

/-- For every permutation `σ : Equiv.Perm (Fin (m + 1))` and index `j : Fin (m + 1)`,
`(σ j).succAbove` differs from `σ ∘ j.succAbove` by precomposition with some
`e : Equiv.Perm (Fin m)`. -/
theorem exists_perm_succAbove_comp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    ∃ e : Equiv.Perm (Fin m), (σ j).succAbove = (σ ∘ j.succAbove) ∘ e := by
  let ρ : Equiv.Perm (Fin (m + 1)) := (σ j).cycleRange.symm.trans (σ.symm.trans j.cycleRange)
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  let e : Equiv.Perm (Fin m) := (Equiv.Perm.decomposeFin ρ).2
  have hdecomp : Equiv.Perm.decomposeFin.symm (0, e) = ρ := by
    have hp : (Equiv.Perm.decomposeFin ρ).1 = 0 := by
      have h1 := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin ρ).1 (Equiv.Perm.decomposeFin ρ).2
      rw [Prod.mk.eta, Equiv.symm_apply_apply, hρ0] at h1
      exact h1.symm
    rw [(Prod.ext hp.symm rfl : (0, e) = Equiv.Perm.decomposeFin ρ), Equiv.symm_apply_apply]
  refine ⟨e, ?_⟩
  ext i : 1
  have hi : ρ i.succ = (e i).succ := by
    rw [← hdecomp, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  simpa [ρ] using congrArg (fun x ↦ σ (j.cycleRange.symm x)) hi

/-- Precomposing a signed label tuple `τ : Fin (m + 1) → Fin n × Bool` with a permutation
`σ : Equiv.Perm (Fin (m + 1))` preserves the facet sum `∑ j, labelAltZMod2 b (τ ∘ j.succAbove)`. -/
theorem sum_labelAltZMod2_succAbove_comp_perm {m n : ℕ} (b : Bool)
    (τ : Fin (m + 1) → Fin n × Bool) (σ : Equiv.Perm (Fin (m + 1))) :
    (∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove)) =
      ∑ j : Fin (m + 1), labelAltZMod2 b ((τ ∘ σ) ∘ j.succAbove) := by
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨e, he⟩ := exists_perm_succAbove_comp σ j
  have hcomp : τ ∘ (σ j).succAbove = ((τ ∘ σ) ∘ j.succAbove) ∘ e := by rw [he]; rfl
  rw [hcomp, labelAltZMod2_comp_perm]

/-- For a signed label tuple `τ : Fin (m + 1) → Fin n × Bool` with monotone first coordinates and
no complementary label pairs, `labelAltZMod2 b τ + labelAltZMod2 (!b) τ` equals the sum of
`labelAltZMod2 b (τ ∘ j.succAbove)` over `j : Fin (m + 1)`. -/
theorem labelAltZMod2_add_not_of_monotone {m n : ℕ} (b : Bool) {τ : Fin (m + 1) → Fin n × Bool}
    (hmono : Monotone (fun i ↦ (τ i).1))
    (hcomp : ∀ i₁ i₂ : Fin (m + 1), (τ i₁).1 = (τ i₂).1 → (τ i₁).2 = (τ i₂).2) :
    labelAltZMod2 b τ + labelAltZMod2 (!b) τ =
      ∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) := by
  by_cases hinj : Function.Injective (fun i ↦ (τ i).1)
  · rw [labelAltZMod2_of_monotone b hmono, labelAltZMod2_of_monotone (!b) hmono]
    simp only [hinj, ↓reduceIte]
    have hfacet : ∀ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) =
        boolAltZMod2 b ((fun i ↦ (τ i).2) ∘ j.succAbove) := fun j ↦ by
      have hm_j : Monotone (fun i ↦ ((τ ∘ j.succAbove) i).1) :=
        hmono.comp (Fin.strictMono_succAbove j).monotone
      have hi_j : Function.Injective (fun i ↦ ((τ ∘ j.succAbove) i).1) :=
        hinj.comp Fin.succAbove_right_injective
      rw [labelAltZMod2_of_monotone b hm_j]
      simp only [hi_j, ↓reduceIte]; rfl
    simp_rw [hfacet]
    exact boolAltZMod2_add_not b (fun i ↦ (τ i).2)
  · have hnot_sm : ¬ StrictMono (fun i ↦ (τ i).1) := fun hsm ↦ hinj hsm.injective
    rw [Fin.strictMono_iff_lt_succ, not_forall] at hnot_sm
    obtain ⟨r, hr⟩ := hnot_sm
    have heq1 : (τ r.castSucc).1 = (τ r.succ).1 :=
      le_antisymm (hmono (Fin.castSucc_le_succ r)) (not_lt.mp hr)
    have heq : τ r.castSucc = τ r.succ := Prod.ext heq1 (hcomp _ _ heq1)
    rw [labelAltZMod2_eq_zero_of_not_injective b hinj,
      labelAltZMod2_eq_zero_of_not_injective (!b) hinj, add_zero]
    symm
    refine sum_zmod2_eq_zero_of_pair Finset.univ (fun j ↦ labelAltZMod2 b (τ ∘ j.succAbove))
      (Finset.mem_univ r.castSucc) (Finset.mem_univ r.succ) r.castSucc_lt_succ.ne ?_ ?_
    · congr 1; ext i : 1
      rcases lt_trichotomy i r with hlt | rfl | hgt
      · have h1 : i.castSucc < r.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        simp [Fin.succAbove_of_castSucc_lt _ _ h1,
          Fin.succAbove_of_castSucc_lt _ _ (h1.trans r.castSucc_lt_succ)]
      · simp [heq]
      · have h1 : r.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        simp [Fin.succAbove_of_le_castSucc _ _ h1,
          Fin.succAbove_of_le_castSucc _ _ (r.castSucc_lt_succ.le.trans h1)]
    · intro j _ hj1 hj2
      obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hj1.symm
      obtain ⟨i₂, hi₂⟩ := Fin.exists_succAbove_eq hj2.symm
      exact labelAltZMod2_eq_zero_of_apply_eq b
        (fun h ↦ r.castSucc_lt_succ.ne (hi₁ ▸ hi₂ ▸ congrArg j.succAbove h))
        (by simp [Function.comp, hi₁, hi₂, heq1])

/-- For any `(m + 1)`-tuple of signed labels `τ : Fin (m + 1) → Fin n × Bool` without complementary
pairs, `labelAltZMod2 b τ + labelAltZMod2 (!b) τ` equals the sum of `labelAltZMod2 b` over all
`m + 1` facets `τ ∘ j.succAbove` in `ZMod 2`. -/
theorem labelAltZMod2_add_not {m n : ℕ} (b : Bool) {τ : Fin (m + 1) → Fin n × Bool}
    (hcomp : ∀ i₁ i₂ : Fin (m + 1), (τ i₁).1 = (τ i₂).1 → (τ i₁).2 = (τ i₂).2) :
    labelAltZMod2 b τ + labelAltZMod2 (!b) τ =
      ∑ j : Fin (m + 1), labelAltZMod2 b (τ ∘ j.succAbove) := by
  let σ := Tuple.sort (fun i ↦ (τ i).1)
  have hmono : Monotone (fun i ↦ ((τ ∘ σ) i).1) := Tuple.monotone_sort (fun i ↦ (τ i).1)
  rw [← labelAltZMod2_comp_perm b τ σ, ← labelAltZMod2_comp_perm (!b) τ σ,
    sum_labelAltZMod2_succAbove_comp_perm b τ σ]
  exact labelAltZMod2_add_not_of_monotone b hmono (fun i₁ i₂ h ↦ hcomp _ _ h)

/-- `kuhnVertex b π i` is the `i`-th vertex (`i : Fin (k + 1)`) of the Kuhn `k`-simplex with
basepoint `b : Fin k → ℤ` and step-order permutation `π : Equiv.Perm (Fin k)`. -/
def kuhnVertex {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k)) (i : Fin (k + 1)) (c : Fin k) :
    ℤ :=
  b c + if (π c).val < i.val then 1 else 0

/-- Any two vertices of the same Kuhn `k`-simplex `(b, π)` differ by at most `1` in each
coordinate. -/
theorem abs_kuhnVertex_sub_le_one {k : ℕ} (b : Fin k → ℤ) (π : Equiv.Perm (Fin k))
    (i₁ i₂ : Fin (k + 1)) (c : Fin k) : |kuhnVertex b π i₁ c - kuhnVertex b π i₂ c| ≤ 1 := by
  rw [abs_le]; unfold kuhnVertex; split_ifs <;> omega

/-- Post-composing `π : Equiv.Perm (Fin (m + 1))` with the adjacent transposition
`Equiv.swap r.castSucc r.succ` leaves the interior facet `r.castSucc.succ.succAbove` of
`kuhnVertex b π` unchanged. -/
theorem kuhnVertex_swap_succAbove {m : ℕ} (b : Fin (m + 1) → ℤ)
    (π : Equiv.Perm (Fin (m + 1))) (r : Fin m) :
    kuhnVertex b (π.trans (Equiv.swap r.castSucc r.succ)) ∘ r.castSucc.succ.succAbove =
      kuhnVertex b π ∘ r.castSucc.succ.succAbove := by
  ext i c
  simp only [Function.comp_apply, kuhnVertex, Equiv.trans_apply, Equiv.swap_apply_def,
    Fin.succAbove]
  split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.lt_def] <;> omega

/-- Any `ZMod 2`-valued function on `Equiv.Perm (Fin (m + 1))` invariant under right-composition
with `Equiv.swap r.castSucc r.succ` sums to `0`. -/
theorem sum_perm_zmod2_eq_zero_of_swap {m : ℕ} (r : Fin m)
    (f : Equiv.Perm (Fin (m + 1)) → ZMod 2)
    (hf : ∀ π, f (π.trans (Equiv.swap r.castSucc r.succ)) = f π) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f π = 0 := by
  classical
  let P : Equiv.Perm (Fin (m + 1)) → Prop := fun π ↦ π.symm r.castSucc < π.symm r.succ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have heq : (∑ π ∈ Finset.univ.filter P, f π) =
      ∑ π ∈ Finset.univ.filter (fun π ↦ ¬ P π), f π := by
    refine Finset.sum_bij (fun π _ ↦ π.trans (Equiv.swap r.castSucc r.succ)) ?_ ?_ ?_
      (fun π _ ↦ (hf π).symm)
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [P] at hπ ⊢
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact asymm hπ.2
    · intro π₁ _ π₂ _ h
      simpa [Equiv.trans_assoc] using congrArg (fun σ ↦ σ.trans (Equiv.swap r.castSucc r.succ)) h
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨π.trans (Equiv.swap r.castSucc r.succ), ?_, by simp [Equiv.trans_assoc]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [P] at hπ ⊢
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne (not_lt.mp hπ.2) (π.symm.injective.ne r.castSucc_lt_succ.ne).symm
  rw [heq, CharTwo.add_self_eq_zero]

/-- Rotating `π : Equiv.Perm (Fin (m + 1))` by `finRotate (m + 1)` identifies the `Fin.succ` facet
of `(b, π.trans (finRotate (m + 1)))` with the `Fin.castSucc` facet of
`(b + Pi.single (π.symm (Fin.last m)) 1, π)`. -/
theorem kuhnVertex_finRotate_succ {m : ℕ} (b : Fin (m + 1) → ℤ) (π : Equiv.Perm (Fin (m + 1))) :
    kuhnVertex b (π.trans (finRotate (m + 1))) ∘ Fin.succ =
      kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘ Fin.castSucc := by
  ext i c
  simp only [Function.comp_apply, kuhnVertex, Equiv.trans_apply, Pi.add_apply, Fin.val_succ,
    Fin.val_castSucc]
  by_cases hc : c = π.symm (Fin.last m)
  · subst hc
    simp only [Equiv.apply_symm_apply, finRotate_last, Fin.val_zero, Pi.single_eq_same,
      Fin.val_last, Nat.succ_pos _, not_lt.mpr (Nat.le_of_lt_succ i.isLt), ↓reduceIte, add_zero]
  · have hne : π c ≠ Fin.last m := fun h ↦ hc (π.eq_symm_apply.mpr h)
    simp only [Pi.single_eq_of_ne hc, coe_finRotate_of_ne_last hne, add_zero]
    split_ifs <;> omega

/-- `permCastSucc π` embeds `Equiv.Perm (Fin m)` into `Equiv.Perm (Fin (m + 1))` by fixing
`Fin.last m` and acting via `Fin.castSucc` on `Fin m`. -/
def permCastSucc {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (π i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (π.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- `permCastSucc π` fixes `Fin.last m`. -/
@[simp]
theorem permCastSucc_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permCastSucc π (Fin.last m) = Fin.last m := by simp [permCastSucc]

/-- `permCastSucc π` acts on `i.castSucc` as `(π i).castSucc`. -/
@[simp]
theorem permCastSucc_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    permCastSucc π i.castSucc = (π i).castSucc := by simp [permCastSucc]

/-- `(permCastSucc π).symm` fixes `Fin.last m`. -/
@[simp]
theorem permCastSucc_symm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permCastSucc π).symm (Fin.last m) = Fin.last m := by simp [permCastSucc]

/-- `(permCastSucc π).symm` acts on `i.castSucc` as `(π.symm i).castSucc`. -/
@[simp]
theorem permCastSucc_symm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (permCastSucc π).symm i.castSucc = (π.symm i).castSucc := by simp [permCastSucc]

/-- The stabilizer embedding `permCastSucc : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1))` is
injective. -/
theorem permCastSucc_injective {m : ℕ} : Function.Injective (permCastSucc (m := m)) := fun _ _ h ↦ by
  ext i : 1; simpa using congrFun (congrArg DFunLike.coe h) i.castSucc

/-- Any permutation `π : Equiv.Perm (Fin (m + 1))` fixing `Fin.last m` sends `i.castSucc` into
`{0, ..., m - 1}`. -/
theorem val_apply_castSucc_lt {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : π (Fin.last m) = Fin.last m) (i : Fin m) : (π i.castSucc).val < m :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π i.castSucc).isLt)
    (Fin.val_ne_of_ne fun heq ↦ (Fin.castSucc_lt_last i).ne (π.injective (heq.trans h.symm)))

/-- Every permutation `π : Equiv.Perm (Fin (m + 1))` with `π.symm (Fin.last m) = Fin.last m` lies in
the image of `permCastSucc`. -/
theorem exists_permCastSucc_of_symm_last {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : π.symm (Fin.last m) = Fin.last m) :
    ∃ π' : Equiv.Perm (Fin m), permCastSucc π' = π := by
  have h' : π (Fin.last m) = Fin.last m := (π.symm_apply_eq.mp h).symm
  refine ⟨{ toFun := fun i ↦ ⟨(π i.castSucc).val, val_apply_castSucc_lt h' i⟩
            invFun := fun i ↦ ⟨(π.symm i.castSucc).val, val_apply_castSucc_lt h i⟩
            left_inv := fun i ↦ by ext; simp
            right_inv := fun i ↦ by ext; simp }, ?_⟩
  ext x; refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp [h']

/-- A `ZMod 2`-valued sum over `Equiv.Perm (Fin (m + 1))` whose summand vanishes whenever
`π.symm (Fin.last m) ≠ Fin.last m` reduces to a sum over `Equiv.Perm (Fin m)` along
`permCastSucc`. -/
theorem sum_perm_zmod2_eq_sum_permCastSucc {m : ℕ} (f : Equiv.Perm (Fin (m + 1)) → ZMod 2)
    (hf : ∀ π : Equiv.Perm (Fin (m + 1)), π.symm (Fin.last m) ≠ Fin.last m → f π = 0) :
    ∑ π : Equiv.Perm (Fin (m + 1)), f π = ∑ π' : Equiv.Perm (Fin m), f (permCastSucc π') := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ h ↦ permCastSucc_injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun π _ hnot ↦ hf π fun h ↦ hnot ?_).symm
  obtain ⟨π', rfl⟩ := exists_permCastSucc_of_symm_last h
  exact Finset.mem_image_of_mem permCastSucc (Finset.mem_univ π')

/-- Evaluating `kuhnVertex (Fin.snoc b' s) (permCastSucc π')` at `i.castSucc` slices at height `s`
as `Fin.snoc (kuhnVertex b' π' i) s`. -/
@[simp]
theorem kuhnVertex_snoc_permCastSucc {m : ℕ} (b' : Fin m → ℤ) (s : ℤ)
    (π' : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    kuhnVertex (Fin.snoc b' s) (permCastSucc π') i.castSucc = Fin.snoc (kuhnVertex b' π' i) s := by
  ext c; refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · simp [kuhnVertex, not_lt.mpr (Nat.le_of_lt_succ i.isLt)]
  · simp [kuhnVertex]

/-- Negating the `i`-th vertex of the Kuhn `m`-simplex `(b', π')` equals the `i.rev`-th vertex of
`(-b' - 1, π'.trans Fin.revPerm)`. -/
theorem neg_kuhnVertex_eq_rev {m : ℕ} (b' : Fin m → ℤ) (π' : Equiv.Perm (Fin m)) (i : Fin (m + 1)) :
    -kuhnVertex b' π' i = kuhnVertex (-b' - 1) (π'.trans Fin.revPerm) i.rev := by
  ext c
  simp only [Pi.neg_apply, kuhnVertex, Pi.sub_apply, Pi.one_apply, Equiv.trans_apply,
    Fin.revPerm_apply, Fin.val_rev]
  have h1 := (π' c).isLt; have h2 := i.isLt
  split_ifs <;> omega

/-- `cubeGrid k N` is the cubical grid `{-N, ..., N - 1}^k` of basepoints of Kuhn `k`-simplices
subdividing `[-N, N]^k`. -/
def cubeGrid (k : ℕ) (N : ℤ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico (-N) N)

/-- A point `b : Fin k → ℤ` belongs to `cubeGrid k N` if and only if `-N ≤ b c ∧ b c < N` for every
coordinate `c : Fin k`. -/
@[simp]
theorem mem_cubeGrid {k : ℕ} {N : ℤ} {b : Fin k → ℤ} :
    b ∈ cubeGrid k N ↔ ∀ c : Fin k, -N ≤ b c ∧ b c < N := by
  simp [cubeGrid]

/-- Slicing `cubeGrid (m + 1) N` along coordinate `c₀` decomposes a `ZMod 2` sum over
`cubeGrid (m + 1) N` into `cubeGrid m N` and `Finset.Ico (-N) N` via `c₀.insertNth`. -/
theorem sum_cubeGrid_insertNth {m : ℕ} (N : ℤ) (c₀ : Fin (m + 1)) (F : (Fin (m + 1) → ℤ) → ZMod 2) :
    ∑ b ∈ cubeGrid (m + 1) N, F b =
      ∑ b' ∈ cubeGrid m N, ∑ t ∈ Finset.Ico (-N) N, F (c₀.insertNth t b') := by
  rw [← Finset.sum_product_right']
  symm
  refine Finset.sum_bij' (fun p _ ↦ c₀.insertNth p.1 p.2) (fun b _ ↦ (b c₀, c₀.removeNth b))
    ?_ ?_ (fun p _ ↦ by ext <;> simp) (fun b _ ↦ Fin.insertNth_self_removeNth c₀ b)
    (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico, mem_cubeGrid] at hp ⊢
    exact fun c ↦ Fin.succAboveCases c₀ (by simpa using hp.1) (fun i ↦ by simpa using hp.2 i) c
  · intro b hb
    simp only [Finset.mem_product, Finset.mem_Ico, mem_cubeGrid] at hb ⊢
    exact ⟨hb c₀, fun i ↦ hb (c₀.succAbove i)⟩

/-- Adding `Pi.single c₀ 1` to `c₀.insertNth t b'` increments the inserted coordinate to `t + 1`. -/
theorem insertNth_add_single {m : ℕ} (c₀ : Fin (m + 1)) (t : ℤ) (b' : Fin m → ℤ) :
    c₀.insertNth (α := fun _ ↦ ℤ) t b' + Pi.single c₀ 1 =
      c₀.insertNth (α := fun _ ↦ ℤ) (t + 1) b' := by
  ext c; refine Fin.succAboveCases c₀ (by simp) (fun i ↦ by simp [Fin.succAbove_ne]) c

/-- For any `g : ℤ → ZMod 2` and `a ≤ b`, the telescoping sum
`∑ t ∈ Finset.Ico a b, (g t + g (t + 1))` in `ZMod 2` equals `g a + g b`. -/
theorem sum_Ico_zmod2_add_succ (g : ℤ → ZMod 2) {a b : ℤ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (g t + g (t + 1)) = g a + g b := by
  have haux : ∀ k : ℕ, ∑ t ∈ Finset.Ico a (a + k), (g t + g (t + 1)) = g a + g (a + k) := by
    intro k
    induction k with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ k ih =>
      have h1 : a + ↑(k + 1) = a + ↑k + 1 := by push_cast; ring
      have hIco : Finset.Ico a (a + ↑k + 1) = insert (a + ↑k) (Finset.Ico a (a + ↑k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, hIco, Finset.sum_insert (by simp), ih]
      generalize g a = x, g (a + ↑k) = y, g (a + ↑k + 1) = z
      revert x y z; decide
  have heq : b = a + (b - a).toNat := by omega
  rw [heq, haux]

/-- When `π : Equiv.Perm (Fin (m + 1))` satisfies `π.symm (Fin.last m) ≠ Fin.last m`, there is an
adjacent vertex pair `r.castSucc.castSucc` and `r.succ.castSucc` in the last facet whose initial
`m` coordinates under `kuhnVertex b π` coincide. -/
theorem exists_init_kuhnVertex_eq_of_symm_last_ne {m : ℕ} (b : Fin (m + 1) → ℤ)
    {π : Equiv.Perm (Fin (m + 1))} (hπ : π.symm (Fin.last m) ≠ Fin.last m) :
    ∃ r : Fin m, Fin.init (kuhnVertex b π r.castSucc.castSucc) =
      Fin.init (kuhnVertex b π r.succ.castSucc) := by
  have hne : π (Fin.last m) ≠ Fin.last m := fun h ↦ hπ (π.symm_apply_eq.mpr h.symm)
  have hlt : (π (Fin.last m)).val < m :=
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (π (Fin.last m)).isLt) (Fin.val_ne_of_ne hne)
  refine ⟨⟨(π (Fin.last m)).val, hlt⟩, ?_⟩
  ext j
  simp only [Fin.init, kuhnVertex, Fin.val_castSucc, Fin.val_succ]
  have hj := Fin.val_ne_of_ne (π.injective.ne (Fin.castSucc_lt_last j).ne)
  split_ifs <;> omega

/-- Inserting `s` at `Fin.last m` via `Fin.insertNth` agrees with `Fin.snoc b' s`. -/
theorem insertNth_last {m : ℕ} (s : ℤ) (b' : Fin m → ℤ) :
    (Fin.last m).insertNth (α := fun _ ↦ ℤ) s b' = Fin.snoc b' s := by
  ext c; refine Fin.lastCases ?_ (fun i ↦ ?_) c <;> simp

/-- The antipodal grid-and-permutation involution `(b', π') ↦ (-b' - 1, π'.trans Fin.revPerm)`
preserves double sums over `cubeGrid m N × Equiv.Perm (Fin m)`. -/
theorem sum_cubeGrid_perm_antipodal {m : ℕ} (N : ℤ)
    (G : (Fin m → ℤ) → Equiv.Perm (Fin m) → ZMod 2) :
    (∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), G (-b' - 1) (π'.trans Fin.revPerm)) =
      ∑ b' ∈ cubeGrid m N, ∑ π' : Equiv.Perm (Fin m), G b' π' := by
  have hmem : ∀ b' ∈ cubeGrid m N, -b' - 1 ∈ cubeGrid m N := fun b' hb' ↦ by
    rw [mem_cubeGrid] at hb' ⊢
    intro c; have := hb' c
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
  have hinv : ∀ b' : Fin m → ℤ, -(-b' - 1) - 1 = b' := fun b' ↦ by
    ext c; simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply]; omega
  refine Finset.sum_bij' (fun b' _ ↦ -b' - 1) (fun b' _ ↦ -b' - 1) hmem hmem
    (fun b' _ ↦ hinv b') (fun b' _ ↦ hinv b') fun b' _ ↦ ?_
  exact Fintype.sum_equiv
    { toFun := fun π' ↦ π'.trans Fin.revPerm
      invFun := fun π' ↦ π'.trans Fin.revPerm
      left_inv := fun π' ↦ by ext; simp
      right_inv := fun π' ↦ by ext; simp } _ _ (fun _ ↦ rfl)

/-- Labels for the grids of all dimensions `k ≤ n`. On the top of a cube they are those of the smaller cube, on the
bottom they are opposite to the labels of the opposite point, and over a point on the boundary of the smaller cube
they do not depend on the height. -/
structure Labels (n N : ℕ) where
  label (k : ℕ) : (Fin k → ℤ) → Fin n × Bool
  top {k : ℕ} (hk : k < n) (x : Fin k → ℤ) : label (k + 1) (Fin.snoc x (N : ℤ)) = label k x
  bot {k : ℕ} (hk : k < n) (x : Fin k → ℤ) :
    label (k + 1) (Fin.snoc x (-(N : ℤ))) = ((label k (-x)).1, !(label k (-x)).2)
  side {k : ℕ} (hk : k < n) (x : Fin k → ℤ) (hx : ∃ i, x i = -(N : ℤ) ∨ x i = N) (s t : ℤ) :
    label (k + 1) (Fin.snoc x s) = label (k + 1) (Fin.snoc x t)

namespace Labels

variable {n N : ℕ} (L : Labels n N)

/-- Neighboring points of the grid do not have opposite labels. -/
def Compatible (k : ℕ) : Prop :=
  ∀ x y : Fin k → ℤ, (∀ c, -(N : ℤ) ≤ x c ∧ x c ≤ N) → (∀ c, -(N : ℤ) ≤ y c ∧ y c ≤ N) → (∀ c, |x c - y c| ≤ 1) →
    (L.label k x).1 = (L.label k y).1 → (L.label k x).2 = (L.label k y).2

/-- The number of simplices with alternating labels, modulo two. -/
def count (k : ℕ) : ZMod 2 :=
  ∑ b ∈ cubeGrid k N, ∑ π : Equiv.Perm (Fin k),
    (labelAltZMod2 true (L.label k ∘ kuhnVertex b π) + labelAltZMod2 false (L.label k ∘ kuhnVertex b π))

theorem count_zero : L.count 0 = 1 := by
  have hmono : ∀ τ : Fin (0 + 1) → Fin n × Bool, Monotone (fun i ↦ (τ i).1) :=
    fun _ i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hinj : ∀ τ : Fin (0 + 1) → Fin n × Bool, Function.Injective (fun i ↦ (τ i).1) :=
    fun _ i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  have huniv : cubeGrid 0 N = Finset.univ := Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_cubeGrid.mpr fun c ↦ c.elim0
  rw [count, huniv, Fintype.sum_unique, Fintype.sum_unique,
    labelAltZMod2_of_monotone true (hmono _), labelAltZMod2_of_monotone false (hmono _)]
  simp only [hinj _, ↓reduceIte]
  exact (boolAltZMod2_add_not true _).trans (by simp [boolAltZMod2])

theorem count_self : L.count n = 0 := by simp [count]

theorem side_eq_zero {m : ℕ} (hm : m < n) (b : Bool) (b' : Fin m → ℤ) {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π.symm (Fin.last m) ≠ Fin.last m) {s : ℤ} (hs : s = -(N : ℤ) ∨ s = (N : ℤ)) :
    labelAltZMod2 b (L.label (m + 1) ∘
      kuhnVertex ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) s b') π ∘ Fin.castSucc) = 0 := by
  set c₀ := π.symm (Fin.last m)
  set x₀ := c₀.insertNth (α := fun _ ↦ ℤ) s b'
  obtain ⟨r, hr⟩ := exists_init_kuhnVertex_eq_of_symm_last_ne x₀ hπ
  refine labelAltZMod2_eq_zero_of_apply_eq b r.castSucc_lt_succ.ne ?_
  let d : Fin m := ⟨c₀.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ c₀.isLt) (Fin.val_ne_of_ne hπ)⟩
  have hd : d.castSucc = c₀ := Fin.ext rfl
  have hvc : Fin.init (kuhnVertex x₀ π r.castSucc.castSucc) d = s := by
    simp only [Fin.init, hd]
    simp [kuhnVertex, x₀, c₀, not_lt.mpr r.isLt.le]
  have h := L.side hm (Fin.init (kuhnVertex x₀ π r.castSucc.castSucc)) ⟨d, by rw [hvc]; exact hs⟩
    (kuhnVertex x₀ π r.castSucc.castSucc (Fin.last m)) (kuhnVertex x₀ π r.succ.castSucc (Fin.last m))
  rw [Fin.snoc_init_self, hr, Fin.snoc_init_self] at h
  exact congrArg Prod.fst h

theorem top_eq {m : ℕ} (hm : m < n) (b' : Fin m → ℤ) (π' : Equiv.Perm (Fin m)) :
    L.label (m + 1) ∘ kuhnVertex (Fin.snoc b' (N : ℤ)) (permCastSucc π') ∘ Fin.castSucc =
      L.label m ∘ kuhnVertex b' π' := by
  ext i : 1
  simp only [Function.comp_apply, kuhnVertex_snoc_permCastSucc, L.top hm]

theorem bot_eq {m : ℕ} (hm : m < n) (b' : Fin m → ℤ) (π' : Equiv.Perm (Fin m)) :
    labelAltZMod2 true (L.label (m + 1) ∘
        kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc) =
      labelAltZMod2 false (L.label m ∘ kuhnVertex (-b' - 1) (π'.trans Fin.revPerm)) := by
  set τ := L.label m ∘ kuhnVertex (-b' - 1) (π'.trans Fin.revPerm)
  have hpt : (L.label (m + 1) ∘ kuhnVertex (Fin.snoc b' (-(N : ℤ))) (permCastSucc π') ∘ Fin.castSucc) =
      fun i ↦ (((τ ∘ Fin.revPerm) i).1, !((τ ∘ Fin.revPerm) i).2) := by
    ext i : 1
    simp only [Function.comp_apply, kuhnVertex_snoc_permCastSucc, L.bot hm, neg_kuhnVertex_eq_rev, τ, Fin.revPerm_apply]
  rw [hpt, labelAltZMod2_not true (τ ∘ Fin.revPerm), Bool.not_true, labelAltZMod2_comp_perm false τ Fin.revPerm]

/-- The faces inside the cube cancel, and the last faces of the simplices remain. -/
theorem sum_faces {m : ℕ} (b : Fin (m + 1) → ℤ) :
    (∑ π : Equiv.Perm (Fin (m + 1)), ∑ j : Fin (m + 2),
        labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ j.succAbove)) =
      ∑ π : Equiv.Perm (Fin (m + 1)),
        (labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ Fin.castSucc) +
         labelAltZMod2 true (L.label (m + 1) ∘
           kuhnVertex (b + Pi.single (π.symm (Fin.last m)) 1) π ∘ Fin.castSucc)) := by
  have hsplit : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ j : Fin (m + 2), labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ j.succAbove)) =
        labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ Fin.succ) +
        ((∑ r : Fin m, labelAltZMod2 true
            (L.label (m + 1) ∘ kuhnVertex b π ∘ r.castSucc.succ.succAbove)) +
         labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ Fin.castSucc)) := fun π ↦ by
    rw [Fin.sum_univ_succ, Fin.succAbove_zero, Fin.sum_univ_castSucc, Fin.succ_last, Fin.succAbove_last]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hint : (∑ x : Fin m, ∑ y : Equiv.Perm (Fin (m + 1)),
      labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b y ∘ x.castSucc.succ.succAbove)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ sum_perm_zmod2_eq_zero_of_swap r _ fun π ↦ by rw [kuhnVertex_swap_succAbove]
  rw [hint, zero_add, add_comm]
  congr 1
  let erot : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun π ↦ π.trans (finRotate (m + 1))
      invFun := fun π ↦ π.trans (finRotate (m + 1)).symm
      left_inv := fun π ↦ by ext; simp
      right_inv := fun π ↦ by ext; simp }
  rw [← Fintype.sum_equiv erot _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  dsimp [erot]; rw [kuhnVertex_finRotate_succ]

theorem count_succ {m : ℕ} (hm : m < n) (hL : L.Compatible (m + 1)) : L.count (m + 1) = L.count m := by
  have hcomp : ∀ b ∈ cubeGrid (m + 1) N, ∀ π : Equiv.Perm (Fin (m + 1)), ∀ i₁ i₂ : Fin (m + 2),
      (L.label (m + 1) (kuhnVertex b π i₁)).1 = (L.label (m + 1) (kuhnVertex b π i₂)).1 →
        (L.label (m + 1) (kuhnVertex b π i₁)).2 = (L.label (m + 1) (kuhnVertex b π i₂)).2 := fun b hb π i₁ i₂ ↦ by
    have hmem : ∀ i : Fin (m + 2), ∀ c : Fin (m + 1),
        -(N : ℤ) ≤ kuhnVertex b π i c ∧ kuhnVertex b π i c ≤ N := fun i c ↦ by
      have hc := (mem_cubeGrid.mp hb) c
      simp only [kuhnVertex]; split_ifs <;> omega
    exact hL _ _ (hmem i₁) (hmem i₂) (abs_kuhnVertex_sub_le_one b π i₁ i₂)
  let A : (Fin (m + 1) → ℤ) → Equiv.Perm (Fin (m + 1)) → ZMod 2 :=
    fun b π ↦ labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ Fin.castSucc)
  have h1 : L.count (m + 1) = ∑ π : Equiv.Perm (Fin (m + 1)), ∑ b ∈ cubeGrid (m + 1) N,
      (A b π + A (b + Pi.single (π.symm (Fin.last m)) 1) π) := by
    rw [count]
    refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans Finset.sum_comm
    have hrow : ∀ π : Equiv.Perm (Fin (m + 1)),
        labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π) +
          labelAltZMod2 false (L.label (m + 1) ∘ kuhnVertex b π) =
        ∑ j : Fin (m + 2), labelAltZMod2 true (L.label (m + 1) ∘ kuhnVertex b π ∘ j.succAbove) :=
      fun π ↦ labelAltZMod2_add_not true (hcomp b hb π)
    simp_rw [hrow]
    exact L.sum_faces b
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ b ∈ cubeGrid (m + 1) N, (A b π + A (b + Pi.single (π.symm (Fin.last m)) 1) π)) =
        ∑ b' ∈ cubeGrid m N,
          (A ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (-(N : ℤ)) b') π +
           A ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) (N : ℤ) b') π) := fun π ↦ by
    rw [sum_cubeGrid_insertNth (N : ℤ) (π.symm (Fin.last m))]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    simp_rw [insertNth_add_single]
    exact sum_Ico_zmod2_add_succ
      (fun t ↦ A ((π.symm (Fin.last m)).insertNth (α := fun _ ↦ ℤ) t b') π) (by omega)
  rw [h1, Finset.sum_congr rfl fun π _ ↦ h2 π]
  rw [sum_perm_zmod2_eq_sum_permCastSucc _ fun π hπ ↦ Finset.sum_eq_zero fun b' _ ↦ by
    dsimp only [A]
    rw [L.side_eq_zero hm true b' hπ (Or.inl rfl), L.side_eq_zero hm true b' hπ (Or.inr rfl), add_zero]]
  dsimp only [A]
  simp_rw [permCastSucc_symm_last, insertNth_last]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, L.bot_eq hm, L.top_eq hm]
  rw [sum_cubeGrid_perm_antipodal (N : ℤ) (fun x x_1 ↦ labelAltZMod2 false (L.label m ∘ kuhnVertex x x_1)),
    add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_add_distrib.symm

theorem Compatible.of_succ {k : ℕ} (hk : k < n) (h : L.Compatible (k + 1)) : L.Compatible k := by
  intro x y hx hy hxy
  rw [← L.top hk x, ← L.top hk y]
  exact h _ _ (fun c ↦ Fin.lastCases (by simp) (fun i ↦ by simp [hx]) c)
    (fun c ↦ Fin.lastCases (by simp) (fun i ↦ by simp [hy]) c)
    (fun c ↦ Fin.lastCases (by simp) (fun i ↦ by simpa using hxy i) c)

theorem count_eq_one : ∀ {k : ℕ}, k ≤ n → L.Compatible k → L.count k = 1
  | 0, _, _ => L.count_zero
  | _ + 1, hk, h => (L.count_succ hk h).trans (count_eq_one (Nat.le_of_succ_le hk) (h.of_succ L hk))

/-- Tucker's lemma: there are neighboring points of the grid with opposite labels. -/
theorem not_compatible : ¬ L.Compatible n := fun h =>
  one_ne_zero ((L.count_eq_one le_rfl h).symm.trans L.count_self)

end Labels

end PhysicalMemory.Parity
