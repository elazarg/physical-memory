module

public import PhysicalMemory.Free
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subsets as events of Euclidean space

The nonempty proper subsets of a set with `d + 2` elements, ordered by inclusion, do not occur over `ℝᵈ`. For the
plane this is a theorem of Sidney, Sidney and Urrutia on discs, and part of Proposition 7.4 of the memory paper.
-/

@[expose] public section

namespace PhysicalMemory

open Finset

/-- The nonempty proper subsets of `{0, …, n - 1}`. -/
abbrev Middle (n : ℕ) := {S : Finset (Fin n) // S.Nonempty ∧ S ≠ univ}

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Vectors between events, as a time and a displacement. They are dependent if there are more than `d + 1`. -/
theorem exists_relation (τ : Fin (d + 2) → ℝ) (ξ : Fin (d + 2) → E) :
    ∃ c : Fin (d + 2) → ℝ, ∑ l, c l * τ l = 0 ∧ ∑ l, c l • ξ l = 0 ∧ ∃ l, c l ≠ 0 := by
  have h : ¬ LinearIndependent ℝ fun l => (τ l, ξ l) := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨c, h1, h2⟩ := Fintype.not_linearIndependent_iff.1 h
  refine ⟨c, ?_, ?_, h2⟩
  · simpa [Prod.fst_sum] using congrArg Prod.fst h1
  · simpa [Prod.snd_sum] using congrArg Prod.snd h1

theorem not_occursOver_euclidean (hd : 0 < d) :
    ¬ OccursOver E fun S T : Middle (d + 2) => S.1 ⊂ T.1 := by
  rintro ⟨t, x, h1, h2⟩
  have hcard : ∀ l : Fin (d + 2), ({l} : Finset (Fin (d + 2))).card < ({l}ᶜ : Finset (Fin (d + 2))).card := by
    intro l; rw [card_compl, card_singleton, Fintype.card_fin]; omega
  -- the subsets with one element, and their complements
  let p : Fin (d + 2) → Middle (d + 2) := fun l => ⟨{l}, singleton_nonempty l, fun h => by
    have := congrArg Finset.card h
    rw [card_singleton, card_univ, Fintype.card_fin] at this; omega⟩
  let q : Fin (d + 2) → Middle (d + 2) := fun l => ⟨{l}ᶜ, card_pos.1 ((Nat.zero_le _).trans_lt (hcard l)),
    fun h => by have := h ▸ mem_univ l; simp at this⟩
  have hinc : ∀ {S T : Middle (d + 2)}, ¬ S.1 ⊆ T.1 → ¬ T.1 ⊆ S.1 → |t T - t S| < dist (x S) (x T) :=
    fun {S T} h h' => h2 S T (by rintro rfl; exact h subset_rfl) (fun h'' => h h''.1) fun h'' => h' h''.1
  have hsub : ∀ {S T : Middle (d + 2)}, S.1 ⊆ T.1 → dist (x S) (x T) ≤ t T - t S := fun {S T} h => by
    by_cases hST : S = T
    · subst hST; simp
    · exact (h1 S T (h.ssubset_of_ne fun h => hST (Subtype.ext h))).le
  -- the squared interval
  let I : Middle (d + 2) → Middle (d + 2) → ℝ := fun S T => dist (x S) (x T) ^ 2 - (t T - t S) ^ 2
  have hIneg : ∀ {S T}, S.1 ⊆ T.1 → I S T ≤ 0 ∧ I T S ≤ 0 := fun {S T} h => by
    have h3 := hsub h
    have h4 := dist_nonneg (x := x S) (y := x T)
    have h5 : dist (x S) (x T) ^ 2 ≤ (t T - t S) ^ 2 := pow_le_pow_left₀ h4 h3 2
    constructor <;> simp only [I]
    · linarith
    · rw [dist_comm]; linarith [sub_sq_comm (t T) (t S)]
  have hIpos : ∀ {S T}, ¬ S.1 ⊆ T.1 → ¬ T.1 ⊆ S.1 → 0 < I S T := fun {S T} h h' => by
    have h3 := pow_lt_pow_left₀ (hinc h h') (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h3
    exact sub_pos.2 h3
  let h : Fin (d + 2) → Middle (d + 2) → ℝ := fun l S => I (p l) S - I (q l) S
  have hin : ∀ l S, l ∈ S.1 → h l S < 0 := fun l S hl => by
    have h3 : ¬ (q l).1 ⊆ S.1 := fun h' => S.2.2 (eq_univ_of_forall fun m => by
      by_cases hm : m = l
      · exact hm ▸ hl
      · exact h' (mem_compl.2 (by simpa using hm)))
    have h4 : ¬ S.1 ⊆ (q l).1 := fun h' => by have := h' hl; simp [q] at this
    have := (hIneg (S := p l) (T := S) (singleton_subset_iff.2 hl)).1
    have := hIpos h3 h4
    simp only [h]; linarith
  have hout : ∀ l S, l ∉ S.1 → 0 < h l S := fun l S hl => by
    have h3 : ¬ (p l).1 ⊆ S.1 := fun h' => hl (singleton_subset_iff.1 h')
    have h4 : ¬ S.1 ⊆ (p l).1 := fun h' => by
      obtain ⟨m, hm⟩ := S.2.1
      have : m = l := mem_singleton.1 (h' hm)
      exact hl (this ▸ hm)
    have h5 : S.1 ⊆ (q l).1 := fun m hm => mem_compl.2 (by
      rw [mem_singleton]; rintro rfl; exact hl hm)
    have := (hIneg h5).2
    have := hIpos h3 h4
    simp only [h]; linarith
  obtain ⟨c, hτ, hξ, l₀, hl₀⟩ := exists_relation (fun l => t (q l) - t (p l)) fun l => x (q l) - x (p l)
  -- the combination of the functions `h l` is constant, because each is affine
  have hconst : ∀ S T, ∑ l, c l * h l S = ∑ l, c l * h l T := by
    have key : ∀ S, ∑ l, c l * h l S =
        ∑ l, c l * (‖x (p l)‖ ^ 2 - ‖x (q l)‖ ^ 2 - t (p l) ^ 2 + t (q l) ^ 2) := by
      intro S
      have h3 : ∀ l, c l * h l S = c l * (‖x (p l)‖ ^ 2 - ‖x (q l)‖ ^ 2 - t (p l) ^ 2 + t (q l) ^ 2) +
          2 * inner ℝ (c l • (x (q l) - x (p l))) (x S) - 2 * t S * (c l * (t (q l) - t (p l))) := fun l => by
        simp only [h, I, dist_eq_norm]
        rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, inner_sub_left]
        ring
      rw [sum_congr rfl fun l _ => h3 l, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_inner,
        hξ, hτ]
      simp
    exact fun S T => (key S).trans (key T).symm
  -- there is no relation with nonnegative coefficients
  have hpos : ∀ c : Fin (d + 2) → ℝ, ∑ l, c l * (t (q l) - t (p l)) = 0 → ∑ l, c l • (x (q l) - x (p l)) = 0 →
      (∀ l, 0 ≤ c l) → ∀ m, 0 < c m → False := by
    intro c hτ hξ hc m hm
    have hself : |t (q m) - t (p m)| < ‖x (q m) - x (p m)‖ := by
      rw [← dist_eq_norm, dist_comm]
      refine hinc (fun h' => ?_) fun h' => ?_
      · have := h' (mem_singleton_self m); simp [q] at this
      · exact absurd (card_le_card h') (hcard m).not_ge
    -- for `l ≠ m` both differences go from an event to a later one
    let a : Fin (d + 2) → ℝ := fun l => (t (q l) - t (p m)) + (t (q m) - t (p l))
    let b : Fin (d + 2) → E := fun l => (x (q l) - x (p m)) + (x (q m) - x (p l))
    have hab : ∀ l, l ≠ m → ‖b l‖ < a l := fun l hl => by
      have h3 : ∀ {l m : Fin (d + 2)}, l ≠ m → ‖x (q l) - x (p m)‖ < t (q l) - t (p m) := fun {l m} hl => by
        rw [← dist_eq_norm, dist_comm]
        refine h1 _ _ (lt_of_le_of_ne ?_ fun h' => ?_)
        · exact singleton_subset_iff.2 (mem_compl.2 (by simpa using hl.symm))
        · have h4 : ({m} : Finset (Fin (d + 2))) = {l}ᶜ := h'
          have h5 := hcard l
          rw [← h4, card_singleton, card_singleton] at h5; omega
      exact (norm_add_le _ _).trans_lt (add_lt_add (h3 hl) (h3 hl.symm))
    let s := univ.erase m
    have hs : ∀ l ∈ s, l ≠ m := fun l hl => ne_of_mem_erase hl
    have hτ' : ∑ l ∈ s, c l * (t (q l) - t (p l)) = - (c m * (t (q m) - t (p m))) := by
      rw [← add_sum_erase _ _ (mem_univ m)] at hτ; linarith
    have hξ' : ∑ l ∈ s, c l • (x (q l) - x (p l)) = - (c m • (x (q m) - x (p m))) := by
      rw [← add_sum_erase _ _ (mem_univ m)] at hξ; exact (neg_eq_of_add_eq_zero_right hξ).symm
    have ha : ∑ l ∈ s, c l * a l = (∑ l ∈ s, c l - c m) * (t (q m) - t (p m)) := by
      have h3 : ∀ l ∈ s, c l * a l = c l * (t (q l) - t (p l)) + c l * (t (q m) - t (p m)) := fun l _ => by
        simp only [a]; ring
      rw [sum_congr rfl h3, sum_add_distrib, hτ', ← sum_mul]; ring
    have hb : ∑ l ∈ s, c l • b l = (∑ l ∈ s, c l - c m) • (x (q m) - x (p m)) := by
      have h3 : ∀ l ∈ s, c l • b l = c l • (x (q l) - x (p l)) + c l • (x (q m) - x (p m)) := fun l _ => by
        simp only [b]; rw [← smul_add]; congr 1; abel
      rw [sum_congr rfl h3, sum_add_distrib, hξ', ← sum_smul, sub_smul]; abel
    have h3 : ∑ l ∈ s, c l * a l ≤ ‖∑ l ∈ s, c l • b l‖ := by
      rw [ha, hb, norm_smul, Real.norm_eq_abs]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hself.le (abs_nonneg _)
    have h4 : ‖∑ l ∈ s, c l • b l‖ ≤ ∑ l ∈ s, c l * ‖b l‖ := (norm_sum_le _ _).trans (sum_le_sum fun l _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc l)])
    by_cases hz : ∃ l ∈ s, 0 < c l
    · obtain ⟨l, hl, hcl⟩ := hz
      have h5 : ∑ l ∈ s, c l * ‖b l‖ < ∑ l ∈ s, c l * a l := sum_lt_sum
        (fun l hl => mul_le_mul_of_nonneg_left (hab l (hs l hl)).le (hc l))
        ⟨l, hl, mul_lt_mul_of_pos_left (hab l (hs l hl)) hcl⟩
      exact absurd (h3.trans h4) h5.not_ge
    · have h5 : ∀ l ∈ s, c l = 0 := fun l hl => le_antisymm (not_lt.1 fun h' => hz ⟨l, hl, h'⟩) (hc l)
      rw [sum_congr rfl fun l hl => by rw [h5 l hl, zero_smul], sum_const_zero] at hξ'
      have h6 := (smul_eq_zero.1 (neg_eq_zero.1 hξ'.symm)).resolve_left hm.ne'
      rw [h6, norm_zero] at hself
      exact hself.not_ge (abs_nonneg _)
  by_cases hP : ∃ l, 0 < c l
  · by_cases hN : ∃ l, c l < 0
    · -- both signs occur
      obtain ⟨m, hm⟩ := hP
      obtain ⟨n, hn⟩ := hN
      let S : Middle (d + 2) := ⟨univ.filter fun l => 0 < c l, ⟨m, by simpa using hm⟩, fun h' => by
        have := h' ▸ mem_univ n; simp at this; linarith⟩
      let T : Middle (d + 2) := ⟨univ.filter fun l => c l < 0, ⟨n, by simpa using hn⟩, fun h' => by
        have := h' ▸ mem_univ m; simp at this; linarith⟩
      have h3 : ∑ l, c l * h l S < 0 := by
        refine sum_neg' (fun l _ => ?_) ⟨m, mem_univ m, mul_neg_of_pos_of_neg hm (hin m S (by simpa [S] using hm))⟩
        by_cases hl : 0 < c l
        · exact (mul_neg_of_pos_of_neg hl (hin l S (by simpa [S] using hl))).le
        · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hl) (hout l S (by simpa [S] using hl)).le
      have h4 : 0 < ∑ l, c l * h l T := by
        refine sum_pos' (fun l _ => ?_) ⟨n, mem_univ n, mul_pos_of_neg_of_neg hn (hin n T (by simpa [T] using hn))⟩
        by_cases hl : c l < 0
        · exact (mul_pos_of_neg_of_neg hl (hin l T (by simpa [T] using hl))).le
        · exact mul_nonneg (not_lt.1 hl) (hout l T (by simpa [T] using hl)).le
      exact absurd (hconst S T) (h3.trans h4).ne
    · obtain ⟨m, hm⟩ := hP
      exact hpos c hτ hξ (fun l => not_lt.1 fun h' => hN ⟨l, h'⟩) m hm
  · refine hpos (fun l => - c l) ?_ ?_ (fun l => neg_nonneg.2 (not_lt.1 fun h' => hP ⟨l, h'⟩)) l₀
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h' => hP ⟨l₀, h'⟩) hl₀))
    · simp only [neg_mul, sum_neg_distrib]; rw [hτ, neg_zero]
    · simp only [neg_smul, sum_neg_distrib]; rw [hξ, neg_zero]

end PhysicalMemory
