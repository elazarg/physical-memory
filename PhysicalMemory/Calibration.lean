module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Affine calibration from complementary comparisons

In `notes/INVERSE.md` a fixed row or column gives three marked numbers.
Whenever the high and low anchors differ, a third mark can be calibrated
against them. The scale and offset obtained this way are independent of the
chosen marks, even if some triples have zero width.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

/-- Two different values determine the affine map on the third. -/
private theorem third_mark {x y z x' y' z' a b : ℝ} (hne : x ≠ y)
    (hx : x' = a*x+b) (hy : y' = a*y+b)
    (hc : ∃ c d : ℝ, 0 < c ∧ x' = c*x+d ∧ y' = c*y+d ∧ z' = c*z+d) :
    z' = a*z+b := by
  obtain ⟨c, d, _, hx', hy', hz⟩ := hc
  have he : c = a := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [mul_sub, mul_sub]
    linarith
  subst c
  linarith

/-- The calibration lemma for a family with at least two wide triples. -/
theorem calibrate_of_two {I : Type} (L g H L' g' H' : I → ℝ)
    (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    (h : ∀ i, L i ≤ H i)
    (wide : ∃ i j, i ≠ j ∧ L i < H i ∧ L j < H j)
    (cmp : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → H i ≠ L j → ∀ v v' : ℝ,
      ((v = L k ∧ v' = L' k) ∨ (v = g k ∧ v' = g' k) ∨ (v = H k ∧ v' = H' k)) →
        ∃ a b : ℝ, 0 < a ∧ H' i = a * H i + b ∧ L' j = a * L j + b ∧ v' = a * v + b) :
    ∃ a b : ℝ, 0 < a ∧ ∀ i, L' i = a*L i+b ∧ g' i = a*g i+b ∧ H' i = a*H i+b := by
  have anchors : ∃ i j, i ≠ j ∧ L i < H i ∧ L j < H j ∧ L j < H i := by
    obtain ⟨i, j, hij, hi, hj⟩ := wide
    rcases lt_or_ge (L j) (H i) with ht | ht
    · exact ⟨i, j, hij, hi, hj, ht⟩
    · exact ⟨j, i, hij.symm, hj, hi, (hi.trans_le ht).trans hj⟩
  obtain ⟨i, j, hij, hi, hj, hji⟩ := anchors
  obtain ⟨k, hki, hkj⟩ := third i j
  obtain ⟨a, b, ha, ehi, elj, _⟩ :=
    cmp i j k hij hki hkj hji.ne' (g k) (g' k) (.inr (.inl ⟨rfl, rfl⟩))
  let aligned (s : I) := L' s = a*L s+b ∧ g' s = a*g s+b ∧ H' s = a*H s+b
  have align {p q : I} (hpq : p ≠ q) (hne : H p ≠ L q)
      (ep : H' p = a*H p+b) (eq : L' q = a*L q+b)
      (s : I) (hsp : s ≠ p) (hsq : s ≠ q) : aligned s := by
    have test := cmp p q s hpq hsp hsq hne
    exact ⟨third_mark hne ep eq (test _ _ (.inl ⟨rfl, rfl⟩)),
      third_mark hne ep eq (test _ _ (.inr (.inl ⟨rfl, rfl⟩))),
      third_mark hne ep eq (test _ _ (.inr (.inr ⟨rfl, rfl⟩)))⟩
  have rest := align hij hji.ne' ehi elj
  obtain ⟨elk, _, ehk⟩ := rest k hki hkj
  -- Exchange one anchor at a time with the third triple. Both exchanges
  -- can fail only if that triple has its endpoints in the wrong order.
  have both : aligned i ∧ aligned j := by
    by_cases e : H i = L k
    · have hki' : L i < H k := hi.trans_le (e.le.trans (h k))
      have hkj' : L j < H k := hji.trans_le (e.le.trans (h k))
      have ai := align hkj hkj'.ne' ehk elj i hki.symm hij
      exact ⟨ai, align hki hki'.ne' ehk ai.1 j hkj.symm hij.symm⟩
    · have aj := align hki.symm e ehi elk j hij.symm hkj.symm
      by_cases f : H k = L j
      · have hkj' : L k < H j := ((h k).trans f.le).trans_lt hj
        exact ⟨align hkj.symm hkj'.ne' aj.2.2 elk i hij hki.symm, aj⟩
      · exact ⟨align hkj f ehk elj i hki.symm hij, aj⟩
  refine ⟨a, b, ha, fun s => ?_⟩
  by_cases hsi : s = i
  · exact hsi.symm ▸ both.1
  by_cases hsj : s = j
  · exact hsj.symm ▸ both.2
  exact rest s hsi hsj

/-- With positive round trips, every triple has positive width. -/
theorem calibrate {I : Type} [Nontrivial I] (L g H L' g' H' : I → ℝ)
    (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j)
    (h : ∀ i, L i < g i ∧ g i < H i)
    (cmp : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → H i ≠ L j → ∀ v v' : ℝ,
      ((v = L k ∧ v' = L' k) ∨ (v = g k ∧ v' = g' k) ∨ (v = H k ∧ v' = H' k)) →
        ∃ a b : ℝ, 0 < a ∧ H' i = a * H i + b ∧ L' j = a * L j + b ∧ v' = a * v + b) :
    ∃ a b : ℝ, 0 < a ∧ ∀ i, L' i = a*L i+b ∧ g' i = a*g i+b ∧ H' i = a*H i+b := by
  have width (i : I) : L i < H i := (h i).1.trans (h i).2
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  exact calibrate_of_two L g H L' g' H' third (fun i => (width i).le)
    ⟨i, j, hij, width i, width j⟩ cmp

end PhysicalMemory.Fixed
