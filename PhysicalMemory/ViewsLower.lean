module

public import PhysicalMemory.ViewsBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shattering the corners of a regular simplex and its centre

The construction of `notes/GEOMETRY.md`. For a proper nonempty subset
of corners, the direction of their sum distinguishes them from the
others. Moving the observation point along that ray decides whether
the delayed signal from the centre is visible too.
-/

@[expose] public section

namespace PhysicalMemory.Views

open Finset Real

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (d+1)

private theorem proper_view (hd : 2 ≤ d) (v : I → V) (h : ∀ i, ‖v i‖ = 1)
    (hg : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -(1 / (d : ℝ)))
    (S : Finset I) (hs : S.Nonempty) (hu : S ≠ univ) {r : ℝ} (hr : 0 < r) :
    ∃ y : V, ‖y‖ = r ∧ (∀ i ∈ S, dist (v i) y < √(1 + r^2)) ∧
      (∀ i ∉ S, √(1 + r^2) < dist (v i) y) := by
  let w := ∑ j ∈ S, v j
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hc : S.card ≤ d := by
    have := card_lt_card (ssubset_univ_iff.mpr hu)
    rw [card_univ, Fintype.card_fin] at this
    omega
  have pos (i : I) (hi : i ∈ S) : 0 < inner ℝ (v i) w := by
    have hlt : ((S.erase i).card : ℝ) < d := by
      exact_mod_cast (card_erase_lt_of_mem hi).trans_le hc
    unfold w
    rw [inner_sum, ← add_sum_erase _ _ hi, real_inner_self_eq_norm_sq, h, one_pow,
      sum_congr rfl (fun j hj => hg i j (ne_of_mem_erase hj).symm), sum_const, nsmul_eq_mul]
    rw [mul_neg, ← mul_div_assoc, mul_one]
    linarith [(div_lt_one hd').2 hlt]
  have neg (i : I) (hi : i ∉ S) : inner ℝ (v i) w < 0 := by
    unfold w
    rw [inner_sum, sum_congr rfl (fun j hj => hg i j (fun e => hi (e.symm ▸ hj))), sum_const,
      nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast card_pos.mpr hs) (neg_lt_zero.mpr (by positivity))
  have hw : 0 < ‖w‖ := by
    obtain ⟨i, hi⟩ := hs
    apply norm_pos_iff.mpr
    intro he
    have hp := pos i hi
    simp [he] at hp
  let a := r / ‖w‖
  have ha : 0 < a := div_pos hr hw
  have hy : ‖a • w‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, div_mul_cancel₀ _ hw.ne']
  refine ⟨a • w, hy, ?_, ?_⟩
  · intro i hi
    apply Real.lt_sqrt_of_sq_lt
    rw [dist_eq_norm, norm_sub_sq_real, h, hy, real_inner_smul_right]
    linarith [mul_pos ha (pos i hi)]
  · intro i hi
    rw [Real.sqrt_lt (by positivity) dist_nonneg, dist_eq_norm, norm_sub_sq_real, h, hy,
      real_inner_smul_right]
    linarith [mul_neg_of_pos_of_neg ha (neg i hi)]

private theorem only_corners (hd : 2 ≤ d) (v : I → V) (h : ∀ i, ‖v i‖ = 1)
    (hg : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -(1 / (d : ℝ))) :
    ∃ (T : ℝ) (y : V), T < 3/4 + ‖y‖ ∧ ∀ i, dist (v i) y < T := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hs : ‖(4 : ℝ) • v 0‖ = 4 := by norm_num [norm_smul, h]
  refine ⟨47/10, (4 : ℝ) • v 0, by rw [hs]; norm_num, fun i => ?_⟩
  have hl : -(1/2) ≤ inner ℝ (v i) (v 0) := by
    by_cases he : i = 0
    · rw [he, real_inner_self_eq_norm_sq, h]
      norm_num
    rw [hg _ _ he, neg_le_neg_iff, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsq : dist (v i) ((4 : ℝ) • v 0) ^ 2 < (47/10 : ℝ) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, h, hs, real_inner_smul_right]
    linarith
  nlinarith [dist_nonneg (x := v i) (y := (4 : ℝ) • v 0)]

/-- All views of the d+1 corners and a later central write have strict margins. -/
theorem corners (hd : 2 ≤ d) (v : Fin (d+1) → EuclideanSpace ℝ (Fin d))
    (h : ∀ i, ‖v i‖ = 1)
    (hg : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -(1 / (d : ℝ))) :
    Shattered (fun i : Option (Fin (d+1)) => i.elim (3/4) (fun _ => 0))
      (fun i => i.elim 0 v) := by
  classical
  intro U
  let S := univ.filter (fun i : I => some i ∈ U)
  have mem (i : I) : i ∈ S ↔ some i ∈ U := by simp [S]
  suffices ∃ (T : ℝ) (y : V), (none ∈ U → 3/4 + ‖y‖ < T) ∧ (none ∉ U → T < 3/4 + ‖y‖) ∧
      (∀ i ∈ S, dist (v i) y < T) ∧ (∀ i ∉ S, T < dist (v i) y) by
    obtain ⟨T, y, hit, miss, hit', miss'⟩ := this
    refine ⟨T, y, ?_, ?_⟩
    · rintro (_ | i) hi
      · simpa using hit hi
      · simpa using hit' i ((mem i).mpr hi)
    · rintro (_ | i) hi
      · simpa using miss hi
      · simpa using miss' i (mt (mem i).mp hi)
  by_cases hs : S.Nonempty
  · by_cases hu : S = univ
    · by_cases hc : none ∈ U
      · refine ⟨2, 0, by norm_num, fun hn => (hn hc).elim, fun i _ => ?_, ?_⟩
        · norm_num [h]
        · simp [hu]
      obtain ⟨T, y, ht, hy⟩ := only_corners hd v h hg
      exact ⟨T, y, fun h' => (hc h').elim, fun _ => ht, fun i _ => hy i, by simp [hu]⟩
    by_cases hc : none ∈ U
    · obtain ⟨y, hy, ht, hf⟩ := proper_view hd v h hg S hs hu (show (0 : ℝ) < 1/16 by norm_num)
      refine ⟨_, y, fun _ => ?_, fun hn => (hn hc).elim, ht, hf⟩
      rw [hy]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    · obtain ⟨y, hy, ht, hf⟩ := proper_view hd v h hg S hs hu (show (0 : ℝ) < 1 by norm_num)
      refine ⟨_, y, fun hn => (hc hn).elim, fun _ => ?_, ht, hf⟩
      rw [hy, Real.sqrt_lt' (by norm_num)]
      norm_num
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    by_cases hc : none ∈ U
    · exact ⟨7/8, 0, by norm_num, fun hn => (hn hc).elim, by simp [he], by norm_num [h]⟩
    · exact ⟨0, 0, fun h' => (hc h').elim, by norm_num, by simp [he], by norm_num [h]⟩

end PhysicalMemory.Views
