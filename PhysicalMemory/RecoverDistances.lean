module

public import PhysicalMemory.DisjointRatio
import PhysicalMemory.Ratio

/-!
# Recovering a configuration from comparisons

Use the same four-thread programs on every ordered choice of four
sites, with repetitions allowed. Equality of the answers is exactly
equality of all the distances up to a single scale. Neither configuration
needs to be injective, and the all-zero case is allowed.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

variable {I X Y : Type} [MetricSpace X] [Nonempty X] [MetricSpace Y] [Nonempty Y]

/-- Each query fixes the thread sites. All register positions remain free. -/
def Answer (f : I → X) (i j k l : I) (p q : ℕ) : Prop :=
  ∃ E : Execution (program p q) (World.rest X),
    E.line = ![f i, f j, f k, f l] ∧ E.Produces (fun _ => 1)

private theorem cuts {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ p q : ℕ, 0 < p → 0 < q → ((p : ℝ)/q < x ↔ (p : ℝ)/q < y)) :
    x = y := by
  have le {u v : ℝ} (hu : 0 ≤ u)
      (g : ∀ p q : ℕ, 0 < p → 0 < q → (p : ℝ)/q < v → (p : ℝ)/q < u) : v ≤ u := by
    by_contra! huv
    obtain ⟨w,hw,hw'⟩ := exists_between huv
    obtain ⟨p,q,hq,hp,hpq⟩ := Fixed.fraction (hu.trans_lt hw) hw'
    have hp' := (mul_pos (hu.trans_lt hw) hq).trans ((lt_div_iff₀ hq).mp hp)
    exact (hw.trans hp).asymm (g p q (by exact_mod_cast hp') (by exact_mod_cast hq) hpq)
  exact le_antisymm (le hy (fun p q hp hq => (h p q hp hq).mp))
    (le hx (fun p q hp hq => (h p q hp hq).mpr))

private theorem compare {x y : ℝ} (hx : 0 < x) {p q : ℕ} (hq : 0 < q) :
    (p : ℝ) * x < q * y ↔ (p : ℝ) / q < y / x := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hq) hx, mul_comm y]

theorem recover (f : I → X) (g : I → Y) :
    (∀ i j k l p q, 0 < p → 0 < q → (Answer f i j k l p q ↔ Answer g i j k l p q)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i j, dist (g i) (g j) = c * dist (f i) (f j) := by
  simp only [Answer]
  constructor
  · intro h
    have eq (i j k l : I) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :=
      (reads_metric_iff (f i) (f j) (f k) (f l) hp hq).symm.trans
        ((h i j k l p q hp hq).trans (reads_metric_iff _ _ _ _ hp hq))
    have pos (i j : I) : 0 < dist (f i) (f j) ↔ 0 < dist (g i) (g j) := by
      simpa using eq i i i j 1 1 one_pos one_pos
    by_cases ht : ∃ i j, 0 < dist (f i) (f j)
    · obtain ⟨i,j,hi⟩ := ht
      have hj := (pos i j).mp hi
      refine ⟨_, div_pos hj hi, fun k l => ?_⟩
      have ratio : dist (f k) (f l) / dist (f i) (f j) = dist (g k) (g l) / dist (g i) (g j) :=
        cuts (div_nonneg dist_nonneg hi.le) (div_nonneg dist_nonneg hj.le)
          (fun p q hp hq => (compare hi hq).symm.trans ((eq i j k l p q hp hq).trans (compare hj hq)))
      rw [div_mul_eq_mul_div, mul_comm, eq_div_iff hi.ne']
      exact ((div_eq_div_iff hi.ne' hj.ne').mp ratio).symm
    · refine ⟨1,one_pos,fun i j => ?_⟩
      have hf : ¬ 0 < dist (f i) (f j) := fun he => ht ⟨i,j,he⟩
      have hg := mt (pos i j).mpr hf
      rw [le_antisymm (le_of_not_gt hf) dist_nonneg, le_antisymm (le_of_not_gt hg) dist_nonneg,
        mul_zero]
  · rintro ⟨c,hc,h⟩ i j k l p q hp hq
    rw [reads_metric_iff _ _ _ _ hp hq, reads_metric_iff _ _ _ _ hp hq, h, h,
      mul_left_comm (p : ℝ), mul_left_comm (q : ℝ), mul_lt_mul_iff_right₀ hc]

end PhysicalMemory.DisjointRatio
