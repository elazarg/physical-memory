module

public import PhysicalMemory.LocalCAT

/-!
# Distances between two midpoints in a comparison ball

Comparison with the centre keeps every dividing point inside the ball.
The induced metric therefore satisfies the quadrilateral inequality.
Using that inequality in two orientations gives the squared estimate
with a length correction, and convexity of the distance.
-/

@[expose] public section

namespace PhysicalMemory.CATOn

open Metric Set

variable {X : Type} [MetricSpace X] {p a b c d m n : X} {r : ℝ}

theorem divides_mem (h : CATOn (ball p r)) (ha : a ∈ ball p r) (hb : b ∈ ball p r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : Divides a b t m) : m ∈ ball p r := by
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp ha)
  have ha' := (sq_lt_sq₀ dist_nonneg hr.le).mpr (mem_ball.mp ha)
  have hb' := (sq_lt_sq₀ dist_nonneg hr.le).mpr (mem_ball.mp hb)
  apply mem_ball.mpr
  apply (sq_lt_sq₀ dist_nonneg hr.le).mp
  refine lt_of_le_of_lt ?_ (max_lt ha' hb')
  have u := sub_nonneg.mpr ht.2
  have A := mul_le_mul_of_nonneg_left (le_max_left (dist a p ^ 2) (dist b p ^ 2)) u
  have B := mul_le_mul_of_nonneg_left (le_max_right (dist a p ^ 2) (dist b p ^ 2)) ht.1
  have C := mul_nonneg (mul_nonneg ht.1 u) (sq_nonneg (dist a b))
  linarith only [h a ha b hb p (mem_ball_self hr) t ht m hm, A, B, C]

theorem comparison (h : CATOn (ball p r)) (paths : ShortestPaths X) :
    CATZeroComparison (ball p r) := by
  intro a b t ht ht'
  obtain ⟨m, hm⟩ := paths.exists_divides a.val b.val ⟨ht, ht'⟩
  exact ⟨⟨m, h.divides_mem a.property b.property ⟨ht, ht'⟩ hm⟩,
    fun u => h _ a.property _ b.property _ u.property t ⟨ht, ht'⟩ m hm⟩

theorem quadrilateral (h : CATOn (ball p r)) (paths : ShortestPaths X)
    (ha : a ∈ ball p r) (hb : b ∈ ball p r) (hc : c ∈ ball p r) (hd : d ∈ ball p r) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a d ^ 2 + dist b c ^ 2 + 2 * dist a b * dist c d :=
  (h.comparison paths).quadrilateral ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩

private theorem mid_pair (h : CATOn (ball p r))
    (ha : a ∈ ball p r) (hb : b ∈ ball p r) (hc : c ∈ ball p r) (hd : d ∈ ball p r)
    (hm : Divides a b (1/2) m) (hn : Divides c d (1/2) n) :
    4 * dist m n ^ 2 + dist a b ^ 2 + dist c d ^ 2 ≤
      dist a c ^ 2 + dist b d ^ 2 + dist a d ^ 2 + dist b c ^ 2 := by
  have half : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hmn := h c hc d hd m (h.divides_mem ha hb half hm) _ half n hn
  rw [dist_comm n m, dist_comm c m, dist_comm d m] at hmn
  linarith only [hmn, h a ha b hb c hc _ half m hm, h a ha b hb d hd _ half m hm]

theorem mid_sq (h : CATOn (ball p r)) (paths : ShortestPaths X)
    (ha : a ∈ ball p r) (hb : b ∈ ball p r) (hc : c ∈ ball p r) (hd : d ∈ ball p r)
    (hm : Divides a b (1/2) m) (hn : Divides c d (1/2) n) :
    4 * dist m n ^ 2 + (dist a b - dist c d)^2 ≤ 2 * dist a c ^ 2 + 2 * dist b d ^ 2 := by
  have q := h.quadrilateral paths ha hb hd hc
  rw [dist_comm d c] at q
  linarith only [h.mid_pair ha hb hc hd hm hn, q]

theorem mid_dist (h : CATOn (ball p r)) (paths : ShortestPaths X)
    (ha : a ∈ ball p r) (hb : b ∈ ball p r) (hc : c ∈ ball p r) (hd : d ∈ ball p r)
    (hm : Divides a b (1/2) m) (hn : Divides c d (1/2) n) :
    dist m n ≤ (dist a c + dist b d)/2 := by
  have q := h.quadrilateral paths ha hc hd hb
  rw [dist_comm c b, dist_comm d b] at q
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  linarith only [h.mid_pair ha hb hc hd hm hn, q]

theorem mid_unique (h : CATOn (ball p r)) (paths : ShortestPaths X)
    (ha : a ∈ ball p r) (hb : b ∈ ball p r)
    (hm : Divides a b (1/2) m) (hn : Divides a b (1/2) n) : m = n := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  simpa using h.mid_dist paths ha hb ha hb hm hn

end PhysicalMemory.CATOn
