module

public import PhysicalMemory.CATClose
public import PhysicalMemory.CATConvex
public import PhysicalMemory.CATMidpoint

/-!
# Global comparison from unique shortest paths

For a fixed vertex, shortest paths to nearby points are uniformly close.
Bisect these paths together. On sufficiently short pieces use the local
inequality for the two transverse midpoints. The same inequality on each
half implies it on their union. This gives midpoint comparison for a
short base even when the opposite vertex is far away.
-/

@[expose] public section

namespace PhysicalMemory.LocalCATZero

open Set Metric

variable {X : Type} [MetricSpace X]

variable {a b z : X} {γ : ℝ → X}

/-- The two longitudinal lengths p and q are both halved. The transverse
lengths at the ends and the division point are u, w and v respectively. -/
private theorem join {m j n : X} {u v w p q : ℝ}
    (hl : 4*dist m j^2 + (u-v)^2 ≤ 2*(1/2*p)^2 + 2*(1/2*q)^2)
    (hr : 4*dist j n^2 + (v-w)^2 ≤ 2*((1-1/2)*p)^2 + 2*((1-1/2)*q)^2) :
    4*dist m n^2 + (u-w)^2 ≤ 2*p^2 + 2*q^2 := by
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle m j n) 2
  linarith only [ht,hl,hr,sq_nonneg (dist m j - dist j n),sq_nonneg (u-2*v+w)]

private theorem bisect (paths : ShortestPaths X) {r : ℝ} (hr : 0 < r)
    {δ : ℝ → X} (hγ : UnitSegment z a γ) (hδ : UnitSegment z b δ)
    (hcat : ∀ s ∈ Icc (0 : ℝ) 1, CATOn (ball (γ s) r))
    (hnear : ∀ s ∈ Icc (0 : ℝ) 1, dist (γ s) (δ s) < r/2)
    (N : ℕ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (step : 2 * dist (γ s) (γ t) < (N+1:ℝ) * r)
    {m n : X} (hm : Divides (γ s) (δ s) (1/2) m) (hn : Divides (γ t) (δ t) (1/2) n) :
    4*dist m n^2 + (dist (γ s) (δ s) - dist (γ t) (δ t))^2 ≤
      2*dist (γ s) (γ t)^2 + 2*dist (δ s) (δ t)^2 := by
  induction N generalizing s t m n with
  | zero =>
    norm_num at step
    refine (hcat s hs).mid_sq paths (mem_ball_self hr) (mem_ball'.mpr ?_)
      (mem_ball'.mpr ?_) (mem_ball'.mpr ?_) hm hn
    · linarith [hnear s hs]
    · linarith
    · linarith [hnear t ht, dist_triangle (γ s) (γ t) (δ t)]
  | succ N ih =>
    have hx := UnitSegment.half_mem hs ht
    have h₁ := hγ.half hs ht
    have h₂ := hδ.half hs ht
    obtain ⟨j,hj⟩ := paths.exists_divides (γ ((s+t)/2)) (δ ((s+t)/2))
      (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
    rw [Nat.cast_succ] at step
    have hN : 0 ≤ (N:ℝ)*r := by positivity
    have hl := ih hs hx (by rw [h₁.1]; linarith only [step,hN]) hm hj
    have hr' := ih hx ht (by rw [h₁.2]; linarith only [step,hN]) hj hn
    rw [h₁.1,h₂.1] at hl
    rw [h₁.2,h₂.2] at hr'
    exact join hl hr'

/-- Local CAT(0) comparison and uniqueness of shortest paths imply global
comparison in a proper geodesic space. -/
theorem global_of_unique [ProperSpace X] (h : LocalCATZero X) (hs : ShortestPaths X)
    (hu : ∀ p q : X, ¬ TwoPaths p q) : CATZeroComparison X := by
  apply catZeroComparison_of_local_midpoints hs
  intro z p
  obtain ⟨r,hr,hcat⟩ := h.uniform z (dist z p + 1)
  obtain ⟨ε,hε,hclose⟩ := close_segments hs hu z p (half_pos hr)
  refine ⟨min ε 1,lt_min hε one_pos,?_⟩
  intro a ha b hb m hm
  obtain ⟨ha,ha'⟩ := lt_min_iff.mp (mem_ball'.mp ha)
  obtain ⟨hb,_⟩ := lt_min_iff.mp (mem_ball'.mp hb)
  obtain ⟨γ,g₀,g₁,_,hg⟩ := hs.unit_path z a
  obtain ⟨δ,d₀,d₁,_,hd⟩ := hs.unit_path z b
  have cmp (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : CATOn (ball (γ s) r) := by
    apply hcat _ (mem_closedBall'.mpr _)
    rw [(hg.divides g₀ g₁ hs').1]
    exact (mul_le_of_le_one_left dist_nonneg hs'.2).trans
      ((dist_triangle z p a).trans (add_le_add_right ha'.le _))
  have near (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : dist (γ s) (δ s) < r/2 :=
    hclose a (mem_ball'.mpr ha) b (mem_ball'.mpr hb) s hs' _ _
      (hg.divides g₀ g₁ hs') (hd.divides d₀ d₁ hs')
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * dist a z / r)
  have step : 2 * dist (γ 1) (γ 0) < (N+1:ℝ) * r := by
    rw [g₁,g₀]
    linarith only [hr,(div_lt_iff₀ hr).mp hN]
  have bound := bisect hs hr hg hd cmp near N (s := 1) (t := 0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩ step (m := m) (n := z)
    (by rwa [g₁,d₁]) (by simp [g₀,d₀,Divides])
  simpa only [g₀,d₀,g₁,d₁,dist_self,sub_zero] using bound

end PhysicalMemory.LocalCATZero
