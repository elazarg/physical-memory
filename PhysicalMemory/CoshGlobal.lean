module

public import PhysicalMemory.ChordInterpolation
public import PhysicalMemory.CoshJoin

/-!
# Global hyperbolic comparison

Bisect a longest side of a triangle. The CAT(0) median estimate
reduces the sum of the three squared lengths by at least a quarter
in each half. All the midpoints stay in a fixed ball, so a common
local radius and induction on size suffice.
-/

@[expose] public section

namespace PhysicalMemory.CoshModel

open Real Set Metric

variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : ℝ} {F : CoshModel R X V} {p : X} {r : ℝ}

private def size (o a b : X) : ℝ := dist a b ^ 2 + dist a o ^ 2 + dist b o ^ 2

private theorem enlarge (hs : ShortestPaths X) (hcat : CATZeroComparison X) {L : ℝ}
    (small : ∀ o ∈ ball p r, ∀ a ∈ ball p r, ∀ b ∈ ball p r, size o a b < L → F.Triangle o a b) :
    ∀ o ∈ ball p r, ∀ a ∈ ball p r, ∀ b ∈ ball p r, size o a b < 4/3*L → F.Triangle o a b := by
  have split (o : X) (ho : o ∈ ball p r) (a : X) (ha : a ∈ ball p r) (b : X) (hb : b ∈ ball p r)
      (hl : size o a b < 4/3*L) (h₁ : dist a o ^ 2 ≤ dist a b ^ 2)
      (h₂ : dist b o ^ 2 ≤ dist a b ^ 2) : F.Triangle o a b := by
    have ht : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
    obtain ⟨m, hm⟩ := hs.exists_divides a b ht
    have hm' := hcat.ball_convex a ha b hb _ ht m hm
    have h := hcat.at_divides ht hm o
    unfold size at hl
    refine join hm (small o ho a ha m hm' ?_) (small o ho b hb m hm' ?_)
    · rw [size, hm.1]
      linarith only [hl, h, h₁, sq_nonneg (dist b o)]
    · rw [size, dist_comm b m, hm.2]
      linarith only [hl, h, h₂, sq_nonneg (dist a o)]
  intro o ho a ha b hb hl
  rcases le_total (dist a o ^ 2) (dist b o ^ 2) with h | h
  · rcases le_total (dist b o ^ 2) (dist a b ^ 2) with h' | h'
    · exact split o ho a ha b hb hl (h.trans h') h'
    · refine (split a ha b hb o ho ?_ ?_ ?_).rotate.rotate
      · rw [size, dist_comm b a, dist_comm o a]; unfold size at hl; linarith
      · rwa [dist_comm b a]
      · rwa [dist_comm o a]
  · rcases le_total (dist a o ^ 2) (dist a b ^ 2) with h' | h'
    · exact split o ho a ha b hb hl h' (h.trans h')
    · refine (split b hb o ho a ha ?_ ?_ ?_).rotate
      · rw [size, dist_comm o a, dist_comm o b]; unfold size at hl; linarith
      · rwa [dist_comm o b, dist_comm o a]
      · rwa [dist_comm o a]

/-- A common comparison model for the small triangles gives the
hyperbolic midpoint comparison for every triangle. -/
theorem global [ProperSpace X] (F : CoshModel R X V) (hs : ShortestPaths X)
    (hcat : CATZeroComparison X) (h : LocalCosh R X)
    (localHinge : ∀ p : X, ∀ r > 0, CoshOn R (ball p r) →
      ∀ o ∈ ball p r, ∀ a ∈ ball p r, ∀ b ∈ ball p r, F.Hinge o a b) :
    CoshOn R (univ : Set X) := by
  have all (o a b : X) : F.Hinge o a b := by
    let r := dist o a + dist o b + 1
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨δ, hδ, hc⟩ := uniform_comparison_radius (isCompact_closedBall o r) CoshOn.mono h
    have aux (n : ℕ) : ∀ z ∈ ball o r, ∀ x ∈ ball o r, ∀ y ∈ ball o r,
        size z x y < (4/3:ℝ)^n * δ^2 → F.Triangle z x y := by
      induction n with
      | zero =>
        intro z hz x _ y _ hl
        rw [pow_zero, one_mul, size] at hl
        have hx : x ∈ ball z δ := mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hδ.le).mp
          (by linarith [sq_nonneg (dist x y), sq_nonneg (dist y z)]))
        have hy : y ∈ ball z δ := mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hδ.le).mp
          (by linarith [sq_nonneg (dist x y), sq_nonneg (dist x z)]))
        have cmp := localHinge z δ hδ (hc z (ball_subset_closedBall hz))
        have hz' := mem_ball_self (x := z) hδ
        exact ⟨cmp z hz' x hx y hy, cmp x hx y hy z hz', cmp y hy z hz' x hx⟩
      | succ n ih =>
        rw [pow_succ', mul_assoc]
        exact enlarge hs hcat ih
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (size o a b / δ^2) (by norm_num : 1 < (4/3:ℝ))
    have ha : a ∈ ball o r := mem_ball'.mpr (by unfold r; linarith [dist_nonneg (x := o) (y := b)])
    have hb : b ∈ ball o r := mem_ball'.mpr (by unfold r; linarith [dist_nonneg (x := o) (y := a)])
    exact (aux n o (mem_ball_self hr) a ha b hb ((div_lt_iff₀ (sq_pos_of_pos hδ)).mp hn)).apex
  intro a _ b _ o _ m hm
  exact midpoint hm (all m a o) (all m b o)

end PhysicalMemory.CoshModel
