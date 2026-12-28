module

public import PhysicalMemory.CBBHinge
public import PhysicalMemory.CBBSubdivision

/-!
# Global triangle comparison from below

Starting with a uniform comparison radius on a compact ball, enlarge the
allowed sum of the arm lengths by a factor of 4/3 at each step. The set
of allowed endpoints shrinks by the new arm sum. This keeps all the
smaller hinges used in the induction inside the original ball.

Joining at a dividing point and letting the two errors tend to zero
proves comparison for arbitrary triangles.
-/

@[expose] public section

namespace PhysicalMemory.LocalCBBZero

open Set Metric Filter Topology

variable {X : Type} [MetricSpace X] [ProperSpace X]

theorem hinge (hc : LocalCBBZero X) (hs : ShortestPaths X) (o a b : X) :
    ∀ ε > 0, CBBHinge o a b ε := by
  let L := dist o a + dist o b + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨r,hr,hcmp⟩ := uniform_comparison_radius (isCompact_closedBall o (5*L)) CBBOn.mono hc
  let U (R : ℝ) := closedBall o (5*L - 4*R)
  have aux (n : ℕ) (R : ℝ) (hR : 0 < R) (bound : R < (4/3:ℝ)^n * r) :
      ∀ a ∈ U R, ∀ b ∈ U R, ∀ z : X, dist z a + dist z b ≤ R →
        ∀ ε > 0, CBBHinge z a b ε := by
    induction n generalizing R with
    | zero =>
      rw [pow_zero, one_mul] at bound
      intro a ha b _ z hz ε hε
      have ha' := mem_closedBall'.mp ha
      have hb : 0 ≤ dist z b := dist_nonneg
      have ha₀ : 0 ≤ dist z a := dist_nonneg
      have hzo : z ∈ closedBall o (5*L) := mem_closedBall'.mpr (by
        linarith [dist_triangle_right o z a])
      exact ((hcmp z hzo).hinge (mem_ball_self hr) (mem_ball'.mpr (by linarith))
        (mem_ball'.mpr (by linarith)) isOpen_ball).mono hε.le
    | succ n ih =>
      refine hc.enlarge hs hR _ (U (3/4*R)) ?_ (ih _ (by positivity) ?_)
      · intro a ha x hx
        have ha' := mem_closedBall'.mp ha
        exact mem_closedBall'.mpr (by linarith only [ha', hx, dist_triangle o a x])
      · rw [pow_succ] at bound
        linarith only [bound]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L/r) (by norm_num : 1 < (4/3:ℝ))
  have hab : dist o a + dist o b ≤ L := by unfold L; linarith
  exact aux n L hL ((div_lt_iff₀ hr).mp hn) a
    (mem_closedBall'.mpr (by linarith [dist_nonneg (x := o) (y := b)])) b
    (mem_closedBall'.mpr (by linarith [dist_nonneg (x := o) (y := a)])) o hab

/-- Toponogov comparison for proper geodesic spaces at curvature zero.
In particular there is no restriction on the fundamental group. -/
theorem global (hc : LocalCBBZero X) (hs : ShortestPaths X) : CBBZeroComparison X := by
  intro a c t ht ht' m hm b
  rcases (dist_nonneg (x := a) (y := c)).eq_or_lt with hd | hd
  · have he := hm.1
    rw [← hd, mul_zero] at he
    have ham := dist_eq_zero.mp he
    have hac := dist_eq_zero.mp hd.symm
    rw [← ham, ← hac, dist_self]
    exact le_of_eq (by ring)
  have ha : dist m a = t * dist a c := (dist_comm m a).trans hm.1
  have hmc := hm.2
  have hsum : dist m a + dist m c = dist a c := by rw [ha,hmc]; ring
  have h (ε : ℝ) (he : 0 < ε) :
      (1-t) * dist a b ^ 2 + t * dist c b ^ 2 - t * (1-t) * dist a c ^ 2 ≤ dist m b ^ 2 + ε := by
    have hjoin := hc.join hs hsum he.le he.le (hc.hinge hs m a b ε he) (hc.hinge hs m c b ε he)
    rw [hsum,ha,hmc] at hjoin
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith only [hjoin]
  exact le_of_forall_pos_le_add h

end PhysicalMemory.LocalCBBZero
