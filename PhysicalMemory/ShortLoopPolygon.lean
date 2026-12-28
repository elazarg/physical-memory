module

public import PhysicalMemory.ShortLoopCost

/-!
# Replacing a path by a polygon

In a small enough ball each piece is homotopic to a shortest path between
its endpoints. A partition of the parameter interval lets us do this with
finitely many pieces. The same local hypothesis rules out essential loops
with arbitrarily small budgets based near a fixed point.
-/

namespace PhysicalMemory.ShortLoop

open scoped unitInterval
open Set

variable {X : Type} [MetricSpace X]

/-- A budget bounds the distance from the starting point along a suitable
representative of the path class. -/
public theorem Cost.representative {x y : X} {p : Path.Homotopic.Quotient x y} {L : ℝ}
    (hp : Cost p L) :
    ∃ q : Path x y, Path.Homotopic.Quotient.mk q = p ∧ ∀ t, dist x (q t) ≤ L := by
  induction hp with
  | arc p L hn hl =>
    refine ⟨p, rfl, fun t => ?_⟩
    have h := hl 0 t
    rw [p.source, (show ((0 : I) : ℝ) = 0 from rfl), sub_zero, abs_of_nonneg t.2.1] at h
    exact h.trans (mul_le_of_le_one_right hn t.2.2)
  | @join x y z p q L M h₁ h₂ ih₁ ih₂ =>
    obtain ⟨a, rfl, ha⟩ := ih₁
    obtain ⟨b, rfl, hb⟩ := ih₂
    refine ⟨a.trans b, rfl, fun t => ?_⟩
    have h : a.trans b t ∈ range (a.trans b) := mem_range_self t
    rw [Path.trans_range] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      exact (ha s).trans (le_add_of_nonneg_right h₂.nonneg)
    · have hxy := h₁.dist_le
      rw [← hs]
      exact (dist_triangle x y (b s)).trans (add_le_add hxy (hb s))

/-- Near a fixed point every sufficiently short loop is contractible. -/
public theorem short_trivial (hl : Local X) (a : X) :
    ∃ r > 0, ∀ x : X, dist a x < r → ∀ L : ℝ, L < r →
      ∀ p : Path.Homotopic.Quotient x x, Cost p L → p = .refl x := by
  obtain ⟨r, hr, h⟩ := hl a
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx L hL p hp
  obtain ⟨q, rfl, hq⟩ := hp.representative
  apply Path.Homotopic.Quotient.eq.mpr
  apply h q (Path.refl x)
  · intro t
    linarith [dist_triangle a x (q t), hq t]
  · intro t
    exact hx.trans (half_lt_self hr)

private theorem uncast {x y u v : X} (p : Path x y) (hu : u = x) (hv : v = y) {L : ℝ}
    (h : Cost (.mk (p.cast hu hv)) L) : Cost (.mk p) L := by
  subst u v
  exact h

/-- Every path class has a representative with finite budget. -/
public theorem polygon (hs : ShortestPaths X) (hl : Local X) {x y : X}
    (p : Path x y) : ∃ L : ℝ, Cost (.mk p) L := by
  choose r hr h using hl
  let c (a : X) : Set I := p ⁻¹' Metric.ball a (r a / 3)
  have hc (a) : IsOpen (c a) := Metric.isOpen_ball.preimage p.continuous
  have cover : univ ⊆ ⋃ a, c a := by
    intro t _
    exact mem_iUnion.mpr ⟨p t, Metric.mem_ball_self (by linarith [hr (p t)])⟩
  obtain ⟨t, ht, hm, ⟨N, hN⟩, hpiece⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc cover
  -- A shortest replacement stays in the larger ball where local homotopy applies.
  have piece (n : ℕ) :
      Cost (.mk (p.subpath (t n) (t (n + 1)))) (dist (p (t n)) (p (t (n + 1)))) := by
    obtain ⟨a, ha⟩ := hpiece n
    let u := p.subpath (t n) (t (n + 1))
    have hu (s : I) : dist a (u s) < r a / 3 := by
      have hu' : u s ∈ range u := mem_range_self s
      rw [show range u = _ from p.range_subpath_of_le _ _ (hm (Nat.le_succ n))] at hu'
      obtain ⟨v, hv, hve⟩ := hu'
      rw [← hve, dist_comm]
      exact ha hv
    obtain ⟨q, hq⟩ := shortest hs (p (t n)) (p (t (n + 1)))
    obtain ⟨v, rfl, hv⟩ := hq.representative
    have he : Path.Homotopic u v := by
      apply h a
      · intro s
        linarith [hu s, hr a]
      · intro s
        have h0 := hu 0
        have h1 := hu 1
        rw [u.source] at h0
        rw [u.target] at h1
        linarith [hv s, dist_triangle a (p (t n)) (v s),
          dist_triangle_left (p (t n)) (p (t (n + 1))) a]
    exact (Path.Homotopic.Quotient.eq.mpr he).symm ▸ hq
  have partial_path (n : ℕ) : ∃ L : ℝ, Cost (.mk (p.subpath (t 0) (t n))) L := by
    induction n with
    | zero =>
      rw [p.subpath_self]
      exact ⟨0, .arc _ _ le_rfl (by simp)⟩
    | succ n ih =>
      obtain ⟨L, hL⟩ := ih
      have h' := hL.join (piece n)
      rw [Path.Homotopic.mk_subpath_trans_mk_subpath] at h'
      exact ⟨_, h'⟩
  obtain ⟨L, hL⟩ := partial_path N
  rw [ht, hN N le_rfl, p.subpath_zero_one] at hL
  exact ⟨L, uncast p p.source p.target hL⟩

end PhysicalMemory.ShortLoop
