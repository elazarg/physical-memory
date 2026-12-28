module

public import PhysicalMemory.FourPoint
public import PhysicalMemory.Quadrilateral
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The longest local wait in a bounded experiment

In the six-read test of `notes/SPACES.md`, limit just the distances AB
and Cx by D. Two applications of the quadrilateral inequality give a
strict upper bound on the feasible wait. A square in the Euclidean plane
works for every smaller nonnegative bound h.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real

variable {X : Type} [MetricSpace X] [Nonempty X] {D h : ℝ}

/-- The two diagonal distances are at most D. A waits strictly longer
than h between its reads of x and z. All positions are free. -/
def Bounded (X : Type) [MetricSpace X] [Nonempty X] (D h : ℝ) : Prop :=
  ∃ E : Execution program (Delays.metric X).world,
    dist (α := X) (E.line 0) (E.line 1) ≤ D ∧ dist (α := X) (E.line 2) (E.regLine 0) ≤ D ∧
    E.issue 2 + h < E.issue 3 ∧ E.Produces values

/-- The changes of position in the four-point argument preserve both diagonals. -/
theorem bounded_iff (hh : 0 ≤ h) :
    Bounded X D h ↔ ∃ A B C x : X, dist A B ≤ D ∧ dist C x ≤ D ∧
      dist A C + dist B x + h < dist A B + dist C x ∧
      dist A x + dist B C + h < dist A B + dist C x := by
  constructor
  · rintro ⟨E, h₁, h₂, wait, hr⟩
    let a : Fin 3 → X := E.line
    let b : Fin 3 → X := E.regLine
    obtain ⟨hx, hy⟩ := (fits_iff a b hh).1 ⟨E, rfl, rfl, wait, hr⟩
    have hz := dist_triangle (a 0) (a 1) (b 2)
    have hA := dist_triangle (a 0) (b 1) (a 2)
    have hB := dist_triangle (a 1) (b 1) (a 2)
    rw [dist_comm (b 1) (a 2)] at hA hB
    exact ⟨a 0, a 1, a 2, b 0, h₁, h₂, by linarith, by linarith⟩
  · rintro ⟨A, B, C, x, h₁, h₂, hx, hy⟩
    obtain ⟨E, ha, hb, wait, hr⟩ := (fits_iff ![A,B,C] ![x,C,B] hh).2 (by
      simp [Conditions]; exact ⟨hy, hx⟩)
    refine ⟨E, ?_, ?_, wait, hr⟩
    · rw [ha]; exact h₁
    · rw [ha, hb]; exact h₂

/-- The triangle inequality alone bounds the wait by D. -/
theorem bounded_lt (hh : 0 ≤ h) (he : Bounded X D h) : h < D := by
  obtain ⟨A, B, C, x, h₁, _, hx, hy⟩ := (bounded_iff hh).1 he
  linarith [dist_triangle C A x, dist_triangle C B x, dist_comm C A, dist_comm C B]

/-- Summing the two quadrilateral comparisons bounds twice the sum of
squared diagonals by the sum of the squares of the two other pairing sums. -/
theorem bounded_lt_of_quadrilateral (hq : Quadrilateral X) (hh : 0 ≤ h)
    (he : Bounded X D h) : h < (2 - √2) * D := by
  obtain ⟨A, B, C, x, h₁, h₂, hx, hy⟩ := (bounded_iff hh).1 he
  let M := dist A B + dist C x - h
  have hx' : dist A C + dist B x < M := lt_sub_iff_add_lt.mpr hx
  have hy' : dist A x + dist B C < M := lt_sub_iff_add_lt.mpr hy
  have hM : 0 < M := lt_of_le_of_lt (by positivity) hx'
  have hq₁ := hq A C B x
  have hq₂ := hq A x B C
  rw [dist_comm C B] at hq₁
  rw [dist_comm x C, dist_comm x B] at hq₂
  have hs : dist A B ^ 2 + dist C x ^ 2 < M ^ 2 := by
    linarith only [hq₁, hq₂, (sq_lt_sq₀ (by positivity) hM.le).2 hx',
      (sq_lt_sq₀ (by positivity) hM.le).2 hy']
  have hd : √2 * (dist A B + dist C x) < 2*M := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hs, sq_nonneg (dist A B - dist C x)]
  have hpos : 0 ≤ 2 - √2 := sub_nonneg.mpr ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le
  have hb := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hpos
  unfold M at hd
  linarith only [hd, hb]

theorem bounded_lt_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (hh : 0 ≤ h)
    (he : Bounded V D h) : h < (2 - √2) * D :=
  bounded_lt_of_quadrilateral (quadrilateral_inner V) hh he

/-- The four endpoints of two perpendicular diameters of length D
realize every strict gap below the upper bound. -/
theorem bounded_plane_iff (hD : 0 ≤ D) (hh : 0 ≤ h) :
    Bounded (EuclideanSpace ℝ (Fin 2)) D h ↔ h < (2 - √2) * D := by
  refine ⟨bounded_lt_inner hh, fun ht => (bounded_iff hh).2 ?_⟩
  refine ⟨(D/2) • !₂[1,0], (D/2) • !₂[-1,0], (D/2) • !₂[0,1], (D/2) • !₂[0,-1], ?_⟩
  simp only [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D/2 by positivity)]
  norm_num [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  linarith

end PhysicalMemory.FourPoint
