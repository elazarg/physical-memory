module

public import PhysicalMemory.CoshComparison

/-!
# Joining two hyperbolic comparison triangles along a median

At the midpoint the two opposite vectors cancel. At either end of
the base we use the doubling formula. At the opposite vertex we
project the sum of the two vectors onto the vector to the midpoint.
Cauchy–Schwarz gives the desired bound even for a zero median.
-/

@[expose] public section

namespace PhysicalMemory.CoshModel

open Real

variable {X V : Type} [MetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {R : ℝ} {F : CoshModel R X V} {o a b m : X}

theorem Hinge.symm (h : F.Hinge o a b) : F.Hinge o b a := by
  unfold Hinge
  rw [dist_comm b a, real_inner_comm, mul_comm]
  exact h

private theorem rev (hm : Divides a b (1/2) m) : Divides b a (1/2) m := by
  rw [Divides, dist_comm b a, dist_comm b m, dist_comm m a, hm.1, hm.2]
  constructor <;> ring

private theorem half (hm : Divides a b (1/2) m) :
    dist a m / R = dist a b / (2*R) := by rw [hm.1]; ring

private theorem double (x : ℝ) : cosh x = 2 * cosh (x/2)^2 - 1 := by
  have h := cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ two_ne_zero, sinh_sq] at h
  linarith

theorem midpoint (hm : Divides a b (1/2) m) (ha : F.Hinge m a o) (hb : F.Hinge m b o) :
    2 * cosh (dist a b / (2*R)) * cosh (dist m o / R) ≤
      cosh (dist a o / R) + cosh (dist b o / R) := by
  unfold Hinge at ha hb
  rw [dist_comm m a, half hm, F.opposite hm, inner_neg_left] at ha
  rw [dist_comm m b, half (rev hm), dist_comm b a] at hb
  linarith only [ha, hb]

private theorem endpoint (hm : Divides a b (1/2) m) (ha : F.Hinge a m o)
    (h : 2 * cosh (dist a b / (2*R)) * cosh (dist m o / R) ≤
      cosh (dist a o / R) + cosh (dist b o / R)) :
    F.Hinge a b o := by
  unfold Hinge at ha ⊢
  rw [half hm] at ha
  rw [F.twice hm, real_inner_smul_left, double (dist a b / R),
    show dist a b / R / 2 = dist a b / (2*R) by ring]
  linarith only [h, mul_le_mul_of_nonneg_left ha (cosh_pos (dist a b / (2*R))).le]

private theorem project {x y z w t : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (he : y^2 = 1 + z^2) (h : x*y ≤ w + t*z) : x^2 ≤ w^2 + t^2 := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hy)).mp
  have hsq := pow_le_pow_left₀ (mul_nonneg hx hy.le) h 2
  rw [mul_pow, he] at hsq
  rw [he]
  linarith only [hsq, sq_nonneg (w*z-t)]

private theorem opposite_vertex (hm : Divides a b (1/2) m) (ha : F.Hinge o a m)
    (hb : F.Hinge o b m) : F.Hinge o a b := by
  unfold Hinge at ha hb ⊢
  rw [half hm] at ha
  rw [half (rev hm), dist_comm b a] at hb
  have hn (x : X) : cosh (dist o x / R)^2 = 1 + ‖F.vec o x‖^2 := by
    rw [F.norm, sinh_sq]; ring
  have hi := real_inner_le_norm (F.vec o a + F.vec o b) (F.vec o m)
  rw [inner_add_left] at hi
  have h := project (add_pos (cosh_pos (dist o a / R)) (cosh_pos (dist o b / R))).le
    (cosh_pos _) (hn m) (w := 2 * cosh (dist a b / (2*R))) (t := ‖F.vec o a + F.vec o b‖)
    (by linarith only [ha, hb, hi])
  rw [norm_add_sq_real] at h
  rw [double (dist a b / R), show dist a b / R / 2 = dist a b / (2*R) by ring]
  linarith only [h, hn a, hn b]

/-- Comparison at each of the three vertices. -/
structure Triangle (F : CoshModel R X V) (o a b : X) : Prop where
  apex : F.Hinge o a b
  left : F.Hinge a b o
  right : F.Hinge b o a

theorem Triangle.rotate (h : F.Triangle o a b) : F.Triangle a b o :=
  ⟨h.left, h.right, h.apex⟩

theorem Triangle.flip (h : F.Triangle o a b) : F.Triangle o b a :=
  ⟨h.apex.symm, h.right.symm, h.left.symm⟩

theorem join (hm : Divides a b (1/2) m) (ha : F.Triangle o a m) (hb : F.Triangle o b m) :
    F.Triangle o a b := by
  have h := midpoint hm ha.right.symm hb.right.symm
  have h' := midpoint (rev hm) hb.right.symm ha.right.symm
  exact ⟨opposite_vertex hm ha.apex hb.apex, endpoint hm ha.left h,
    (endpoint (rev hm) hb.left h').symm⟩

end PhysicalMemory.CoshModel
