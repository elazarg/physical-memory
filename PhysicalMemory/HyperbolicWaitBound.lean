module

public import PhysicalMemory.BoundedWait
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# A curvature −1 bound on the local wait

The hyperbolic Ptolemy argument of `notes/SPACES.md`. We need to lengthen
both diagonals to D. We isolate the resulting four-point inequality so it
can also be applied to subspaces where geodesics need not extend.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real

/-- Ptolemy's inequality for the hyperbolic chord function. -/
def SinhPtolemy (X : Type) [MetricSpace X] : Prop :=
  ∀ A B C x : X, sinh (dist A B / 2) * sinh (dist C x / 2) ≤
    sinh (dist A C / 2) * sinh (dist B x / 2) + sinh (dist C B / 2) * sinh (dist A x / 2)

/-- The same inequality after attaching a segment of length 2s at A
and a segment of length 2t at C. Setting s and t to zero recovers
`SinhPtolemy`. -/
def ExtendedSinhPtolemy (X : Type) [MetricSpace X] : Prop :=
  ∀ A B C x : X, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    sinh (dist A B / 2 + s) * sinh (dist C x / 2 + t) ≤
      sinh (dist A C / 2 + s + t) * sinh (dist B x / 2) +
      sinh (dist C B / 2 + t) * sinh (dist A x / 2 + s)

/-- Either end of any segment can be prolonged by a prescribed amount. -/
def Extendible (X : Type) [MetricSpace X] : Prop :=
  ∀ a b : X, ∀ r : ℝ, 0 ≤ r → ∃ c : X, dist c a ≤ r ∧ dist c b = dist a b + r

variable {X : Type} [MetricSpace X]

theorem ExtendedSinhPtolemy.ptolemy (hp : ExtendedSinhPtolemy X) : SinhPtolemy X := by
  intro A B C x
  simpa using hp A B C x 0 0 le_rfl le_rfl

/-- Extending both diagonals inside X suffices. Only upper bounds are
needed on the new side lengths, so the triangle inequality applies. -/
theorem SinhPtolemy.extended (hp : SinhPtolemy X) (he : Extendible X) : ExtendedSinhPtolemy X := by
  intro A B C x s t hs ht
  obtain ⟨a, ha, ha'⟩ := he A B (2*s) (by positivity)
  obtain ⟨c, hc, hc'⟩ := he C x (2*t) (by positivity)
  have h := hp a B c x
  rw [ha', hc', show (dist A B + 2*s)/2 = dist A B/2 + s by ring,
    show (dist C x + 2*t)/2 = dist C x/2 + t by ring] at h
  apply le_trans h
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (sinh_nonneg_iff.mpr (by positivity))
    rw [sinh_le_sinh]
    linarith only [ha, hc, dist_triangle a A c, dist_triangle c C A, dist_comm A c, dist_comm A C]
  · apply mul_le_mul _ _ (sinh_nonneg_iff.mpr (by positivity)) (sinh_nonneg_iff.mpr (by positivity))
    · rw [sinh_le_sinh]; linarith only [hc, dist_triangle c C B]
    · rw [sinh_le_sinh]; linarith only [ha, dist_triangle a A x]

private theorem product_lt {u v m : ℝ} (huv : 0 ≤ u+v) (hlt : (u+v)/2 < m) :
    sinh u * sinh v < sinh m ^ 2 := by
  have ha : 0 ≤ (u+v)/2 := by linarith
  have eq : cosh (u+v) = 1 + 2 * sinh ((u+v)/2)^2 := by
    conv => lhs; rw [show u+v = 2*((u+v)/2) by ring, cosh_two_mul, cosh_sq']
    ring
  rw [cosh_add] at eq
  have low := one_le_cosh (u-v)
  rw [cosh_sub] at low
  have hsq := (sq_lt_sq₀ (sinh_nonneg_iff.mpr ha) (sinh_nonneg_iff.mpr (ha.trans hlt.le))).2
    (sinh_lt_sinh.mpr hlt)
  linarith only [eq, low, hsq]

/-- When the diagonals have the same half-length L, at least one
opposite pair of sides has mean half-length at least that of the
model square. The lengths here are in units of the curvature radius. -/
theorem arsinh_lt_of_products {L a b c d m : ℝ}
    (hL : 0 ≤ L) (hab : 0 ≤ a+b) (hcd : 0 ≤ c+d)
    (hd : sinh L * sinh L ≤ sinh a * sinh b + sinh c * sinh d)
    (hx : (a+b)/2 < m) (hy : (c+d)/2 < m) :
    arsinh (sinh L / √2) < m := by
  have hm : 0 ≤ m := (div_nonneg hab two_pos.le).trans hx.le
  have hsq : sinh L^2 < 2 * sinh m ^ 2 := by
    linarith only [hd, product_lt hab hx, product_lt hcd hy]
  rw [← sinh_lt_sinh, sinh_arsinh, div_lt_iff₀ (by positivity : 0 < √(2:ℝ))]
  have h₀ : 0 ≤ sinh m := sinh_nonneg_iff.mpr hm
  apply (sq_lt_sq₀ (sinh_nonneg_iff.mpr (by positivity)) (by positivity)).mp
  rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]
  exact hsq

variable [Nonempty X] {D h : ℝ}

/-- Each of the two products bounding the common squared chord of D
is strictly below the squared chord of half the allowed side sum. -/
theorem bounded_lt_of_extended_sinh_ptolemy (hp : ExtendedSinhPtolemy X) (hh : 0 ≤ h)
    (he : Bounded X D h) : h < 2*D - 4*arsinh (sinh (D/2) / √2) := by
  obtain ⟨A, B, C, x, hab, hcx, hx, hy⟩ := (bounded_iff hh).1 he
  let s := (D - dist A B)/2
  let t := (D - dist C x)/2
  let m := (2*D-h)/4
  have hs : 0 ≤ s := by unfold s; linarith
  have ht : 0 ≤ t := by unfold t; linarith
  have hd := hp A B C x s t hs ht
  rw [show dist A B/2 + s = D/2 by unfold s; ring,
    show dist C x/2 + t = D/2 by unfold t; ring] at hd
  have h₁ : (dist A C/2 + s + t + dist B x/2)/2 < m := by
    unfold s t m; linarith only [hx]
  have h₂ : (dist C B/2 + t + (dist A x/2 + s))/2 < m := by
    rw [dist_comm C B]; unfold s t m; linarith only [hy]
  have hD : 0 ≤ D := dist_nonneg.trans hab
  have bound := arsinh_lt_of_products (by positivity) (by positivity) (by positivity) hd h₁ h₂
  unfold m at bound
  linarith only [bound]

theorem bounded_lt_of_sinh_ptolemy (hp : SinhPtolemy X) (hx : Extendible X)
    (hh : 0 ≤ h) (he : Bounded X D h) : h < 2*D - 4*arsinh (sinh (D/2) / √2) :=
  bounded_lt_of_extended_sinh_ptolemy (hp.extended hx) hh he

end PhysicalMemory.FourPoint
