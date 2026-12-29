module

public import PhysicalMemory.Geometry.Christoffel
public import PhysicalMemory.JetPolar

/-!
# Recovering the curvature tensor from all sectional curvatures

The first Bianchi identity makes the Jacobi operator self-adjoint.
Polarize its quadratic form, then polarize again and use the cyclic
identity to recover the full tensor.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {a : E} {U : Set E}

theorem curv_swap (Γ : E → E →L[ℝ] E →L[ℝ] E) (a x y z : E) :
    curv Γ a x y z = -curv Γ a y x z := by unfold curv; abel

theorem LeviCivita.first_bianchi (h : LeviCivita g Γ U) (hU : IsOpen U) (ha : a ∈ U)
    (hd : DifferentiableAt ℝ Γ a) (x y z : E) :
    curv Γ a x y z + curv Γ a y z x + curv Γ a z x y = 0 := by
  have hΓ := h.torsion a ha
  have ht := fderiv_bilinear_symm hd ((hU.eventually_mem ha).mono fun p hp => h.torsion p hp)
  unfold curv
  rw [ht x y z, ht y x z, ht z x y, hΓ y z, hΓ x z, hΓ x y]
  abel

private theorem radial_tensor {B : E →L[ℝ] E →L[ℝ] ℝ} {k : ℝ}
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x)
    (hb : ∀ x y z, curv Γ a x y z + curv Γ a y z x + curv Γ a z x y = 0)
    (hk : ∀ x y z w, B (curv Γ a x y z) w = -B z (curv Γ a x y w))
    (hq : ∀ x y, B (curv Γ a x y x) y + k * (B x x * B y y - B x y ^ 2) = 0)
    (x y : E) : curv Γ a x y y = k • (B y y • x - B x y • y) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall hp
  intro z
  have hz : B (curv Γ a z x y) y = 0 := by
    have he := hk z x y y
    rw [hs y] at he
    linarith only [he]
  have h₁ := congrArg (fun w => B w y) (hb x y z)
  simp only [map_add, add_apply, map_zero, zero_apply, hz, curv_swap Γ a y z x, map_neg, neg_apply] at h₁
  have he : curv Γ a (x+z) y (x+z) =
      curv Γ a x y x + curv Γ a z y x + curv Γ a x y z + curv Γ a z y z := by
    simp only [curv, map_add, add_apply]
    abel
  have ht := hq (x+z) y
  rw [he] at ht
  simp only [map_add, add_apply, hs z x] at ht
  simp only [map_sub, map_smul, smul_eq_mul, hs z x]
  linear_combination (hk x y z y) + (hq x y + hq z y - ht - h₁) / 2

private theorem polar_tensor {B : E →L[ℝ] E →L[ℝ] ℝ} {k : ℝ}
    (hs : ∀ x y, B x y = B y x)
    (hb : ∀ x y z, curv Γ a x y z + curv Γ a y z x + curv Γ a z x y = 0)
    (hr : ∀ x y, curv Γ a x y y = k • (B y y • x - B x y • y)) (x y z : E) :
    curv Γ a x y z = k • (B y z • x - B x z • y) := by
  have mix (u v w : E) : curv Γ a u v w - curv Γ a w u v =
      k • ((2 * B v w) • u - B u v • w - B u w • v) := by
    have he : curv Γ a u (v+w) (v+w) =
        curv Γ a u v v + curv Γ a u w w + curv Γ a u v w + curv Γ a u w v := by
      simp only [curv, map_add, add_apply]
      abel
    rw [hr, hr u v, hr u w, curv_swap Γ a u w v] at he
    simp only [map_add, add_apply, hs w v] at he
    linear_combination (norm := module) -he
  have h₁ := mix x y z
  have h₂ := mix y z x
  rw [hs z x, hs y x] at h₂
  linear_combination (norm := module) (1/3:ℝ) • (h₁ - h₂ + hb x y z)

/-- A single value on all planes at one point determines its curvature tensor. -/
theorem LeviCivita.curvatureAt_of_sections {k : ℝ} (h : LeviCivita g (christoffel g) U)
    (hU : IsOpen U) (ha : a ∈ U) (hg : DifferentiableAt ℝ (fderiv ℝ g) a)
    (hd : DifferentiableAt ℝ (christoffel g) a)
    (hq : ∀ x y, g a (curv (christoffel g) a x y x) y + k * (g a x x * g a y y - g a x y ^ 2) = 0) :
    CurvatureAt g a k := by
  have hb := h.first_bianchi hU ha hd
  exact polar_tensor (h.symm a ha) hb
    (radial_tensor (h.symm a ha) (h.pos a ha) hb (h.skew hU ha hg hd) hq)

end PhysicalMemory
