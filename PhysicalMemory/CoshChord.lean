module

public import PhysicalMemory.CoshComparison
public import PhysicalMemory.CATConvex
public import PhysicalMemory.TangentModel

/-!
# Hyperbolic interpolation along a shortest segment

The hyperbolic sine weights on the chord satisfy the midpoint identity
with equality. A positive maximum of the excess over this chord at an
interior point contradicts the strict inequality cosh d > 1 for d > 0.
-/

@[expose] public section

namespace PhysicalMemory

open Set Metric Real

variable {X : Type} [MetricSpace X]

/-- Open balls are convex in a CAT(0) space. -/
theorem CATZeroComparison.ball_convex (hcat : CATZeroComparison X) {p : X} {r : ℝ} :
    ∀ a ∈ ball p r, ∀ b ∈ ball p r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, Divides a b t m → m ∈ ball p r := by
  intro a ha b hb t ht m hm
  have hr : 0 ≤ r := dist_nonneg.trans (mem_ball.mp ha).le
  have h₁ := (sq_lt_sq₀ dist_nonneg hr).mpr (mem_ball.mp ha)
  have h₂ := (sq_lt_sq₀ dist_nonneg hr).mpr (mem_ball.mp hb)
  have h₃ := hcat.at_divides ht hm p
  have h₄ := sub_nonneg.mpr ht.2
  have h₅ := mul_nonneg (mul_nonneg ht.1 h₄) (sq_nonneg (dist a b))
  have h₆ : max (dist a p ^ 2) (dist b p ^ 2) < r ^ 2 := max_lt h₁ h₂
  refine mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hr).mp (lt_of_le_of_lt ?_ h₆))
  linarith only [h₃, h₅, mul_le_mul_of_nonneg_left (le_max_left (dist a p ^ 2) (dist b p ^ 2)) h₄,
    mul_le_mul_of_nonneg_left (le_max_right (dist a p ^ 2) (dist b p ^ 2)) ht.1]

private theorem sinh_chord_identity (p d D a b : ℝ) :
    let B := fun x => sinh ((1-x)*D)*a + sinh (x*D)*b
    2*cosh (d*D)*B p = B (p-d) + B (p+d) := by
  dsimp only
  rw [show (1-(p-d))*D = (1-p)*D+d*D by ring, show (1-(p+d))*D = (1-p)*D-d*D by ring,
    sub_mul p d D, add_mul p d D, sinh_add, sinh_sub, sinh_sub, sinh_add]
  ring

private theorem le_sinh_chord {D : ℝ} (hD : 0 ≤ D) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ p d, 0 < d → p-d ∈ Icc (0 : ℝ) 1 → p+d ∈ Icc (0 : ℝ) 1 →
      2*cosh (d*D)*g p ≤ g (p-d) + g (p+d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sinh D * g t ≤ sinh ((1-t)*D)*g 0 + sinh (t*D)*g 1 := by
  rcases hD.eq_or_lt with rfl | hD
  · simp
  by_contra! hgt
  let B (x : ℝ) := sinh ((1-x)*D)*g 0 + sinh (x*D)*g 1
  let f (x : ℝ) := sinh D * g x - B x
  have hf : ContinuousOn f (Icc 0 1) := by unfold f B; fun_prop
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hf
  have hp' : 0 < f p := (show 0 < f t from sub_pos.mpr hgt).trans_le (hmax ht)
  have h₀ : 0 < p := hp.1.lt_of_ne (by rintro rfl; simp [f, B] at hp')
  have h₁ : p < 1 := hp.2.lt_of_ne (by rintro rfl; simp [f, B] at hp')
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min h₀ (sub_pos.mpr h₁))
  obtain ⟨hl, hr⟩ := lt_min_iff.mp hd'
  have hleft : p-d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hright : p+d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc := one_lt_cosh.mpr (mul_pos hd hD).ne'
  have he : 2*cosh (d*D)*B p = B (p-d) + B (p+d) := sinh_chord_identity p d D (g 0) (g 1)
  have hm : 2*cosh (d*D)*f p ≤ f (p-d) + f (p+d) := by
    unfold f
    linarith only [he, mul_le_mul_of_nonneg_left (h p d hd hleft hright) (sinh_pos_iff.mpr hD).le]
  have hle : f (p-d) + f (p+d) ≤ f p + f p := add_le_add (hmax hleft) (hmax hright)
  linarith only [hm, hle, mul_pos (sub_pos.mpr hc) hp']

/-- Midpoint comparison on a convex set gives hyperbolic chord comparison
at every fraction of every shortest segment in the set. -/
theorem CoshOn.chord {R : ℝ} (hR : 0 < R) (hs : ShortestPaths X) (hcat : CATZeroComparison X)
    {U : Set X} (h : CoshOn R U)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, Divides a b t m → m ∈ U)
    {a b w m : X} (ha : a ∈ U) (hb : b ∈ U) (hw : w ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hm : Divides a b t m) :
    sinh (dist a b / R) * cosh (dist m w / R) ≤
    sinh ((1-t) * (dist a b / R)) * cosh (dist a w / R) +
    sinh (t * (dist a b / R)) * cosh (dist b w / R) := by
  obtain ⟨γ, h₀, h₁, hcont, hγ⟩ := hs.unit_path a b
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ U :=
    hc _ ha _ hb _ hs _ (hγ.divides h₀ h₁ hs)
  have hmt : γ t = m := by
    have hr := hcat.radial ht (hγ.divides h₀ h₁ ht) hm
    rw [dist_self] at hr
    exact dist_eq_zero.mp (by nlinarith only [hr])
  let g (x : ℝ) := cosh (dist (γ x) w / R)
  have hg : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have hmid (p d : ℝ) (hd : 0 < d) (hl : p-d ∈ Icc (0 : ℝ) 1) (hr : p+d ∈ Icc (0 : ℝ) 1) :
      2*cosh (d*(dist a b / R))*g p ≤ g (p-d) + g (p+d) := by
    have h' := h _ (hmem _ hl) _ (hmem _ hr) _ hw _ (hγ.half hl hr)
    rw [hγ _ hl _ hr, abs_of_pos (by linarith : 0 < p+d-(p-d)),
      show (p+d-(p-d))*dist a b / (2*R) = d*(dist a b / R) by ring,
      show (p-d+(p+d))/2 = p by ring] at h'
    exact h'
  simpa only [g, h₀, h₁, hmt] using le_sinh_chord (div_nonneg dist_nonneg hR.le) g hg hmid ht

end PhysicalMemory
