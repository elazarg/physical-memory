module

public import PhysicalMemory.Ring
public import PhysicalMemory.SphereWaitChord
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Twelve operations on the sphere and in the hyperbolic plane

Shrink the integer configuration of `Ring.plane` about the north pole
in stereographic coordinates, or about i in the upper half-plane.
After rescaling, the distances converge to their planar values. The
strict inequalities then hold for all sufficiently small scales.
-/

@[expose] public section

namespace PhysicalMemory.Ring

open Filter Topology Real
open scoped UpperHalfPlane

private abbrev Point := ℕ × ℕ

private noncomputable def length (p q : Point) : ℝ :=
  √(((p.1 : ℝ) - q.1)^2 + ((p.2 : ℝ) - q.2)^2)

private theorem from_plane {X : Type} [MetricSpace X] [Nonempty X]
    (f : ℝ → Point → X) (r : ℝ) (hr : 0 < r)
    (h : ∀ p q, Tendsto (fun t => dist (f t p) (f t q) / (r*t))
      (𝓝[>] (0 : ℝ)) (𝓝 (length p q))) :
    Possible (World.rest X) program values := by
  let A : Point := (0,12)
  let B : Point := (13,0)
  let C : Point := (0,84)
  let y : Point := (0,0)
  let z : Point := (35,0)
  have h₁ := (((h A C).add (h B y)).add (h B z)).eventually_lt ((h A z).add (h C y))
    (by norm_num [length, A, B, C, y, z])
  have h₂ := (((h A y).add (h B C)).add (h B y)).eventually_lt ((h A z).add (h C z))
    (by norm_num [length, A, B, C, y, z])
  have h₃ := (((h A y).add (h B C)).add (h B z)).eventually_lt ((h A z).add (h C y))
    (by norm_num [length, A, B, C, y, z])
  obtain ⟨t, ht, u, v, w⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (h₁.and (h₂.and h₃))).exists
  apply possible_iff.mpr
  refine ⟨f t A, f t B, f t C, f t y, f t z, ?_, ?_, ?_⟩
  all_goals
    simp only [← add_div, div_lt_div_iff_of_pos_right (mul_pos hr ht)] at u v w
    assumption

/-- In both models the inverse trigonometric function has derivative
one at zero, and the auxiliary denominator tends to one. -/
private theorem ratio {g d : ℝ → ℝ} (hg : HasDerivAt g 1 0) (h₀ : g 0 = 0)
    (hd : DifferentiableAt ℝ d 0) (h₁ : d 0 = 1) (l : ℝ) :
    Tendsto (fun t : ℝ => g (t*l / √(d t)) / t) (𝓝[>] 0) (𝓝 l) := by
  have hs := hd.sqrt (by rw [h₁]; norm_num)
  have h : HasDerivAt (fun t => t*l / √(d t)) l 0 := by
    simpa [h₁] using! ((hasDerivAt_id' (0 : ℝ)).mul_const l).div hs.hasDerivAt
      (by simp [h₁])
  have hg' : HasDerivAt g 1 (0*l / √(d 0)) := by simpa using hg
  have hc := hasDerivAt_iff_tendsto_slope_zero.mp (hg'.comp (0 : ℝ) h)
  simpa [Function.comp_def, h₀, div_eq_mul_inv, mul_comm] using hc.mono_left (nhdsGT_le_nhdsNE 0)

private noncomputable def half (t : ℝ) (p : Point) : ℍ :=
  ⟨⟨2*t*p.1, 1 + 2*|t| * p.2⟩, by
    change 0 < 1 + 2*|t| * (p.2 : ℝ)
    positivity⟩

private theorem half_dist (p q : Point) (t : ℝ) (ht : 0 < t) :
    dist (half t p) (half t q) = 2 * arsinh (t * length p q /
      √((1 + 2*t*p.2) * (1 + 2*t*q.2))) := by
  have h : dist (half t p : ℂ) (half t q : ℂ) = 2*t*length p q := by
    apply (sq_eq_sq₀ dist_nonneg (by unfold length; positivity)).mp
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      mul_pow (2*t), length, sq_sqrt (by positivity)]
    simp [half, abs_of_pos ht]
    ring
  rw [UpperHalfPlane.dist_eq, h, mul_assoc 2 t, mul_div_mul_left _ _ two_ne_zero]
  simp [half, abs_of_pos ht]

/-- The seven required reads occur at rest in the hyperbolic upper half-plane. -/
theorem possible_hyperbolic : Possible (World.rest ℍ) program values := by
  apply from_plane half 2 two_pos
  intro p q
  let d (t : ℝ) := (1 + 2*t*p.2) * (1 + 2*t*q.2)
  have h := ratio (g := arsinh) (d := d) (by simpa using hasDerivAt_arsinh 0)
    arsinh_zero (by unfold d; fun_prop) (by simp [d]) (length p q)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [half_dist p q t ht, mul_div_mul_left _ _ two_ne_zero]

private noncomputable def den (t : ℝ) (p : Point) :=
  1 + t^2 * ((p.1 : ℝ)^2 + (p.2 : ℝ)^2)

private theorem den_pos (t : ℝ) (p : Point) : 0 < den t p := by
  unfold den
  positivity

private noncomputable def vec (t : ℝ) (p : Point) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2*t*p.1, 2*t*p.2, 2 - den t p]

private theorem inner_vec (t : ℝ) (p q : Point) :
    inner ℝ (vec t p) (vec t q) = den t p * den t q - 2*t^2 * (length p q)^2 := by
  rw [length, sq_sqrt (by positivity)]
  simp [vec, den, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private noncomputable def stereo (R : Set.Ioi (0 : ℝ)) (t : ℝ) (p : Point) : RoundSphere R :=
  ⟨(den t p)⁻¹ • vec t p, by
    have h : inner ℝ (vec t p) (vec t p) = (den t p)^2 := by
      rw [inner_vec]
      simp [length, sq]
    rw [real_inner_self_eq_norm_sq] at h
    have hv := (sq_eq_sq₀ (norm_nonneg _) (den_pos t p).le).mp h
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (den_pos t p)),
      inv_mul_cancel₀ (den_pos t p).ne']⟩

private theorem stereo_dist (R : Set.Ioi (0 : ℝ)) (t : ℝ) (ht : 0 < t) (p q : Point) :
    dist (stereo R t p).1 (stereo R t q).1 = 2*t*length p q / √(den t p * den t q) := by
  have hp := den_pos t p
  have hq := den_pos t q
  apply (sq_eq_sq₀ dist_nonneg (by unfold length; positivity)).mp
  rw [dist_eq_norm, norm_sub_sq_real, (stereo R t p).2, (stereo R t q).2,
    div_pow, sq_sqrt (by positivity)]
  simp only [stereo, real_inner_smul_left, real_inner_smul_right, inner_vec]
  field_simp
  ring

private theorem arc_dist {R : Set.Ioi (0 : ℝ)} (a b : RoundSphere R) :
    dist a b = 2*(R : ℝ) * arcsin (dist a.1 b.1 / 2) := by
  have hr : 0 < (R : ℝ) := R.2
  have h : dist a b / (2*(R : ℝ)) ≤ π/2 := by
    rw [div_le_iff₀ (by positivity), RoundSphere.dist_eq]
    linarith only [mul_le_mul_of_nonneg_left (arccos_le_pi (inner ℝ a.1 b.1)) hr.le]
  rw [RoundSphere.chord, mul_div_cancel_left₀ _ two_ne_zero,
    arcsin_sin (le_trans (neg_nonpos.mpr pi_div_two_pos.le) (by positivity)) h,
    mul_div_cancel₀ _ (by positivity)]

/-- Every radius of the round two-sphere permits the seven reads. -/
theorem possible_sphere (R : Set.Ioi (0 : ℝ)) :
    Possible (World.rest (RoundSphere R)) program values := by
  have hr : 0 < (R : ℝ) := R.2
  apply from_plane (stereo R) (2*(R : ℝ)) (by positivity)
  intro p q
  let d (t : ℝ) := den t p * den t q
  have hg : HasDerivAt arcsin 1 0 := by
    simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have h := ratio (d := d) hg arcsin_zero (by unfold d den; fun_prop)
    (by simp [d, den]) (length p q)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [arc_dist, stereo_dist R t ht, mul_div_mul_left _ _ (by positivity)]
  congr 2
  unfold d
  ring

end PhysicalMemory.Ring
