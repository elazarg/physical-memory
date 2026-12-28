module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Polarization of the second and third derivatives

The geodesic equation gives derivatives of an exponential map along rays.
Recover the mixed derivatives needed for the metric in normal coordinates
from these diagonal values.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {Γ : E → E →L[ℝ] E →L[ℝ] E} {a : E}

/-- Differentiating a field of symmetric bilinear maps preserves symmetry
in the two original arguments. -/
theorem fderiv_bilinear_symm (hd : DifferentiableAt ℝ Γ a)
    (hs : ∀ᶠ x in 𝓝 a, ∀ v w, Γ x v w = Γ x w v) (u v w : E) :
    fderiv ℝ Γ a u v w = fderiv ℝ Γ a u w v := by
  have h₁ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v a)).clm_apply (hasFDerivAt_const w a)
  have h₂ := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w a)).clm_apply (hasFDerivAt_const v a)
  have eq := h₁.unique (h₂.congr_of_eventuallyEq (hs.mono fun x hx => hx v w))
  simpa using congrArg (fun L : E →L[ℝ] E => L u) eq

/-- Polarize the quadratic term of the geodesic equation. -/
theorem jet_polar_two (hf : ContDiffAt ℝ 4 F 0) (hs : ∀ v w, Γ a v w = Γ a w v)
    (h₂ : ∀ v, fderiv ℝ (fderiv ℝ F) 0 v v = -Γ a v v) (u v : E) :
    fderiv ℝ (fderiv ℝ F) 0 u v = -Γ a u v := by
  have h := h₂ (u + v)
  have ht := hf.isSymmSndFDerivAt (by norm_num) v u
  simp only [map_add, add_apply, ht, hs v u] at h
  linear_combination (norm := module) (1 / 2 : ℝ) • (h - h₂ u - h₂ v)

/-- Subtract the cubic identity at `u - v` from that at `u + v`.
After removing the pure cubic term in `v`, only the terms with exactly
one argument `v` remain. -/
theorem jet_polar_three (hf : ContDiffAt ℝ 4 F 0) (hs : ∀ v w, Γ a v w = Γ a w v)
    (hs' : ∀ u v w, fderiv ℝ Γ a u v w = fderiv ℝ Γ a u w v)
    (h₃ : ∀ v, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 v v v =
      -fderiv ℝ Γ a v v v + (2 : ℝ) • Γ a v (Γ a v v)) (u v : E) :
    (3 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) 0 u u v =
      -fderiv ℝ Γ a v u u - (2 : ℝ) • fderiv ℝ Γ a u u v +
      (2 : ℝ) • Γ a v (Γ a u u) + (4 : ℝ) • Γ a u (Γ a u v) := by
  have hF := hf.fderiv_right (m := 3) (by norm_num)
  have h₁ := hF.isSymmSndFDerivAt (by norm_num) v u
  have h₂ := fderiv_bilinear_symm
    ((hF.fderiv_right (m := 2) (by norm_num)).differentiableAt two_ne_zero)
    ((hf.eventually (by norm_num)).mono fun x hx => hx.isSymmSndFDerivAt (by norm_num)) u v u
  have hp := h₃ (u + v)
  have hm := h₃ (u - v)
  simp only [map_add, add_apply, map_sub, sub_apply,
    h₁, h₂, hs v u, hs' u v u] at hp hm
  linear_combination (norm := module) (1 / 2 : ℝ) • (hp - hm) - h₃ v

end PhysicalMemory
