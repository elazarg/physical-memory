module

public import PhysicalMemory.Geometry.SectionTensor
public import PhysicalMemory.Geometry.Directions

/-!
# Schur's lemma for a metric in a chart

Differentiate the constant-sectional-curvature identity with a variable
coefficient. In the cyclic sum, all the connection terms cancel. Two
orthogonal directions perpendicular to a given vector then show that
the coefficient has zero derivative along that vector.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Filter Topology Module
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {a : E} {U : Set E}

private theorem curv_deriv (h : ContDiffAt ℝ 2 Γ a) (x y z w : E) :
    fderiv ℝ (fun b => curv Γ b y z w) a x =
      fderiv ℝ (fderiv ℝ Γ) a x y z w - fderiv ℝ (fderiv ℝ Γ) a x z y w +
      (fderiv ℝ Γ a x y (Γ a z w) + Γ a y (fderiv ℝ Γ a x z w)) -
      (fderiv ℝ Γ a x z (Γ a y w) + Γ a z (fderiv ℝ Γ a x y w)) := by
  have d := (h.differentiableAt two_ne_zero).hasFDerivAt
  have dd := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have c (v : E) := hasFDerivAt_const (𝕜 := ℝ) v a
  have t (v u : E) := ((dd.clm_apply (c v)).clm_apply (c u)).clm_apply (c w)
  have s (v u : E) := (d.clm_apply (c v)).clm_apply ((d.clm_apply (c u)).clm_apply (c w))
  have he := congrArg (fun L : E →L[ℝ] E => L x) ((((t y z).sub (t z y)).add (s y z)).sub (s z y)).fderiv
  simpa [curv, add_comm] using! he

/-- Coordinate form of the second Bianchi identity. In the cyclic sum
the two input slots need no connection terms. -/
theorem second_bianchi (h : ContDiffAt ℝ 2 Γ a) (x y z w : E) :
    let D := fun r s t => fderiv ℝ (fun b => curv Γ b s t w) a r +
      Γ a r (curv Γ a s t w) - curv Γ a s t (Γ a r w)
    D x y z + D y z x + D z x y = 0 := by
  have hs := h.isSymmSndFDerivAt (by norm_num)
  dsimp only
  rw [curv_deriv h, curv_deriv h, curv_deriv h, hs x y, hs y z, hs z x]
  simp only [curv, map_add, map_sub]
  abel

private theorem model_deriv {k : E → ℝ} (hk : DifferentiableAt ℝ k a) (hg : DifferentiableAt ℝ g a)
    (hc : ∀ᶠ b in 𝓝 a, CurvatureAt g b (k b)) (x y z w : E) :
    fderiv ℝ (fun b => curv (christoffel g) b y z w) a x =
      fderiv ℝ k a x • (g a z w • y - g a y w • z) +
      k a • (fderiv ℝ g a x z w • y - fderiv ℝ g a x y w • z) := by
  have eq : (fun b => curv (christoffel g) b y z w) =ᶠ[𝓝 a]
      (fun b => k b • (g b z w • y - g b y w • z)) := hc.mono fun _ h => h y z w
  have d (v : E) := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const v a)).clm_apply (hasFDerivAt_const w a)
  have h := hk.hasFDerivAt.smul (((d z).smul_const y).sub ((d y).smul_const z))
  rw [eq.fderiv_eq]
  simpa [add_comm] using! congrArg (fun L : E →L[ℝ] E => L x) h.fderiv

/-- In dimension at least three a unit vector can be chosen perpendicular
to two given vectors, even if they are dependent. -/
theorem exists_common_orthogonal [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hd : 3 ≤ finrank ℝ E) (hp : ∀ x ≠ 0, 0 < B x x) (u v : E) :
    ∃ w, B w w = 1 ∧ B u w = 0 ∧ B v w = 0 := by
  let L := (B u).toLinearMap.prod (B v).toLinearMap
  have h : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod, finrank_self]; omega)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨c,_,hc⟩ := exists_unit hp hne
  have he : (B u x, B v x) = ((0:ℝ), (0:ℝ)) := hx
  simp only [Prod.mk.injEq] at he
  exact ⟨c • x, hc, by simp [he.1], by simp [he.2]⟩

variable [FiniteDimensional ℝ E]

private theorem schur_deriv {k : E → ℝ} (h : LeviCivita g (christoffel g) U)
    (hd : 3 ≤ finrank ℝ E) (ha : a ∈ U) (hΓ : ContDiffAt ℝ 2 (christoffel g) a)
    (hk : DifferentiableAt ℝ k a) (hc : ∀ᶠ b in 𝓝 a, CurvatureAt g b (k b)) :
    fderiv ℝ k a = 0 := by
  ext x
  obtain ⟨y,hy,hxy⟩ := exists_orthogonal (h.pos a ha) (by omega) x
  obtain ⟨z,hz,hxz,hyz⟩ := exists_common_orthogonal hd (h.pos a ha) x y
  have hb := second_bianchi hΓ x y z z
  have hm := model_deriv hk (h.metric a ha).differentiableAt hc
  have ht := h.torsion a ha
  have hs := h.symm a ha
  have h0 := hc.self_of_nhds
  unfold CurvatureAt at h0
  dsimp only at hb
  rw [hm, hm, hm] at hb
  simp only [h0, h.compatible a ha, hz, hxz, hyz, one_smul, zero_smul, map_sub, map_smul, map_zero,
    ht y x, ht z x, ht z y] at hb
  have he : fderiv ℝ k a x • y - fderiv ℝ k a y • x = 0 := by
    linear_combination (norm := module) hb
  have eq := congrArg (g a y) he
  simpa [hs y x, hy, hxy] using eq

/-- Schur's theorem on a connected coordinate domain. No regularity
assumption on the function of sectional curvatures is necessary. -/
theorem LeviCivita.schur {k : E → ℝ} (h : LeviCivita g (christoffel g) U)
    (hd : 3 ≤ finrank ℝ E) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hg : ContDiffOn ℝ ∞ g U) (hc : ∀ x ∈ U, CurvatureAt g x (k x)) :
    ∃ c, ∀ x ∈ U, k x = c := by
  have hk (x : E) (hx : x ∈ U) : DifferentiableAt ℝ k x := by
    obtain ⟨v,hv,_⟩ := exists_orthogonal (h.pos x hx) (by omega) 0
    obtain ⟨w,hw,hvw⟩ := exists_orthogonal (h.pos x hx) (by omega) v
    let N (y : E) := g y (curv (christoffel g) y v w w) v
    let G (y : E) := g y v v * g y w w - g y v w * g y w v
    have hN : DifferentiableAt ℝ N x :=
      (((hg.clm_apply (contDiffOn_curv hU hg h.pos v w w)).clm_apply contDiffOn_const).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
    have d (u z : E) : DifferentiableAt ℝ (fun y => g y u z) x :=
      (((h.metric x hx).clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z x)).differentiableAt
    have hG : DifferentiableAt ℝ G x := ((d v v).mul (d w w)).sub ((d v w).mul (d w v))
    have hn : G x ≠ 0 := by simp [G,hv,hw,hvw]
    refine (hN.mul (hG.inv hn)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx, hG.continuousAt.eventually_ne hn] with y hy hy'
    change k y = N y * (G y)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hy').mpr
    simp only [N, G, hc y hy v w w, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    ring
  refine hU.exists_is_const_of_fderiv_eq_zero hconn (fun x hx => (hk x hx).differentiableWithinAt) ?_
  intro x hx
  exact schur_deriv h hd hx
    (((contDiffOn_christoffel hU hg h.pos).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    (hk x hx) ((hU.eventually_mem hx).mono hc)

end PhysicalMemory
