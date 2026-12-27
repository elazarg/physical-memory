module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Curvature in a chart

The curvature of a connection `Γ` on an open set of a vector space, and the equation that a function with
`Hess f = l • g` satisfies. If there are enough such functions, the curvature at a point is that of a space of constant
curvature. This is Section 3 of `notes/CURVATURE.md`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curvature `R(ξ, η) w` of the connection `Γ` at `x`. -/
noncomputable def curv (Γ : E → E →L[ℝ] E →L[ℝ] E) (x ξ η w : E) : E :=
  fderiv ℝ Γ x ξ η w - fderiv ℝ Γ x η ξ w + Γ x ξ (Γ x η w) - Γ x η (Γ x ξ w)

/-- `Γ` is the connection of the metric `g` at the points of `U`. -/
structure LeviCivita (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E) (U : Set E) : Prop where
  symm : ∀ x ∈ U, ∀ v w, g x v w = g x w v
  pos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v
  torsion : ∀ x ∈ U, ∀ v w, Γ x v w = Γ x w v
  metric : ∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x
  compatible : ∀ x ∈ U, ∀ z v w, fderiv ℝ g x z v w = g x (Γ x z v) w + g x v (Γ x z w)

/-- The curvature is skew. -/
theorem LeviCivita.skew {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (h : LeviCivita g Γ U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) (hg : DifferentiableAt ℝ (fderiv ℝ g) x) (hΓ : DifferentiableAt ℝ Γ x)
    (ξ η v w : E) : g x (curv Γ x ξ η v) w = -g x v (curv Γ x ξ η w) := by
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt g (fderiv ℝ g y) y := by
    filter_upwards [hU.mem_nhds hx] with y hy using h.metric y hy
  have h2 : ∀ a b : E, fderiv ℝ (fderiv ℝ g) x a b v w = g x (Γ x a (Γ x b v)) w + g x (Γ x b v) (Γ x a w) +
      g x (fderiv ℝ Γ x a b v) w + g x (Γ x a v) (Γ x b w) + g x v (Γ x a (Γ x b w)) +
      g x v (fderiv ℝ Γ x a b w) := fun a b => by
    have k1 : HasFDerivAt (fun y => fderiv ℝ g y b v w)
        ((((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) b)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (((ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) b)).hasFDerivAt.comp x hg.hasFDerivAt
    have k2 : ∀ u, HasFDerivAt (fun y => Γ y b u) (((ContinuousLinearMap.apply ℝ E u).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b)).comp (fderiv ℝ Γ x)) x := fun u =>
      ((ContinuousLinearMap.apply ℝ E u).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) b)).hasFDerivAt.comp x
        hΓ.hasFDerivAt
    have g0 := h.metric x hx
    have k3 := (g0.clm_apply (k2 v)).clm_apply (hasFDerivAt_const w x)
    have k4 := (g0.clm_apply (hasFDerivAt_const v x)).clm_apply (k2 w)
    have k5 := HasFDerivAt.unique (k1.congr_of_eventuallyEq (f₁ := fun y => g y (Γ y b v) w + g y v (Γ y b w)) (by
      filter_upwards [hU.mem_nhds hx] with y hy using (h.compatible y hy b v w).symm)) (k3.add k4)
    have k6 := congrArg (fun T : E →L[ℝ] ℝ => T a) k5
    simp [h.compatible x hx] at k6
    rw [k6]; ring
  have h3 := second_derivative_symmetric_of_eventually h1 hg.hasFDerivAt ξ η
  have h4 := congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) h3
  simp only [h2] at h4
  simp only [curv, map_add, map_sub, add_apply, sub_apply]
  linarith

/-- The Ricci identity for a function whose second derivative is `l` times the metric. -/
theorem LeviCivita.ricci {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} (h : LeviCivita g Γ U)
    {x : E} (hx : x ∈ U) (hΓ : DifferentiableAt ℝ Γ x) {f' : E → E →L[ℝ] ℝ} {l : E → ℝ} {l' : E →L[ℝ] ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f' ((ContinuousLinearMap.compL ℝ E E ℝ (f' y)).comp (Γ y) + l y • g y) y)
    (hl : HasFDerivAt l l' x) (ζ ξ η : E) :
    f' x (curv Γ x ζ ξ η) = l' ξ * g x ζ η - l' ζ * g x ξ η := by
  have g0 := h.metric x hx
  have h0 := hf.self_of_nhds
  have h1 := (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)).isBoundedBilinearMap.hasFDerivAt
    (ContinuousLinearMap.compL ℝ E E ℝ (f' x), Γ x)).comp x
      (((ContinuousLinearMap.compL ℝ E E ℝ).hasFDerivAt.comp x h0).prodMk hΓ.hasFDerivAt)).add (hl.smul g0)
  have h2 := congrArg (fun T : E →L[ℝ] ℝ => T η) (second_derivative_symmetric_of_eventually hf h1 ζ ξ)
  simp [h.compatible x hx] at h2
  simp only [curv, map_add, map_sub]
  have e1 := h.torsion x hx ξ ζ
  have e2 := h.symm x hx ζ (Γ x ξ η)
  have e3 := h.symm x hx ξ (Γ x ζ η)
  rw [e1] at h2
  linarith

/-! ### The algebra at one point -/

section Point

variable {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v)
include hs hp

omit hs in
theorem eq_zero_of_forall {v : E} (h : ∀ w, B w v = 0) : v = 0 := by
  by_contra k
  exact (hp v k).ne' (h v)

variable (h2 : ∀ v : E, ∃ w, ∀ a b : ℝ, v ≠ 0 → a • v + b • w = 0 → a = 0 ∧ b = 0)
  {R : E → E → E → E} (hR : ∀ ξ η v w, B (R ξ η v) w = -B v (R ξ η w))

/-- `R` is determined on `e` by the form `m`. -/
def Gradient (B : E →L[ℝ] E →L[ℝ] ℝ) (R : E → E → E → E) (e : E) (m : E →L[ℝ] ℝ) : Prop :=
  ∀ ζ ξ η, B e (R ζ ξ η) = m ξ * B ζ η - m ζ * B ξ η

omit hs hp in
theorem Gradient.combine {e e' : E} {m m' : E →L[ℝ] ℝ} (h : Gradient B R e m) (h' : Gradient B R e' m') (a b : ℝ) :
    Gradient B R (a • e + b • e') (a • m + b • m') := fun ζ ξ η => by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h ζ ξ η, h' ζ ξ η]
  ring

include hR in
theorem Gradient.eq_smul {e : E} {m : E →L[ℝ] ℝ} (h : Gradient B R e m) (he : e ≠ 0) :
    ∃ c : ℝ, ∀ ξ, m ξ = c * B e ξ := by
  have k := hp e he
  refine ⟨m e / B e e, fun ξ => ?_⟩
  have h1 := h e ξ e
  have h3 := hR e ξ e e
  rw [hs (R e ξ e) e] at h3
  rw [hs ξ e] at h1
  rw [div_mul_eq_mul_div, eq_div_iff k.ne']
  linarith

include h2 in
theorem Gradient.eq_zero {m : E →L[ℝ] ℝ} (h : Gradient B R 0 m) : m = 0 := by
  ext ξ
  by_contra k
  have hξ : ξ ≠ 0 := by rintro rfl; exact k (map_zero m)
  obtain ⟨w, hw⟩ := h2 ξ
  have h1 : (-m w) • ξ + m ξ • w = 0 := eq_zero_of_forall hp fun η => by
    have h3 := h ξ w η
    simp only [map_zero, zero_apply] at h3
    simp only [map_add, map_smul, smul_eq_mul]
    rw [hs η ξ, hs η w]; linarith
  exact k (hw _ _ hξ h1).2

include h2 hR in
/-- If `R` is given by a form for enough vectors, it is that of a space of constant curvature. -/
theorem exists_curvature (V : Set E) (hV : ∀ e ∈ V, ∃ m, Gradient B R e m)
    (hV0 : ∃ e ∈ V, e ≠ 0)
    (hline : ∀ w w', (∀ e ∈ V, B e w = 0) → (∀ e ∈ V, B e w' = 0) → w ≠ 0 → ∃ c : ℝ, w' = c • w) :
    ∃ k : ℝ, (∀ ζ ξ η, R ζ ξ η = k • (B ξ η • ζ - B ζ η • ξ)) ∧
      ∀ e m, Gradient B R e m → ∀ ξ, m ξ = -k * B e ξ := by
  obtain ⟨e₀, h0, h0'⟩ := hV0
  obtain ⟨m₀, hm₀⟩ := hV e₀ h0
  obtain ⟨c₀, hc₀⟩ := hm₀.eq_smul hs hp hR h0'
  have uniq : ∀ {e m m'}, Gradient B R e m → Gradient B R e m' → m = m' := fun {e m m'} h h' => by
    have k := h.combine h' 1 (-1)
    rw [one_smul, neg_one_smul, add_neg_cancel] at k
    have := k.eq_zero hs hp h2
    ext ξ
    have k1 := congrArg (fun T : E →L[ℝ] ℝ => T ξ) this
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at k1
    linarith
  -- the factor is the same for all vectors
  have key : ∀ e m, Gradient B R e m → ∀ ξ, m ξ = c₀ * B e ξ := by
    intro e m h
    rcases eq_or_ne e 0 with rfl | he
    · rw [h.eq_zero hs hp h2]; simp
    obtain ⟨c, hc⟩ := h.eq_smul hs hp hR he
    by_cases hd : ∃ a : ℝ, e = a • e₀
    · obtain ⟨a, rfl⟩ := hd
      have k := hm₀.combine hm₀ a 0
      rw [zero_smul, zero_smul, add_zero, add_zero] at k
      rw [uniq h k]
      intro ξ
      simp only [smul_apply, map_smul, smul_eq_mul, hc₀]; ring
    · have hne : e + e₀ ≠ 0 := fun k => hd ⟨-1, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left k⟩
      have k := h.combine hm₀ 1 1
      simp only [one_smul] at k
      obtain ⟨c', hc'⟩ := k.eq_smul hs hp hR hne
      have h1 : (c - c') • e + (c₀ - c') • e₀ = 0 := eq_zero_of_forall hp fun w => by
        have := hc' w
        simp only [add_apply, map_add, hc, hc₀] at this
        simp only [map_add, map_smul, smul_eq_mul]
        rw [hs w e, hs w e₀]; linarith
      have h3 : c - c' = 0 := by
        by_contra k'
        refine hd ⟨-((c₀ - c') / (c - c')), ?_⟩
        have h4 := congrArg (fun v => (c - c')⁻¹ • v) h1
        simp only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ k', one_smul] at h4
        rw [eq_neg_of_add_eq_zero_left h4, neg_smul]; congr 2; ring
      have h5 : c₀ - c' = 0 := by
        rw [h3, zero_smul, zero_add] at h1
        exact (smul_eq_zero.1 h1).resolve_right h0'
      intro ξ
      rw [hc, show c = c₀ by linarith]
  refine ⟨-c₀, fun ζ ξ η => ?_, fun e m h ξ => by rw [neg_neg]; exact key e m h ξ⟩
  -- the difference is skew and orthogonal to `V`
  let D (η : E) : E := R ζ ξ η - (-c₀) • (B ξ η • ζ - B ζ η • ξ)
  have d1 : ∀ η, ∀ e ∈ V, B e (D η) = 0 := fun η e he => by
    obtain ⟨m, hm⟩ := hV e he
    simp only [D, map_sub, map_smul, smul_eq_mul, hm ζ ξ η, key e m hm]; ring
  have d2 : ∀ v w, B (D v) w = -B v (D w) := fun v w => by
    simp only [D, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hR ζ ξ v w]
    rw [hs ζ w, hs ξ w, hs v ζ, hs v ξ, hs w ξ, hs w ζ]; ring
  have d3 : ∀ v, D v = 0 := fun v => by
    by_contra k
    obtain ⟨c, hc⟩ := hline (D v) (D (D v)) (d1 v) (d1 _) k
    have k1 := d2 (D v) (D v)
    rw [hc] at k1
    simp only [map_smul, smul_apply, smul_eq_mul] at k1
    have k2 := hp _ k
    have k3 : c = 0 := by
      have : c * B (D v) (D v) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right k2.ne'
    have k4 := d2 v (D v)
    rw [hc, k3, zero_smul, map_zero, neg_zero] at k4
    exact k2.ne' k4
  exact sub_eq_zero.1 (d3 η)

end Point

end PhysicalMemory
