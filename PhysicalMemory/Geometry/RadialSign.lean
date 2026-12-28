module

public import PhysicalMemory.Geometry.Radial
public import PhysicalMemory.Geometry.FirstEigenvalue

/-!
# Hessian comparison for either sign of curvature

Along each ray, compare the Hessian of half the squared distance with
the metric. Give the difference the sign σ dictated by the curvature bound.
At a first contact with an eigenvalue −ε of this signed difference,
the Riccati equation gives a strictly positive derivative for the
shifted quadratic form, which would be reaching zero from above.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E}
  {f : E → ℝ} {V : E → E} {W : Set E}

namespace RadialField

/-- At a first contact the derivative of the metric cancels. The
connection terms in the derivative of N cancel by symmetry. -/
private theorem contact {c : ℝ → E} {y w : E} {t ε : ℝ} {N : E → E →L[ℝ] E}
    {T : E →L[ℝ] E →L[ℝ] E}
    (hg : DifferentiableAt ℝ g (c t)) (ht : 0 < t) (he : ε ∈ Ioo 0 1)
    (hc : HasDerivAt c y t) (hN : HasFDerivAt N T (c t))
    (hw : 0 < g (c t) w w) (heig : N (c t) w = (-ε) • w)
    (hs : ∀ u, g (c t) (N (c t) u) w = g (c t) (N (c t) w) u)
    (hs' : ∀ u, g (c t) u w = g (c t) w u)
    {σ : ℝ} (hσ : σ ≤ 1) {r z : E} (hr : 0 ≤ g (c t) r w)
    (hT : T (t • y) w = r - (σ • N (c t) (N (c t) w) + N (c t) w) +
      N (c t) z - (-ε) • z) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => g (c s) (N (c s) w) w + ε * g (c s) w w) d t := by
  have h₁ := hg.hasFDerivAt.comp_hasDerivAt t hc
  have h₂ := (hN.comp_hasDerivAt t hc).clm_apply (hasDerivAt_const t w)
  have h₃ := hasDerivAt_const t w
  have hd := (((h₁.clm_apply h₂).clm_apply h₃).add
    (((h₁.clm_apply h₃).clm_apply h₃).const_mul ε))
  have h₄ : HasDerivAt (fun s => g (c s) (N (c s) w) w + ε * g (c s) w w)
      (g (c t) (T y w) w) t := by
    refine hd.congr_deriv ?_
    simp [heig]
  refine ⟨_, ?_, h₄⟩
  have h₅ : t * g (c t) (T y w) w = g (c t) r w + ε * (1 - σ * ε) * g (c t) w w := by
    have hh := congrArg (fun v => g (c t) v w) hT
    rw [map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul] at hh
    rw [hh]
    simp only [map_sub, sub_apply, map_add, add_apply, hs z, heig, map_smul,
      smul_apply, smul_eq_mul, hs' z]
    ring
  apply pos_of_mul_pos_right _ ht.le
  rw [h₅]
  have hε : σ * ε < 1 := (mul_le_of_le_one_left he.1.le hσ).trans_lt he.2
  exact add_pos_of_nonneg_of_pos hr (mul_pos (mul_pos he.1 (sub_pos.mpr hε)) hw)

private theorem defect_sign [FiniteDimensional ℝ E] (h : RadialField g Γ 0 f V W)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hk : ∀ x ∈ W, ∀ u v, 0 ≤ g x (σ • curv Γ x u v u) v)
    {c c' : ℝ → E} {ℓ : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = t • c' t)
    (h0 : Tendsto (fun t => defect Γ 0 f V (c t)) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioc 0 ℓ) : ∀ v, 0 ≤ g (c t) (σ • defect Γ 0 f V (c t) v) v := by
  have hs (s : ℝ) (hs : s ∈ Ioc 0 ℓ) (u v : E) :
      g (c s) (σ • defect Γ 0 f V (c s) u) v = g (c s) (σ • defect Γ 0 f V (c s) v) u := by
    simp [defect, h.symm (hm s hs) u v, h.leviCivita.symm _ (hm s hs) u v]
  have hg (s : ℝ) (hs : s ∈ Ioc 0 ℓ) := h.leviCivita.metric _ (hm s hs)
  have hN (s : ℝ) (hs : s ∈ Ioc 0 ℓ) :=
    (h.differentiableAt_defect (hm s hs)).hasFDerivAt.const_smul σ
  refine nonneg_of_first_eigenvalue (g := fun s => g (c s))
    (N := fun s => σ • defect Γ 0 f V (c s))
    (fun s hs => ((hg s hs).continuousAt.comp (hc s hs).continuousAt).continuousWithinAt)
    (fun s hs => ((hN s hs).continuousAt.comp (hc s hs).continuousAt).continuousWithinAt)
    (by simpa using h0.const_smul σ) (fun s hs => h.leviCivita.pos _ (hm s hs)) hs
    (fun s hs => h.leviCivita.symm _ (hm s hs)) ?_ t ht
  intro ε he s hmem w hw heig
  have hσ' : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine contact (hg s hmem).differentiableAt hmem.1 he (hc s hmem) (hN s hmem)
    (h.leviCivita.pos _ (hm s hmem) w hw) heig (fun u => hs s hmem u w)
    (fun u => h.leviCivita.symm _ (hm s hmem) u w) hσ'
    (hk _ (hm s hmem) (V (c s)) w) (z := Γ (c s) (V (c s)) w) ?_
  have hz : σ • Γ (c s) (V (c s)) (defect Γ 0 f V (c s) w) =
      (-ε) • Γ (c s) (V (c s)) w := by
    change σ • defect Γ 0 f V (c s) w = (-ε) • w at heig
    rw [← map_smul, heig, map_smul]
  rw [← hV s hmem, ← hz]
  simp only [Pi.smul_apply, smul_apply, h.fderiv_defect_zero (hm s hmem)]
  rcases hσ with rfl | rfl <;> simp <;> abel

/-- The Hessian of the half squared distance dominates the metric along
a ray in nonpositive curvature. It suffices that the defect tends to zero. -/
theorem defect_nonneg [FiniteDimensional ℝ E] (h : RadialField g Γ 0 f V W)
    (hk : ∀ x ∈ W, ∀ u v, 0 ≤ g x (curv Γ x u v u) v)
    {c c' : ℝ → E} {ℓ : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = t • c' t)
    (h0 : Tendsto (fun t => defect Γ 0 f V (c t)) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioc 0 ℓ) : ∀ v, 0 ≤ g (c t) (defect Γ 0 f V (c t) v) v := by
  simpa using h.defect_sign (σ := 1) (.inl rfl) (by simpa using hk) hc hm hV h0 ht

/-- In nonnegative curvature the metric bounds the Hessian from above. -/
theorem defect_nonpos [FiniteDimensional ℝ E] (h : RadialField g Γ 0 f V W)
    (hk : ∀ x ∈ W, ∀ u v, g x (curv Γ x u v u) v ≤ 0)
    {c c' : ℝ → E} {ℓ : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = t • c' t)
    (h0 : Tendsto (fun t => defect Γ 0 f V (c t)) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioc 0 ℓ) : ∀ v, g (c t) (defect Γ 0 f V (c t) v) v ≤ 0 := by
  simpa using h.defect_sign (σ := -1) (.inr rfl) (by simpa using hk) hc hm hV h0 ht

private theorem tendsto_defect {c c' : ℝ → E} {M : ℝ}
    (hM : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖defect Γ 0 f V (c t)‖ ≤ M * |t| ∧ ‖Γ (c t) (c' t)‖ ≤ M) :
    Tendsto (fun t => defect Γ 0 f V (c t)) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun s => M * |s|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).abs.const_mul M).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact squeeze_zero_norm' (hM.mono fun _ hs => hs.1) hl

/-- Hessian lower bound with linear control near the centre. -/
theorem defect_nonneg_of_eventually [FiniteDimensional ℝ E] (h : RadialField g Γ 0 f V W)
    (hk : ∀ x ∈ W, ∀ u v, 0 ≤ g x (curv Γ x u v u) v)
    {c c' : ℝ → E} {ℓ M : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = t • c' t)
    (hM : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖defect Γ 0 f V (c t)‖ ≤ M * |t| ∧ ‖Γ (c t) (c' t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ioc 0 ℓ) : ∀ v, 0 ≤ g (c t) (defect Γ 0 f V (c t) v) v := by
  exact h.defect_nonneg hk hc hm hV (tendsto_defect hM) ht

/-- Hessian upper bound with linear control near the centre. -/
theorem defect_nonpos_of_eventually [FiniteDimensional ℝ E] (h : RadialField g Γ 0 f V W)
    (hk : ∀ x ∈ W, ∀ u v, g x (curv Γ x u v u) v ≤ 0)
    {c c' : ℝ → E} {ℓ M : ℝ} (hc : ∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t)
    (hm : ∀ t ∈ Ioc 0 ℓ, c t ∈ W) (hV : ∀ t ∈ Ioc 0 ℓ, V (c t) = t • c' t)
    (hM : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖defect Γ 0 f V (c t)‖ ≤ M * |t| ∧ ‖Γ (c t) (c' t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ioc 0 ℓ) : ∀ v, g (c t) (defect Γ 0 f V (c t) v) v ≤ 0 := by
  exact h.defect_nonpos hk hc hm hV (tendsto_defect hM) ht

end RadialField

end PhysicalMemory
