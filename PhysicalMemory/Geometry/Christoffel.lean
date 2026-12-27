module

public import PhysicalMemory.Geometry.Curvature

/-!
# The connection of a metric in a chart

The connection given by the formula of Christoffel. If the curvature is constant close to a dense set of points, it is
constant.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- The symbols with three lower indices, for the derivative `D` of the metric. -/
noncomputable def lowered (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (D + D.flip -
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ : (E →L[ℝ] E →L[ℝ] ℝ) ≃ₗᵢ[ℝ]
      _).toContinuousLinearEquiv.toContinuousLinearMap.comp
      D.flip)

theorem lowered_apply (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (v w z : E) :
    lowered D v w z = (D v w z + D w v z - D z v w) / 2 := by
  simp [lowered]; ring

/-- The connection of the metric `g`. -/
noncomputable def christoffel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (g x).inverse).comp (lowered (fderiv ℝ g x))

theorem isInvertible_of_pos [FiniteDimensional ℝ E] {β : E →L[ℝ] E →L[ℝ] ℝ} (hp : ∀ v, v ≠ 0 → 0 < β v v) :
    β.IsInvertible := by
  have h1 : Function.Injective β.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra k
    have := hp v k
    rw [show β v = 0 from hv, zero_apply] at this
    exact this.false
  have h2 : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq β.toLinearMap h1 h2).toContinuousLinearEquiv, by ext; rfl⟩

theorem apply_christoffel [FiniteDimensional ℝ E] {x : E} (hp : ∀ v, v ≠ 0 → 0 < g x v v) (v w z : E) :
    g x (christoffel g x v w) z = (fderiv ℝ g x v w z + fderiv ℝ g x w v z - fderiv ℝ g x z v w) / 2 := by
  rw [← lowered_apply]
  have := congrArg (fun T : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ => T (lowered (fderiv ℝ g x) v w))
    (isInvertible_of_pos hp).self_comp_inverse
  exact congrArg (fun T : E →L[ℝ] ℝ => T z) this

theorem contDiffOn_christoffel [FiniteDimensional ℝ E] (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) : ContDiffOn ℝ ∞ (christoffel g) U := by
  have hc : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun x => (g x).inverse) U := fun x hx => by
    obtain ⟨e, he⟩ := isInvertible_of_pos (hp x hx)
    have h3 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g x) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact h3.comp_contDiffWithinAt x (hg x hx)
  have h3 : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ g x).flip) U :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn h1
  have h4 : ContDiffOn ℝ ∞ (fun x => lowered (fderiv ℝ g x)) U :=
    ((h1.add h3).sub (contDiffOn_const.clm_comp h3)).const_smul _
  exact ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.comp_contDiffOn h2).clm_comp h4

theorem leviCivita_christoffel [FiniteDimensional ℝ E] (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : ∀ x ∈ U, ∀ v w, g x v w = g x w v) (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) :
    LeviCivita g (christoffel g) U := by
  have hd : ∀ x ∈ U, HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hs' : ∀ x ∈ U, ∀ z v w, fderiv ℝ g x z v w = fderiv ℝ g x z w v := fun x hx z v w => by
    have k1 := ((hd x hx).clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
    have k2 := ((hd x hx).clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const v x)
    have k3 := congrArg (fun T : E →L[ℝ] ℝ => T z) (k1.unique (k2.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds hx] with y hy using hs y hy v w)))
    simpa using k3
  refine ⟨hs, hp, fun x hx v w => ?_, hd, fun x hx z v w => ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_forall (hp x hx) fun z => ?_)
    rw [map_sub, hs x hx z, hs x hx z, apply_christoffel (hp x hx), apply_christoffel (hp x hx), hs' x hx z v w]
    ring
  · rw [hs x hx v, apply_christoffel (hp x hx), apply_christoffel (hp x hx), hs' x hx z w v, hs' x hx w z v,
      hs' x hx v z w]
    ring

theorem contDiffOn_curv [FiniteDimensional ℝ E] (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) (ζ ξ η : E) :
    ContDiffOn ℝ ∞ (fun x => curv (christoffel g) x ζ ξ η) U := by
  have h1 := contDiffOn_christoffel hU hg hp
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (christoffel g)) U := h1.fderiv_of_isOpen hU (by simp)
  have h3 : ∀ v w, ContDiffOn ℝ ∞ (fun x => christoffel g x v w) U := fun v w =>
    (h1.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h4 : ∀ u v w, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (christoffel g) x u v w) U := fun u v w =>
    ((h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact (((h4 _ _ _).sub (h4 _ _ _)).add ((h1.clm_apply contDiffOn_const).clm_apply (h3 _ _))).sub
    ((h1.clm_apply contDiffOn_const).clm_apply (h3 _ _))

/-- The curvature of `g` at `x` is that of a space of constant curvature `k`. -/
def CurvatureAt (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) (k : ℝ) : Prop :=
  ∀ ζ ξ η, curv (christoffel g) x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)

omit [NormedSpace ℝ E] in
/-- A continuous function that vanishes close to a dense set of points vanishes. -/
theorem eq_zero_of_dense {G : Type*} [NormedAddCommGroup G] {F : E → G} (hU : IsOpen U) (hF : ContinuousOn F U)
    (h : ∀ O ⊆ U, IsOpen O → O.Nonempty → ∃ x ∈ O, F x = 0) : ∀ x ∈ U, F x = 0 := fun x hx => by
  by_contra k
  have h1 := (hF.continuousAt (hU.mem_nhds hx)).eventually_ne k
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem h1 (hU.mem_nhds hx))
  obtain ⟨y, hy, hy'⟩ := h O (fun y hy => (hO hy).2) hOo ⟨x, hxO⟩
  exact (hO hy).1 hy'

/-- If the curvature is constant close to a dense set of points of a connected set, it is constant. -/
theorem exists_curvatureAt_of_dense [FiniteDimensional ℝ E] [Nontrivial E] (h2 : ∀ v : E, ∃ w, ∀ a b : ℝ, v ≠ 0 →
      a • v + b • w = 0 → a = 0 ∧ b = 0) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : ContDiffOn ℝ ∞ g U) (hs : ∀ x ∈ U, ∀ v w, g x v w = g x w v) (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v)
    (h : ∀ O ⊆ U, IsOpen O → O.Nonempty → ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∃ k, ∀ x ∈ O', CurvatureAt g x k) :
    ∃ k, ∀ x ∈ U, CurvatureAt g x k := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨w, hw⟩ := h2 v
  have hgc : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U := fun a b =>
    (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let N (x : E) : ℝ := g x (curv (christoffel g) x v w w) v
  let G (x : E) : ℝ := g x v v * g x w w - g x v w * g x v w
  have hN : ContDiffOn ℝ ∞ N U := (hg.clm_apply (contDiffOn_curv hU hg hp v w w)).clm_apply contDiffOn_const
  have hG : ContDiffOn ℝ ∞ G U := ((hgc v v).mul (hgc w w)).sub ((hgc v w).mul (hgc v w))
  have hG0 : ∀ x ∈ U, 0 < G x := fun x hx => by
    have h0 := hp x hx v hv
    have h1 : (-g x v w) • v + g x v v • w ≠ 0 := fun k => h0.ne' (hw _ _ hv k).2
    have h3 := hp x hx _ h1
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs x hx w v] at h3
    have h4 : 0 < g x v v * G x := by simp only [G]; linarith
    exact pos_of_mul_pos_right h4 h0.le
  let κ (x : E) : ℝ := N x * (G x)⁻¹
  have hκ : ContDiffOn ℝ ∞ κ U := hN.mul (hG.inv fun x hx => (hG0 x hx).ne')
  have hκ' : ∀ x ∈ U, ∀ k, CurvatureAt g x k → κ x = k := fun x hx k hk => by
    have h1 : N x = k * G x := by
      simp only [N, G, hk v w w, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, hs x hx w v]; ring
    rw [show κ x = N x * (G x)⁻¹ from rfl, h1, mul_assoc, mul_inv_cancel₀ (hG0 x hx).ne', mul_one]
  have hd : ∀ x ∈ U, fderiv ℝ κ x = 0 := by
    refine eq_zero_of_dense hU (hκ.continuousOn_fderiv_of_isOpen hU (by simp)) fun O hO hOo hOn => ?_
    obtain ⟨O', h1, h3, ⟨x, hx⟩, k, hk⟩ := h O hO hOo hOn
    refine ⟨x, h1 hx, ?_⟩
    have h4 : κ =ᶠ[𝓝 x] fun _ => k := by
      filter_upwards [h3.mem_nhds hx] with y hy using hκ' y (hO (h1 hy)) k (hk y hy)
    rw [h4.fderiv_eq, fderiv_const_apply]
  obtain ⟨k, hk⟩ := hU.exists_is_const_of_fderiv_eq_zero hUc (hκ.differentiableOn (by simp)) hd
  refine ⟨k, fun x hx ζ ξ η => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_dense hU (F := fun x => curv (christoffel g) x ζ ξ η - k • (g x ξ η • ζ - g x ζ η • ξ)) ?_
    (fun O hO hOo hOn => ?_) x hx
  · exact (contDiffOn_curv hU hg hp ζ ξ η).continuousOn.sub
      ((((hgc ξ η).smul contDiffOn_const).sub ((hgc ζ η).smul contDiffOn_const)).const_smul k).continuousOn
  · obtain ⟨O', h1, -, ⟨x, hx⟩, k', hk'⟩ := h O hO hOo hOn
    have h3 := hκ' x (hO (h1 hx)) k' (hk' x hx)
    rw [hk x (hO (h1 hx))] at h3
    exact ⟨x, h1 hx, sub_eq_zero.2 (h3 ▸ hk' x hx ζ ξ η)⟩

end PhysicalMemory
