module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicalMemory.Geometry.Jacobi
public import PhysicalMemory.Geometry.Christoffel

/-!
# The flows of the symmetries of a plane wave

For every time there is a solution of the Jacobi equation that vanishes there, with any given momentum. Each solution
gives a group of maps that preserve the order.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

namespace WaveForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : WaveForm F)

/-- A solution `β` of the Jacobi equation for the times in `I`, with its momentum `p`. -/
structure JacobiField (I : Set ℝ) (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen I
  subset : I ⊆ m.dom
  contDiffOn : ContDiffOn ℝ 2 β I
  contDiffOn' : ContDiffOn ℝ 2 p I
  eq : ∀ v ∈ I, ∀ v' ∈ I, v < v' → ∀ x x', m.pol v v' (β v, β v') (x, x') = (v' - v) * (p v' x' - p v x)

/-- The translation along a solution of the Jacobi equation, and along `u`. -/
noncomputable def flowMap (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k ε : ℝ) (P : ℝ × ℝ × F) : ℝ × ℝ × F :=
  (P.1 + (ε * (p P.2.1 P.2.2 + k) + ε ^ 2 * (p P.2.1 (β P.2.1) / 2)), P.2.1, P.2.2 + ε • β P.2.1)

/-- The velocity of the translations. -/
def flowField (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) (P : ℝ × ℝ × F) : ℝ × ℝ × F :=
  (p P.2.1 P.2.2 + k, 0, β P.2.1)

variable {m}

theorem JacobiField.sep_flowMap {I : Set ℝ} {β : ℝ → F} {p : ℝ → F →L[ℝ] ℝ} (h : m.JacobiField I β p) {P Q : ℝ × ℝ × F}
    (hP : P.2.1 ∈ I) (hQ : Q.2.1 ∈ I) (hPQ : P.2.1 < Q.2.1) (k ε : ℝ) :
    m.sep (flowMap β p k ε P) (flowMap β p k ε Q) = m.sep P Q := by
  have h1 := h.eq _ hP _ hQ hPQ P.2.2 Q.2.2
  have h2 := h.eq _ hP _ hQ hPQ (β P.2.1) (β Q.2.1)
  have h3 : ((P.2.2 + ε • β P.2.1, Q.2.2 + ε • β Q.2.1) : F × F) = (P.2.2, Q.2.2) + ε • (β P.2.1, β Q.2.1) := by simp
  simp only [sep, flowMap]
  rw [h3, form_add]
  have h4 : m.pol P.2.1 Q.2.1 (P.2.2, Q.2.2) (β P.2.1, β Q.2.1) = m.pol P.2.1 Q.2.1 (β P.2.1, β Q.2.1) (P.2.2, Q.2.2) :=
    add_comm _ _
  have h5 : m.pol P.2.1 Q.2.1 (β P.2.1, β Q.2.1) (β P.2.1, β Q.2.1) =
      2 * m.form P.2.1 Q.2.1 (β P.2.1, β Q.2.1) (β P.2.1, β Q.2.1) := (two_mul _).symm
  rw [h4]
  rw [h5] at h2
  linear_combination -ε * h1 - ε ^ 2 / 2 * h2

theorem JacobiField.before_flowMap {I : Set ℝ} {β : ℝ → F} {p : ℝ → F →L[ℝ] ℝ} (h : m.JacobiField I β p)
    {P Q : ℝ × ℝ × F} (hP : P.2.1 ∈ I) (hQ : Q.2.1 ∈ I) (k ε : ℝ) :
    m.Before (flowMap β p k ε P) (flowMap β p k ε Q) ↔ m.Before P Q := by
  refine and_congr_right fun hv => ?_
  have hv : P.2.1 < Q.2.1 := hv
  rw [h.sep_flowMap hP hQ hv]

theorem JacobiField.le_flowMap {I : Set ℝ} {β : ℝ → F} {p : ℝ → F →L[ℝ] ℝ} (h : m.JacobiField I β p)
    {P Q : ℝ × ℝ × F} (hP : P.2.1 ∈ I) (hQ : Q.2.1 ∈ I) (hPQ : m.Le P Q) (k ε : ℝ) :
    m.Le (flowMap β p k ε P) (flowMap β p k ε Q) := by
  rcases hPQ.1.eq_or_lt with hv | hv
  · obtain ⟨h1, h2⟩ := hPQ.eq_of_eq (h.subset hP) hv
    refine le_of_line (h.subset hP) ?_ ?_ <;> simp only [flowMap, h1]
    linarith
  · refine ⟨hv.le, ?_, fun e => absurd e hv.ne⟩
    rw [h.sep_flowMap hP hQ hv]; exact hPQ.2.1

theorem continuous_flowMap (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) (P : ℝ × ℝ × F) :
    Continuous fun ε => flowMap β p k ε P := by unfold flowMap; fun_prop

theorem flowMap_zero (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) (P : ℝ × ℝ × F) : flowMap β p k 0 P = P := by
  simp [flowMap]

theorem hasDerivAt_flowMap (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) (P : ℝ × ℝ × F) :
    HasDerivAt (fun ε => flowMap β p k ε P) (flowField β p k P) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => P.1 + (ε * (p P.2.1 P.2.2 + k) + ε ^ 2 * (p P.2.1 (β P.2.1) / 2)))
      (p P.2.1 P.2.2 + k) 0 := by
    have k1 := ((hasDerivAt_id (0 : ℝ)).mul_const (p P.2.1 P.2.2 + k)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (p P.2.1 (β P.2.1) / 2))
    simpa using k1.const_add P.1
  have h2 : HasDerivAt (fun ε : ℝ => P.2.2 + ε • β P.2.1) (β P.2.1) 0 := by
    have k1 := ((hasDerivAt_id (0 : ℝ)).smul_const (β P.2.1)).const_add P.2.2
    simpa using k1
  exact h1.prodMk ((hasDerivAt_const (0 : ℝ) P.2.1).prodMk h2)

variable [FiniteDimensional ℝ F]

/-- Solutions exist on every bounded interval, with any value and momentum at a given time. -/
theorem exists_jacobiField (hm : m.IsOrder) (hC : ContDiffOn ℝ 2 (fun x : ℝ × ℝ => m.form x.1 x.2) (m.dom ×ˢ m.dom))
    {a b t : ℝ} (ha : a ∈ m.dom) (hb : b ∈ m.dom) (htab : t ∈ Icc a b) (z : F) (e : F →L[ℝ] ℝ) :
    ∃ I β p, Icc a b ⊆ I ∧ m.JacobiField I β p ∧ β t = z ∧ p t = e := by
  have ht : t ∈ m.dom := m.ordConnected.out ha hb htab
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 m.isOpen_dom a ha
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.isOpen_iff.1 m.isOpen_dom b hb
  set v₀ := a - r / 2 with hv₀
  set v₁ := b + r₁ / 2 with hv₁
  have h0 : v₀ ∈ m.dom := hr' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h1 : v₁ ∈ m.dom := hr₁' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hsub : Ioo v₀ v₁ ⊆ m.dom := fun v hv => m.ordConnected.out h0 h1 (Ioo_subset_Icc_self hv)
  have ht' : t ∈ Ioo v₀ v₁ := ⟨by linarith [htab.1], by linarith [htab.2]⟩
  have hdF : finrank ℝ F = finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := F)).symm
  -- the form as an operator
  let L (v v' : ℝ) : F × F →L[ℝ] F × F →L[ℝ] ℝ := m.form v v' + (m.form v v').flip
  have hL : ∀ v v' w x, L v v' w x = m.pol v v' w x := fun _ _ _ _ => rfl
  let i₁ := ContinuousLinearMap.inl ℝ F F
  let i₂ := ContinuousLinearMap.inr ℝ F F
  -- the ends that are coupled to the momentum `e` at the time `t`
  have solve : ∀ v v', v ∈ m.dom → v' ∈ m.dom → ∀ f : F →L[ℝ] ℝ, ∃ z, ∀ x, m.pol v v' (z, 0) (0, x) = f x := by
    intro v v' hv hv' f
    let T : F →ₗ[ℝ] (F →L[ℝ] ℝ) := ((L v v').bilinearComp i₁ i₂).toLinearMap
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun z hz =>
      eq_zero_of_pol hv hv' (congrArg (fun S : F →L[ℝ] ℝ => S z) hz)
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdF).1 hT f
    exact ⟨z, fun x => congrArg (fun S : F →L[ℝ] ℝ => S x) hz⟩
  have solve' : ∀ v v', v ∈ m.dom → v' ∈ m.dom → ∀ f : F →L[ℝ] ℝ, ∃ z, ∀ x, m.pol v v' (0, z) (x, 0) = f x := by
    intro v v' hv hv' f
    let T : F →ₗ[ℝ] (F →L[ℝ] ℝ) := ((L v v').bilinearComp i₂ i₁).toLinearMap
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun z hz =>
      eq_zero_of_pol hv hv' ((add_comm _ _).trans (congrArg (fun S : F →L[ℝ] ℝ => S z) hz))
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdF).1 hT f
    exact ⟨z, fun x => congrArg (fun S : F →L[ℝ] ℝ => S x) hz⟩
  obtain ⟨z₀, hz₀'⟩ := solve v₀ t h0 ht ((t - v₀) • e - (L v₀ t (0, z)).comp i₂)
  obtain ⟨z₁, hz₁'⟩ := solve' t v₁ ht h1 (-((v₁ - t) • e) - (L t v₁ (z, 0)).comp i₁)
  have hz₀ : ∀ x, m.pol v₀ t (z₀, z) (0, x) = (t - v₀) * e x := fun x => by
    have k : ((z₀, z) : F × F) = (z₀, 0) + (0, z) := by simp
    rw [k, pol_add_left, hz₀']
    change (t - v₀) * e x - m.pol v₀ t (0, z) (0, x) + _ = _
    ring
  have hz₁ : ∀ x, m.pol t v₁ (z, z₁) (x, 0) = -((v₁ - t) * e x) := fun x => by
    have k : ((z, z₁) : F × F) = (z, 0) + (0, z₁) := by simp
    rw [k, pol_add_left, hz₁']
    change _ + (-((v₁ - t) * e x) - m.pol t v₁ (z, 0) (x, 0)) = _
    ring
  -- the minimizer solves a linear equation
  let Q (v : ℝ) : F →L[ℝ] F →L[ℝ] ℝ := (v - v₀)⁻¹ • (L v₀ v).bilinearComp i₂ i₂ +
    (v₁ - v)⁻¹ • (L v v₁).bilinearComp i₁ i₁
  let l (v : ℝ) : F →L[ℝ] ℝ := (v - v₀)⁻¹ • (L v₀ v (z₀, 0)).comp i₂ + (v₁ - v)⁻¹ • (L v v₁ (0, z₁)).comp i₁
  have hQ : ∀ v z x, Q v z x = (v - v₀)⁻¹ * m.pol v₀ v (0, z) (0, x) + (v₁ - v)⁻¹ * m.pol v v₁ (z, 0) (x, 0) :=
    fun _ _ _ => rfl
  have hl : ∀ v x, l v x = (v - v₀)⁻¹ * m.pol v₀ v (z₀, 0) (0, x) + (v₁ - v)⁻¹ * m.pol v v₁ (0, z₁) (x, 0) :=
    fun _ _ => rfl
  have crit : ∀ v z, Critical m v₀ v v₁ z₀ z z₁ ↔ Q v z + l v = 0 := fun v z => by
    rw [ContinuousLinearMap.ext_iff]
    refine forall_congr' fun x => ?_
    have e1 : ((z₀, z) : F × F) = (z₀, 0) + (0, z) := by simp
    have e2 : ((z, z₁) : F × F) = (z, 0) + (0, z₁) := by simp
    rw [e1, e2, pol_add_left, pol_add_left, add_apply, hQ, hl, zero_apply]
    refine Eq.congr ?_ rfl
    ring
  have hQp : ∀ v ∈ Ioo v₀ v₁, ∀ z, z ≠ 0 → 0 < Q v z z := fun v hv z hz => by
    have a1 := form_left_pos h0 (hsub hv) hz
    have a2 := form_right_pos (hsub hv) h1 hz
    have a3 := inv_pos.2 (sub_pos.2 hv.1)
    have a4 := inv_pos.2 (sub_pos.2 hv.2)
    rw [hQ]; unfold pol; positivity
  have hinv := fun v hv => isInvertible_of_pos (hQp v hv)
  let β (v : ℝ) : F := -(Q v).inverse (l v)
  have hβ : ∀ v ∈ Ioo v₀ v₁, Critical m v₀ v v₁ z₀ (β v) z₁ := fun v hv => by
    rw [crit]
    have := congrArg (fun T : (F →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] ℝ => T (l v)) (hinv v hv).self_comp_inverse
    have k : Q v ((Q v).inverse (l v)) = l v := this
    simp only [β, map_neg, k, neg_add_cancel]
  let p (v : ℝ) : F →L[ℝ] ℝ := (v - v₀)⁻¹ • (L v₀ v (z₀, β v)).comp i₂
  have hp : ∀ v x, p v x = m.pol v₀ v (z₀, β v) (0, x) / (v - v₀) := fun v x => by
    rw [div_eq_inv_mul]; rfl
  -- regularity
  have c0 : ContDiffOn ℝ 2 (fun v => m.form v₀ v) (Ioo v₀ v₁) :=
    hC.comp (f := fun v : ℝ => (v₀, v)) (by fun_prop) fun v hv => ⟨h0, hsub hv⟩
  have c1 : ContDiffOn ℝ 2 (fun v => m.form v v₁) (Ioo v₀ v₁) :=
    hC.comp (f := fun v : ℝ => (v, v₁)) (by fun_prop) fun v hv => ⟨hsub hv, h1⟩
  have p0 : ∀ {w x : ℝ → F × F}, ContDiffOn ℝ 2 w (Ioo v₀ v₁) → ContDiffOn ℝ 2 x (Ioo v₀ v₁) →
      ContDiffOn ℝ 2 (fun v => m.pol v₀ v (w v) (x v)) (Ioo v₀ v₁) := fun hw hx =>
    ((c0.clm_apply hw).clm_apply hx).add ((c0.clm_apply hx).clm_apply hw)
  have p1 : ∀ {w x : ℝ → F × F}, ContDiffOn ℝ 2 w (Ioo v₀ v₁) → ContDiffOn ℝ 2 x (Ioo v₀ v₁) →
      ContDiffOn ℝ 2 (fun v => m.pol v v₁ (w v) (x v)) (Ioo v₀ v₁) := fun hw hx =>
    ((c1.clm_apply hw).clm_apply hx).add ((c1.clm_apply hx).clm_apply hw)
  have i0 : ContDiffOn ℝ 2 (fun v : ℝ => (v - v₀)⁻¹) (Ioo v₀ v₁) :=
    (contDiffOn_id.sub contDiffOn_const).inv fun v hv => (sub_pos.2 hv.1).ne'
  have i1 : ContDiffOn ℝ 2 (fun v : ℝ => (v₁ - v)⁻¹) (Ioo v₀ v₁) :=
    (contDiffOn_const.sub contDiffOn_id).inv fun v hv => (sub_pos.2 hv.2).ne'
  have cQ : ContDiffOn ℝ 2 Q (Ioo v₀ v₁) := contDiffOn_clm_apply.2 fun z => contDiffOn_clm_apply.2 fun x =>
    (i0.mul (p0 contDiffOn_const contDiffOn_const)).add (i1.mul (p1 contDiffOn_const contDiffOn_const))
  have cl : ContDiffOn ℝ 2 l (Ioo v₀ v₁) := contDiffOn_clm_apply.2 fun x =>
    (i0.mul (p0 contDiffOn_const contDiffOn_const)).add (i1.mul (p1 contDiffOn_const contDiffOn_const))
  have hc : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have cβ : ContDiffOn ℝ 2 β (Ioo v₀ v₁) := by
    refine (ContDiffOn.clm_apply (fun v hv => ?_) cl).neg
    obtain ⟨e, he⟩ := hinv v hv
    have k : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (Q v) := by rw [← he]; exact contDiffAt_map_inverse e
    exact k.comp_contDiffWithinAt v (cQ v hv)
  have cp : ContDiffOn ℝ 2 p (Ioo v₀ v₁) := contDiffOn_clm_apply.2 fun x =>
    i0.mul (p0 (contDiffOn_const.prodMk cβ) contDiffOn_const)
  have hβt : β t = z := by
    refine Critical.unique h0 ht h1 ht'.1 ht'.2 (hβ t ht') fun x => ?_
    rw [hz₀, hz₁]
    rw [mul_div_cancel_left₀ _ (sub_pos.2 ht'.1).ne', neg_div, mul_div_cancel_left₀ _ (sub_pos.2 ht'.2).ne',
      add_neg_cancel]
  refine ⟨Ioo v₀ v₁, β, p, fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩,
    ⟨isOpen_Ioo, hsub, cβ, cp, fun v hv v' hv' hvv x x' => ?_⟩, hβt,
    ContinuousLinearMap.ext fun x => ?_⟩
  · rw [hp, hp]
    exact Critical.pol_eq hm h0 (hsub hv) h1 (hsub hv') hv.1 hvv hv'.2 (hβ v hv) (hβ v' hv') x x'
  · rw [hp, hβt, hz₀, mul_div_cancel_left₀ _ (sub_pos.2 ht'.1).ne']

end WaveForm

end PhysicalMemory
