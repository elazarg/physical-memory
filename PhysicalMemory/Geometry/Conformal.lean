module

public import PhysicalMemory.Geometry.Curvature

/-!
# Conformal fields and curvature

A conformal field of `-dt² + g` has a time component whose second derivative in space is a multiple of `g`. If there are
enough such fields, the curvature of `g` is constant. This is Sections 1, 3 and 4 of `notes/CURVATURE.md`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ}
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {J : Set ℝ} {B : Set E}

/-- `K` is a conformal field of `-dt² + g` on `U`. Its components are a function and a vector field on `E`, which
depend on the time. -/
structure IsConformal (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set (ℝ × E)) (K : ℝ × E → ℝ × E) : Prop where
  contDiffOn : ContDiffOn ℝ 1 K U
  space : ∀ z ∈ U, ∀ v, (fderiv ℝ K z (0, v)).1 = g z.2 v (fderiv ℝ K z (1, 0)).2
  time : ∀ z ∈ U, ∀ v, fderiv ℝ g z.2 (K z).2 v v / 2 + g z.2 v (fderiv ℝ K z (0, v)).2 =
    (fderiv ℝ K z (1, 0)).1 * g z.2 v v

/-- A conformal field with its derivatives in time. -/
structure IsChain (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set (ℝ × E)) (K : ℕ → ℝ × E → ℝ × E) : Prop where
  conformal : ∀ j ≤ 4, IsConformal g U (K j)
  deriv : ∀ j < 4, ∀ z ∈ U, fderiv ℝ (K j) z (1, 0) = K (j + 1) z

theorem IsChain.hasFDerivAt {K : ℕ → ℝ × E → ℝ × E} (hK : IsChain g (J ×ˢ B) K) (hJ : IsOpen J) (hB : IsOpen B)
    {j : ℕ} (hj : j ≤ 4) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ B) :
    HasFDerivAt (fun y => K j (t, y)) ((fderiv ℝ (K j) (t, x)).comp (.inr ℝ ℝ E)) x := by
  have h0 : (t, x) ∈ J ×ˢ B := ⟨ht, hx⟩
  have h1 := ((hK.conformal j hj).contDiffOn.contDiffAt ((hJ.prod hB).mem_nhds h0)).differentiableAt one_ne_zero
  exact h1.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

/-- The derivative of the time component in space. -/
theorem IsChain.hasFDerivAt_fst {K : ℕ → ℝ × E → ℝ × E} (hK : IsChain g (J ×ˢ B) K) (hg : LeviCivita g Γ B)
    (hJ : IsOpen J) (hB : IsOpen B) {j : ℕ} (hj : j < 4) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ B) :
    HasFDerivAt (fun y => (K j (t, y)).1) (g x (K (j + 1) (t, x)).2) x := by
  have h1 := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp x (hK.hasFDerivAt hJ hB hj.le ht hx)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine ((hK.conformal j hj.le).space (t, x) ⟨ht, hx⟩ v).trans ?_
  rw [hK.deriv j hj (t, x) ⟨ht, hx⟩]
  exact hg.symm x hx _ _

/-- The second derivative of the time component in space is a multiple of `g`. -/
theorem IsChain.hessian {K : ℕ → ℝ × E → ℝ × E} (hK : IsChain g (J ×ˢ B) K) (hg : LeviCivita g Γ B)
    (hJ : IsOpen J) (hB : IsOpen B) {j : ℕ} (hj : j < 3) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ B) :
    HasFDerivAt (fun y => g y (K (j + 1) (t, y)).2) ((ContinuousLinearMap.compL ℝ E E ℝ (g x (K (j + 1) (t, x)).2)).comp
      (Γ x) + (K (j + 2) (t, x)).1 • g x) x := by
  have h1 : HasFDerivAt (fun y => (K (j + 1) (t, y)).2) _ x :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp x (hK.hasFDerivAt hJ hB (by omega : j + 1 ≤ 4) ht hx)
  have h2 := (hg.metric x hx).clm_apply h1
  refine h2.congr_fderiv ?_
  set b := (K (j + 1) (t, x)).2
  set l := (K (j + 2) (t, x)).1
  set T := fderiv ℝ (K (j + 1)) (t, x)
  have hf : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y => (K j (t, y)).1) (g y (K (j + 1) (t, y)).2) y := by
    filter_upwards [hB.mem_nhds hx] with y hy using hK.hasFDerivAt_fst hg hJ hB (by omega) ht hy
  have hs := second_derivative_symmetric_of_eventually hf h2
  have hc := hg.compatible x hx
  have hd : ∀ v, g x v (T (0, v)).2 = l * g x v v - fderiv ℝ g x b v v / 2 := fun v => by
    have k := (hK.conformal (j + 1) (by omega)).time (t, x) ⟨ht, hx⟩ v
    rw [hK.deriv (j + 1) (by omega) (t, x) ⟨ht, hx⟩] at k
    linarith
  -- the values on the diagonal
  have key : ∀ v, fderiv ℝ g x v b v + g x (T (0, v)).2 v = g x b (Γ x v v) + l * g x v v := fun v => by
    rw [hg.symm x hx (T (0, v)).2 v, hd, hc, hc, hg.torsion x hx b v, hg.symm x hx (Γ x v b) v]
    ring
  have hs' : ∀ v w, fderiv ℝ g x v b w + g x (T (0, v)).2 w = fderiv ℝ g x w b v + g x (T (0, w)).2 v := fun v w => by
    have := hs v w
    simpa [T, add_comm] using this
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have k1 := key (v + w)
  have k2 := key v
  have k3 := key w
  have k4 := hs' v w
  have k5 : T (0, v + w) = T (0, v) + T (0, w) := by rw [← map_add]; simp
  have k6 := hg.torsion x hx v w
  have k7 := hg.symm x hx v w
  simp only [k5, map_add, add_apply, Prod.snd_add] at k1
  rw [← k6, ← k7] at k1
  suffices fderiv ℝ g x v b w + g x (T (0, v)).2 w = g x b (Γ x v w) + l * g x v w by
    simpa [T, b, l, add_comm] using this
  linarith

/-- There are enough conformal fields at each place. -/
def Spanning (g : E → E →L[ℝ] E →L[ℝ] ℝ) (J : Set ℝ) (B : Set E) : Prop :=
  ∀ x ∈ B, ∃ t ∈ J, ∀ w w', (∀ K, IsChain g (J ×ˢ B) K → g x (K 1 (t, x)).2 w = 0) →
    (∀ K, IsChain g (J ×ˢ B) K → g x (K 1 (t, x)).2 w' = 0) → w ≠ 0 → ∃ c : ℝ, w' = c • w

/-- The dimension is at least two. -/
def Planar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ v : E, ∃ w, ∀ a b : ℝ, v ≠ 0 → a • v + b • w = 0 → a = 0 ∧ b = 0

/-- If there are enough conformal fields, the curvature is constant. -/
theorem exists_constant_curvature [Nontrivial E] (hg : LeviCivita g Γ B) (h2 : Planar E) (hJ : IsOpen J) (hB : IsOpen B)
    (hBc : IsPreconnected B) (hgd : ∀ x ∈ B, DifferentiableAt ℝ (fderiv ℝ g) x)
    (hΓ : ∀ x ∈ B, DifferentiableAt ℝ Γ x) (hS : Spanning g J B) :
    ∃ k : ℝ, (∀ x ∈ B, ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)) ∧
      ∀ K, IsChain g (J ×ˢ B) K → ∀ t ∈ J, ∀ x ∈ B, (K 3 (t, x)).2 = -k • (K 1 (t, x)).2 := by
  have grad : ∀ K, IsChain g (J ×ˢ B) K → ∀ t ∈ J, ∀ x ∈ B,
      Gradient (g x) (curv Γ x) (K 1 (t, x)).2 (g x (K 3 (t, x)).2) := fun K hK t ht x hx ζ ξ η =>
    hg.ricci hx (hΓ x hx) (f' := fun y => g y (K 1 (t, y)).2) (l := fun y => (K 2 (t, y)).1) (by
      filter_upwards [hB.mem_nhds hx] with y hy using hK.hessian hg hJ hB (j := 0) (by omega) ht hy)
      (hK.hasFDerivAt_fst hg hJ hB (j := 2) (by omega) ht hx) ζ ξ η
  have nonzero : ∀ x ∈ B, ∃ t ∈ J, ∃ K, IsChain g (J ×ˢ B) K ∧ (K 1 (t, x)).2 ≠ 0 ∧ ∃ w, g x (K 1 (t, x)).2 w ≠ 0 := by
    intro x hx
    obtain ⟨t, ht, h⟩ := hS x hx
    by_contra hcon
    push Not at hcon
    have k0 : ∀ K, IsChain g (J ×ˢ B) K → ∀ w, g x (K 1 (t, x)).2 w = 0 := fun K hK w => by
      by_cases k : (K 1 (t, x)).2 = 0
      · rw [k, map_zero, zero_apply]
      · exact hcon t ht K hK k w
    -- all vectors are multiples of one vector
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨w, hw⟩ := h2 v
    obtain ⟨c, hc⟩ := h v w (fun K hK => k0 K hK v) (fun K hK => k0 K hK w) hv
    have := (hw c (-1) hv (by rw [hc, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have point : ∀ x ∈ B, ∃ k : ℝ, (∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)) ∧
      ∀ K, IsChain g (J ×ˢ B) K → ∀ t ∈ J, (K 3 (t, x)).2 = -k • (K 1 (t, x)).2 := fun x hx => by
    obtain ⟨t, ht, h⟩ := hS x hx
    obtain ⟨t', ht', K₀, hK₀, h0, -⟩ := nonzero x hx
    obtain ⟨k, k1, k2⟩ := exists_curvature (hg.symm x hx) (hg.pos x hx) h2
      (hg.skew hB hx (hgd x hx) (hΓ x hx))
      {e | ∃ t ∈ J, ∃ K, IsChain g (J ×ˢ B) K ∧ e = (K 1 (t, x)).2}
      (by rintro _ ⟨t, ht, K, hK, rfl⟩; exact ⟨_, grad K hK t ht x hx⟩) ⟨_, ⟨t', ht', K₀, hK₀, rfl⟩, h0⟩
      fun w w' hw hw' => h w w' (fun K hK => hw _ ⟨t, ht, K, hK, rfl⟩) fun K hK => hw' _ ⟨t, ht, K, hK, rfl⟩
    refine ⟨k, k1, fun K hK t ht => ?_⟩
    have k3 := k2 _ _ (grad K hK t ht x hx)
    refine sub_eq_zero.1 (eq_zero_of_forall (hg.pos x hx) fun w => ?_)
    rw [map_sub, map_smul, smul_eq_mul, hg.symm x hx w, hg.symm x hx w, k3 w, sub_self]
  choose! k hk1 hk2 using point
  have hd : ∀ x ∈ B, HasFDerivAt k (0 : E →L[ℝ] ℝ) x := fun x hx => by
    obtain ⟨t, ht, K, hK, hb, w, hw⟩ := nonzero x hx
    have d1 := hK.hessian hg hJ hB (j := 0) (by omega) ht hx
    have d3 := hK.hessian hg hJ hB (j := 2) (by omega) ht hx
    simp only [zero_add, Nat.reduceAdd] at d1 d3
    have e1 := d1.clm_apply (hasFDerivAt_const w x)
    have e3 := d3.clm_apply (hasFDerivAt_const w x)
    obtain ⟨k', hk'⟩ : ∃ k', HasFDerivAt k k' x := by
      have q : DifferentiableAt ℝ (fun y => -(g y (K 3 (t, y)).2 w * (g y (K 1 (t, y)).2 w)⁻¹)) x :=
        (e3.differentiableAt.mul (e1.differentiableAt.inv hw)).neg
      refine ⟨_, (q.congr_of_eventuallyEq ?_).hasFDerivAt⟩
      filter_upwards [hB.mem_nhds hx, e1.continuousAt.eventually_ne hw] with y hy hy'
      rw [hk2 y hy K hK t ht, map_smul, smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hy', mul_one, neg_neg]
    have e4 := HasFDerivAt.unique (d3.congr_of_eventuallyEq (f₁ := fun y => (-k y) • g y (K 1 (t, y)).2) (by
      filter_upwards [hB.mem_nhds hx] with y hy
      rw [hk2 y hy K hK t ht, map_smul])) (hk'.neg.smul d1)
    set b := (K 1 (t, x)).2
    have e5 : ∀ v u, (K 4 (t, x)).1 * g x v u + k x * (K 2 (t, x)).1 * g x v u = -(k' v * g x b u) := fun v u => by
      have := congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v u) e4
      simp [hk2 x hx K hK t ht] at this
      simp only [b]
      linarith
    -- a vector orthogonal to `b`
    have hbb := hg.pos x hx b hb
    obtain ⟨u, hu⟩ := h2 b
    set c := g x b u / g x b b
    have hn : u - c • b ≠ 0 := fun h => by
      have := (hu (-c) 1 hb (by rw [one_smul, neg_smul, ← h]; abel)).2
      norm_num at this
    have ho : g x b (u - c • b) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hbb.ne', sub_self]
    have e6 := e5 (u - c • b) (u - c • b)
    rw [ho, mul_zero, neg_zero, ← add_mul] at e6
    have e7 := (mul_eq_zero.1 e6).resolve_right (hg.pos x hx _ hn).ne'
    refine hk'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have e8 := e5 v b
    rw [← add_mul, e7, zero_mul] at e8
    exact (mul_eq_zero.1 (neg_eq_zero.1 e8.symm)).resolve_right hbb.ne'
  obtain ⟨a, ha⟩ := hB.exists_is_const_of_fderiv_eq_zero hBc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => (hd x hx).fderiv
  exact ⟨a, fun x hx => ha x hx ▸ hk1 x hx, fun K hK t ht x hx => ha x hx ▸ hk2 x hx K hK t ht⟩

end PhysicalMemory
