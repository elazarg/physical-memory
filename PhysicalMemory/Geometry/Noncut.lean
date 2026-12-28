module

public import PhysicalMemory.Geometry.Mixed
public import PhysicalMemory.Geometry.Dimension
public import PhysicalMemory.Geometry.Extension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The distance is smooth before the cut point

If `x` is an interior point of a shortest path from `a` to `w`, the square of the distance is twice continuously
differentiable close to `(x, w)`. The proof does not use the exponential map or Jacobi fields. The square of the
distance is a minimum over an intermediate point, and its second derivative at the minimum is not degenerate, because
the path can be extended to `a`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

section Second

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f f₁ f₂ : V → ℝ} {p : V}

theorem second_add (h₁ : ContDiffAt ℝ 2 f₁ p) (h₂ : ContDiffAt ℝ 2 f₂ p) (v w : V) :
    fderiv ℝ (fderiv ℝ fun x => f₁ x + f₂ x) p v w =
      fderiv ℝ (fderiv ℝ f₁) p v w + fderiv ℝ (fderiv ℝ f₂) p v w := by
  have k1 : fderiv ℝ (fun x => f₁ x + f₂ x) =ᶠ[𝓝 p] fun x => fderiv ℝ f₁ x + fderiv ℝ f₂ x := by
    filter_upwards [h₁.eventually (by norm_num), h₂.eventually (by norm_num)] with x a b
    exact ((a.differentiableAt two_ne_zero).hasFDerivAt.add (b.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have k2 : HasFDerivAt (fun x => fderiv ℝ f₁ x + fderiv ℝ f₂ x)
      (fderiv ℝ (fderiv ℝ f₁) p + fderiv ℝ (fderiv ℝ f₂) p) p :=
    ((h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.add
      ((h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [k1.fderiv_eq, k2.fderiv]; rfl

/-- A multiple of a function of affine coordinates. -/
theorem second_comp {f : W → ℝ} (A : V →L[ℝ] W) (b : W) (c : ℝ) (h : ContDiffAt ℝ 2 f (A p + b)) (v w : V) :
    fderiv ℝ (fderiv ℝ fun x => c * f (A x + b)) p v w = c * fderiv ℝ (fderiv ℝ f) (A p + b) (A v) (A w) := by
  have hA : ∀ x, HasFDerivAt (fun x => A x + b) A x := fun x => A.hasFDerivAt.add_const b
  let R : (W →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ V W ℝ).flip A
  have k1 : fderiv ℝ (fun x => c * f (A x + b)) =ᶠ[𝓝 p] fun x => c • R (fderiv ℝ f (A x + b)) := by
    filter_upwards [(hA p).continuousAt.eventually (h.eventually (by norm_num))] with x a
    exact (((a.differentiableAt two_ne_zero).hasFDerivAt.comp x (hA x)).const_mul c).fderiv
  have k3 : HasFDerivAt (fun x => fderiv ℝ f (A x + b)) ((fderiv ℝ (fderiv ℝ f) (A p + b)).comp A) p :=
    HasFDerivAt.comp (g := fderiv ℝ f) p
      ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt (hA p)
  have k2 : HasFDerivAt (fun x => c • R (fderiv ℝ f (A x + b)))
      (c • R.comp ((fderiv ℝ (fderiv ℝ f) (A p + b)).comp A)) p := (R.hasFDerivAt.comp p k3).const_smul c
  rw [k1.fderiv_eq, k2.fderiv]; rfl

theorem contDiffAt_comp_affine {f : W → ℝ} (A : V →L[ℝ] W) (b : W) (c : ℝ) (h : ContDiffAt ℝ 2 f (A p + b)) :
    ContDiffAt ℝ 2 (fun x => c * f (A x + b)) p :=
  contDiffAt_const.mul (ContDiffAt.comp (g := f) (f := fun x => A x + b) p h (by fun_prop))

end Second

/-- The inequality between the squares of the parts and the square of the whole. -/
theorem sq_div_le {β γ x y L : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 ≤ L) (h : L ≤ x + y) :
    (β + γ)⁻¹ * L ^ 2 ≤ β⁻¹ * x ^ 2 + γ⁻¹ * y ^ 2 := by
  have h1 : L ^ 2 ≤ (x + y) ^ 2 := pow_le_pow_left₀ hL h 2
  have h2 : β⁻¹ * x ^ 2 + γ⁻¹ * y ^ 2 - (β + γ)⁻¹ * (x + y) ^ 2 = (γ * x - β * y) ^ 2 / (β * γ * (β + γ)) := by
    field_simp; ring
  have h3 : 0 ≤ (γ * x - β * y) ^ 2 / (β * γ * (β + γ)) := by positivity
  have h4 : (β + γ)⁻¹ * L ^ 2 ≤ (β + γ)⁻¹ * (x + y) ^ 2 := by gcongr
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

/-- The square of the distance is twice continuously differentiable close to `(x, w)`. -/
def SmoothDist (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    (x w : X) : Prop :=
  ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 2 (fun p : X × X => dist p.1 p.2 ^ 2) (x, w)

/-- The square of the distance in the charts at `q` and `q'`. -/
noncomputable def chartSq (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X]
    [ChartedSpace E X] (q q' : X) (z : E × E) : ℝ :=
  dist ((extChartAt 𝓘(ℝ, E) q).symm z.1) ((extChartAt 𝓘(ℝ, E) q').symm z.2) ^ 2

theorem smoothDist_iff [IsManifold 𝓘(ℝ, E) 2 X] {x w q q' : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) q).source)
    (hw : w ∈ (extChartAt 𝓘(ℝ, E) q').source) : SmoothDist E x w ↔
      ContDiffAt ℝ 2 (chartSq E q q') (extChartAt 𝓘(ℝ, E) q x, extChartAt 𝓘(ℝ, E) q' w) := by
  have ex := (extChartAt 𝓘(ℝ, E) q).left_inv hx
  have ew := (extChartAt 𝓘(ℝ, E) q').left_inv hw
  constructor <;> intro h
  · have h1 : ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 2
        (fun z : E × E => ((extChartAt 𝓘(ℝ, E) q).symm z.1, (extChartAt 𝓘(ℝ, E) q').symm z.2))
        (extChartAt 𝓘(ℝ, E) q x, extChartAt 𝓘(ℝ, E) q' w) := by
      refine ContMDiffAt.prodMk ?_ ?_
      · refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := (extChartAt 𝓘(ℝ, E) q).symm)
          (f := fun z : E × E => z.1) _ ?_ contDiffAt_fst.contMDiffAt
        exact (contMDiffOn_extChartAt_symm (n := 2) q).contMDiffAt
          ((isOpen_extChartAt_target q).mem_nhds ((extChartAt 𝓘(ℝ, E) q).map_source hx))
      · refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := (extChartAt 𝓘(ℝ, E) q').symm)
          (f := fun z : E × E => z.2) _ ?_ contDiffAt_snd.contMDiffAt
        exact (contMDiffOn_extChartAt_symm (n := 2) q').contMDiffAt
          ((isOpen_extChartAt_target q').mem_nhds ((extChartAt 𝓘(ℝ, E) q').map_source hw))
    refine ContMDiffAt.contDiffAt (ContMDiffAt.comp (I' := 𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (g := fun p : X × X => dist p.1 p.2 ^ 2) _ ?_ h1)
    simp only [ex, ew]
    exact h
  · have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) 2
        (fun p : X × X => (extChartAt 𝓘(ℝ, E) q p.1, extChartAt 𝓘(ℝ, E) q' p.2)) (x, w) := by
      refine ContMDiffAt.prodMk_space ?_ ?_
      · exact ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := extChartAt 𝓘(ℝ, E) q) (x, w)
          (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])) contMDiffAt_fst
      · exact ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := extChartAt 𝓘(ℝ, E) q') (x, w)
          (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])) contMDiffAt_snd
    have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) (g := chartSq E q q') (x, w) h.contMDiffAt h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds hx),
      continuousAt_snd.eventually_mem ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q').mem_nhds hw)] with p a b
    simp only [Function.comp_apply, chartSq]
    rw [(extChartAt 𝓘(ℝ, E) q).left_inv a, (extChartAt 𝓘(ℝ, E) q').left_inv b]

section Step

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 X] [ProperSpace X]

/-- One step from `y` to `x`, where `x`, `y` and a point `a` before them are close to each other. -/
theorem smoothDist_step (hS : ShortestPaths X) (hN : NonBranching X) {q : X} (C : RayChart E q) {r : ℝ} (hr : r ≤ C.r)
    (hC : ∀ x ∈ ball q r, ∀ y ∈ ball q r,
      ContDiffAt ℝ 2 C.sqDist (C.coord x, C.coord y) ∧ (C.mixed (C.coord x, C.coord y)).IsInvertible)
    {a x y w : X} (ha : a ∈ ball q r) (hx : x ∈ ball q r) (hy : y ∈ ball q r) (hax : a ≠ x) (hxy : x ≠ y) (hyw : y ≠ w)
    (h : dist a w = dist a x + dist x y + dist y w) (hw : SmoothDist E y w) : SmoothDist E x w := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hbig : ∀ x ∈ ball q r, x ∈ ball q C.r := fun x hx => ball_subset_ball hr hx
  have src : ∀ x ∈ ball q r, x ∈ (extChartAt 𝓘(ℝ, E) q).source := fun x hx => (C.near x (hbig x hx)).1
  have tgt : ∀ x ∈ ball q r, C.coord x ∈ (extChartAt 𝓘(ℝ, E) q).target := fun x hx =>
    (extChartAt 𝓘(ℝ, E) q).map_source (src x hx)
  have inv : ∀ x ∈ ball q r, (extChartAt 𝓘(ℝ, E) q).symm (C.coord x) = x := fun x hx => C.symm_coord (hbig x hx)
  set φw := extChartAt 𝓘(ℝ, E) w
  have hww : w ∈ φw.source := mem_extChartAt_source w
  have invw : φw.symm (φw w) = w := φw.left_inv hww
  set α := dist a x
  set β := dist x y
  set γ := dist y w
  have hα : 0 < α := dist_pos.2 hax
  have hβ : 0 < β := dist_pos.2 hxy
  have hγ : 0 < γ := dist_pos.2 hyw
  have hxw : dist x w = β + γ := le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle a x w])
  have hay : dist a y = α + β := le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle a y w])
  set S := chartSq E q w
  have hS2 : ContDiffAt ℝ 2 S (C.coord y, φw w) := (smoothDist_iff (src y hy) hww).1 hw
  rw [smoothDist_iff (src x hx) hww]
  -- the function that is minimized
  let A₁ : (E × E) × E →L[ℝ] E × E :=
    ((ContinuousLinearMap.fst ℝ E E).comp (.fst ℝ (E × E) E)).prod (.snd ℝ (E × E) E)
  let A₂ : (E × E) × E →L[ℝ] E × E :=
    (ContinuousLinearMap.snd ℝ (E × E) E).prod ((ContinuousLinearMap.snd ℝ E E).comp (.fst ℝ (E × E) E))
  let H : (E × E) × E → ℝ := fun z => β⁻¹ * C.sqDist (A₁ z + 0) + γ⁻¹ * S (A₂ z + 0)
  let p : (E × E) × E := ((C.coord x, φw w), C.coord y)
  have hQ := hC x hx y hy
  have e1 : A₁ p + 0 = (C.coord x, C.coord y) := add_zero _
  have e2 : A₂ p + 0 = (C.coord y, φw w) := add_zero _
  have h1 := contDiffAt_comp_affine A₁ 0 β⁻¹ (p := p) (by rw [e1]; exact hQ.1)
  have h2 := contDiffAt_comp_affine A₂ 0 γ⁻¹ (p := p) (by rw [e2]; exact hS2)
  have hH : ContDiffAt ℝ 2 H p := h1.add h2
  have hHval : ∀ z, H z = β⁻¹ * dist ((extChartAt 𝓘(ℝ, E) q).symm z.1.1) ((extChartAt 𝓘(ℝ, E) q).symm z.2) ^ 2 +
      γ⁻¹ * dist ((extChartAt 𝓘(ℝ, E) q).symm z.2) (φw.symm z.1.2) ^ 2 := fun z => by
    simp only [H, add_zero]; rfl
  have hHsecond : ∀ v v' : E, fderiv ℝ (fderiv ℝ H) p (0, v) (0, v') =
      β⁻¹ * fderiv ℝ (fderiv ℝ C.sqDist) (C.coord x, C.coord y) (0, v) (0, v') +
        γ⁻¹ * fderiv ℝ (fderiv ℝ S) (C.coord y, φw w) (v, 0) (v', 0) := fun v v' => by
    rw [second_add h1 h2, second_comp A₁ 0 β⁻¹ (by rw [e1]; exact hQ.1), second_comp A₂ 0 γ⁻¹ (by rw [e2]; exact hS2),
      e1, e2]
    rfl
  -- the second derivative is not degenerate
  have hinj : ∀ v, (∀ v', fderiv ℝ (fderiv ℝ H) p (0, v) (0, v') = 0) → v = 0 := fun v hv => by
    let B₁ : E × E →L[ℝ] E × E := (0 : E × E →L[ℝ] E).prod (.fst ℝ E E)
    let B₃ : E × E →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E E).prod (0 : E × E →L[ℝ] E)
    let T : E × E → ℝ := fun z => (α⁻¹ * C.sqDist (B₁ z + (C.coord a, 0)) +
      β⁻¹ * C.sqDist (ContinuousLinearMap.id ℝ (E × E) z + 0)) + γ⁻¹ * S (B₃ z + (0, φw w))
    let p' : E × E := (C.coord x, C.coord y)
    have f1 : B₁ p' + (C.coord a, 0) = (C.coord a, C.coord x) := by simp [B₁, p']
    have f2 : ContinuousLinearMap.id ℝ (E × E) p' + 0 = (C.coord x, C.coord y) := add_zero _
    have f3 : B₃ p' + (0, φw w) = (C.coord y, φw w) := by simp [B₃, p']
    have hQ' := (hC a ha x hx).1
    have g1 := contDiffAt_comp_affine B₁ (C.coord a, 0) α⁻¹ (p := p') (by rw [f1]; exact hQ')
    have g2 := contDiffAt_comp_affine (.id ℝ (E × E)) 0 β⁻¹ (p := p') (by rw [f2]; exact hQ.1)
    have g3 := contDiffAt_comp_affine B₃ (0, φw w) γ⁻¹ (p := p') (by rw [f3]; exact hS2)
    have hT : ContDiffAt ℝ 2 T p' := (g1.add g2).add g3
    have hTval : ∀ z, T z = α⁻¹ * dist a ((extChartAt 𝓘(ℝ, E) q).symm z.1) ^ 2 +
        β⁻¹ * dist ((extChartAt 𝓘(ℝ, E) q).symm z.1) ((extChartAt 𝓘(ℝ, E) q).symm z.2) ^ 2 +
        γ⁻¹ * dist ((extChartAt 𝓘(ℝ, E) q).symm z.2) w ^ 2 := fun z => by
      have k1 : B₁ z + (C.coord a, 0) = (C.coord a, z.1) := by simp [B₁]
      have k3 : B₃ z + (0, φw w) = (z.2, φw w) := by simp [B₃]
      simp only [T, k1, k3, add_zero, RayChart.sqDist, S, chartSq, inv a ha]
      rw [invw]; rfl
    have hTsecond : ∀ u u' : E × E, fderiv ℝ (fderiv ℝ T) p' u u' =
        α⁻¹ * fderiv ℝ (fderiv ℝ C.sqDist) (C.coord a, C.coord x) (0, u.1) (0, u'.1) +
          β⁻¹ * fderiv ℝ (fderiv ℝ C.sqDist) (C.coord x, C.coord y) u u' +
          γ⁻¹ * fderiv ℝ (fderiv ℝ S) (C.coord y, φw w) (u.2, 0) (u'.2, 0) := fun u u' => by
      rw [second_add (g1.add g2) g3, second_add g1 g2, second_comp B₁ _ α⁻¹ (by rw [f1]; exact hQ'),
        second_comp (.id ℝ (E × E)) _ β⁻¹ (by rw [f2]; exact hQ.1), second_comp B₃ _ γ⁻¹ (by rw [f3]; exact hS2),
        f1, f2, f3]
      rfl
    have hmin : IsLocalMin T p' := .of_forall fun z => by
      rw [hTval, hTval]
      simp only [p', inv x hx, inv y hy]
      set x' := (extChartAt 𝓘(ℝ, E) q).symm z.1
      set y' := (extChartAt 𝓘(ℝ, E) q).symm z.2
      have m1 := sq_div_le hα hβ (dist_nonneg (x := a) (y := y')) (dist_triangle a x' y')
      have m2 := sq_div_le (add_pos hα hβ) hγ (dist_nonneg (x := a) (y := w)) (dist_triangle a y' w)
      have m3 : α⁻¹ * α ^ 2 + β⁻¹ * β ^ 2 + γ⁻¹ * γ ^ 2 = (α + β + γ)⁻¹ * dist a w ^ 2 := by
        rw [h]; field_simp
      change α⁻¹ * α ^ 2 + β⁻¹ * β ^ 2 + γ⁻¹ * γ ^ 2 ≤ _
      linarith
    have e3 : ((0 : E), (0 : E)) = 0 := rfl
    have k0 : fderiv ℝ (fderiv ℝ T) p' (0, v) (0, v) = 0 := by
      have := hv v
      rw [hHsecond] at this
      rw [hTsecond]
      simp only [e3, map_zero, mul_zero, zero_add]
      exact this
    refine (map_eq_zero_iff (C.mixed (C.coord x, C.coord y)) ?_).1 (ContinuousLinearMap.ext fun ξ => ?_)
    · obtain ⟨e, he⟩ := hQ.2
      rw [← he]; exact e.injective
    · have k1 := second_eq_zero hT hmin k0 (ξ, 0)
      rw [hTsecond] at k1
      simp only [e3, map_zero, zero_apply, mul_zero, zero_add, add_zero] at k1
      exact (mul_eq_zero.1 k1).resolve_left (inv_ne_zero hβ.ne')
  -- the minimum
  have hsum : ∀ L : ℝ, β⁻¹ * (β / (β + γ) * L) ^ 2 + γ⁻¹ * ((1 - β / (β + γ)) * L) ^ 2 =
      (β + γ)⁻¹ * L ^ 2 := fun L => by
    have : β + γ ≠ 0 := (add_pos hβ hγ).ne'
    field_simp; ring
  have hs : β / (β + γ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (add_pos hβ hγ)).2 (by linarith)⟩
  choose m hm using fun z : E × E => hS.exists_divides ((extChartAt 𝓘(ℝ, E) q).symm z.1) (φw.symm z.2) hs
  have hmt : Tendsto m (𝓝 (C.coord x, φw w)) (𝓝 y) := by
    have t1 : Tendsto (fun z : E × E => (extChartAt 𝓘(ℝ, E) q).symm z.1) (𝓝 (C.coord x, φw w)) (𝓝 x) := by
      have := (((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) q).continuousAt
        ((isOpen_extChartAt_target q).mem_nhds (tgt x hx))).tendsto.comp
        (continuous_fst.tendsto (C.coord x, φw w)))
      rwa [inv x hx] at this
    have t2 : Tendsto (fun z : E × E => φw.symm z.2) (𝓝 (C.coord x, φw w)) (𝓝 w) := by
      have := (((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) w).continuousAt
        ((isOpen_extChartAt_target w).mem_nhds (φw.map_source hww))).tendsto.comp
        (continuous_snd.tendsto (C.coord x, φw w)))
      rwa [invw] at this
    refine tendsto_divides t1 t2 tendsto_const_nhds hm fun y' ⟨d1, d2⟩ => ?_
    have hne : β + γ ≠ 0 := (add_pos hβ hγ).ne'
    have d1' : dist x y' = β := by rw [d1, hxw]; field_simp
    have d2' : dist y' w = γ := by rw [d2, hxw]; field_simp; ring
    have d3 : dist a y' = dist a x + dist x y' :=
      le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle a y' w])
    have d4 := hN a x y' y hax d3 hay
    rw [d1', sub_self, abs_zero] at d4
    exact dist_eq_zero.1 d4.symm
  have hG : ∀ U ∈ 𝓝 (C.coord y), ∀ᶠ z in 𝓝 (C.coord x, φw w), ∃ η ∈ U,
      (β + γ)⁻¹ * chartSq E q w z = H (z, η) ∧ IsLocalMin (fun η => H (z, η)) η := fun U hU => by
    have hcy : ContinuousAt C.coord y :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, E)) q).continuousAt
        ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds (src y hy))
    filter_upwards [hmt.eventually (hcy.eventually_mem hU), hmt.eventually (isOpen_ball.eventually_mem hy)] with z c1 c2
    have c3 : H (z, C.coord (m z)) = (β + γ)⁻¹ * chartSq E q w z := by
      rw [hHval]
      simp only [inv _ c2]
      rw [(hm z).1, (hm z).2, hsum]; rfl
    refine ⟨_, c1, c3.symm, .of_forall fun η => ?_⟩
    simp only
    rw [c3, hHval]
    exact sq_div_le hβ hγ dist_nonneg (dist_triangle _ _ _)
  have hmain := contDiffAt_of_min hH hinj hG
  have hne : β + γ ≠ 0 := (add_pos hβ hγ).ne'
  refine ((contDiffAt_const (c := β + γ)).mul hmain).congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp only
  rw [mul_inv_cancel_left₀ hne]

end Step

section Global

open Bundle

variable [FiniteDimensional ℝ E] [ProperSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- If `x` is an interior point of a shortest path from `a` to `w`, the square of the distance is twice continuously
differentiable close to `(x, w)`. -/
theorem smoothDist_of_between (hS : ShortestPaths X) (hN : NonBranching X) {a x w : X} (hax : a ≠ x) (hxw : x ≠ w)
    (h : dist a w = dist a x + dist x w) : SmoothDist E x w := by
  have : IsManifold 𝓘(ℝ, E) 2 X := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  choose C hC using fun q : X => exists_rayChart_local (E := E) q
  choose r hr hrC hr' using fun q : X => (C q).exists_mixed
  -- Only centers on the remaining segment to w need a uniform chart radius.
  let D := dist x w
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall w D)
    (fun q => isOpen_ball (x := q) (ε := r q))
    fun q _ => mem_iUnion.2 ⟨q, mem_ball_self (hr q)⟩
  have close : ∀ x : X, dist x w ≤ D → dist x w < δ → SmoothDist E x w := fun x hxD hd => by
    obtain ⟨q, hq⟩ := hcov x (mem_closedBall.mpr hxD)
    have hx := hq (mem_ball_self hδ)
    have hw : w ∈ ball q (r q) := hq (mem_ball'.2 hd)
    exact (smoothDist_iff ((C q).near x (ball_subset_ball (hrC q) hx)).1
      ((C q).near w (ball_subset_ball (hrC q) hw)).1).2 (hr' q x hx w hw).1
  have main : ∀ n : ℕ, ∀ a x : X, a ≠ x → x ≠ w → dist a w = dist a x + dist x w → dist x w ≤ D →
      dist x w ≤ n * (δ / 2) → SmoothDist E x w := fun n => by
    induction n with
    | zero => intro a x _ hxw _ _ hd; exact absurd (dist_le_zero.1 (by simpa using hd)) hxw
    | succ n ih =>
      intro a x hax hxw h hxD hd
      by_cases hlt : dist x w < δ
      · exact close x hxD hlt
      push Not at hlt
      have hα := dist_pos.2 hax
      obtain ⟨σ, s0, s1, hσ⟩ := hS x w
      have m0 : (0 : ℝ) ∈ Icc 0 (dist x w) := ⟨le_rfl, dist_nonneg⟩
      have m1 : dist x w ∈ Icc 0 (dist x w) := ⟨dist_nonneg, le_rfl⟩
      have m : δ / 2 ∈ Icc 0 (dist x w) := ⟨by linarith, by linarith⟩
      have y1 : dist x (σ (δ / 2)) = δ / 2 := by
        rw [← s0, hσ 0 m0 _ m, sub_zero, abs_of_pos (half_pos hδ)]
      have y2 : dist (σ (δ / 2)) w = dist x w - δ / 2 := by
        conv_lhs => rw [← s1]
        rw [hσ _ m _ m1, abs_of_nonneg (by linarith)]
      set y := σ (δ / 2)
      have hxy : x ≠ y := dist_pos.1 (by rw [y1]; exact half_pos hδ)
      have hyw : y ≠ w := dist_pos.1 (by rw [y2]; linarith)
      have hy := ih x y hxy hyw (by rw [y1, y2]; ring) (by rw [y2]; linarith)
        (by rw [y2]; push_cast at hd; linarith)
      obtain ⟨τ, t0, t1, hτ⟩ := hS x a
      have n0 : (0 : ℝ) ∈ Icc 0 (dist x a) := ⟨le_rfl, dist_nonneg⟩
      have n1 : dist x a ∈ Icc 0 (dist x a) := ⟨dist_nonneg, le_rfl⟩
      set s := min (δ / 2) (dist x a)
      have hs : 0 < s := lt_min (half_pos hδ) (by rwa [dist_comm])
      have n2 : s ∈ Icc 0 (dist x a) := ⟨hs.le, min_le_right _ _⟩
      have a1 : dist (τ s) x = s := by
        rw [dist_comm, ← t0, hτ 0 n0 _ n2, sub_zero, abs_of_pos hs]
      have a2 : dist a (τ s) = dist x a - s := by
        rw [dist_comm]
        conv_lhs => rw [← t1]
        rw [hτ _ n2 _ n1, abs_of_nonneg (sub_nonneg.2 n2.2)]
      have hsδ : s ≤ δ / 2 := min_le_left _ _
      obtain ⟨q, hq⟩ := hcov x (mem_closedBall.mpr hxD)
      refine smoothDist_step hS hN (C q) (hrC q) (hr' q) (a := τ s) (y := y) (hq ?_) (hq (mem_ball_self hδ)) (hq ?_)
        (dist_pos.1 (by rw [a1]; exact hs)) hxy hyw ?_ hy
      · rw [mem_ball, a1]; linarith
      · rw [mem_ball', y1]; linarith
      · have b1 := dist_triangle a (τ s) w
        have b2 := dist_triangle (τ s) x w
        rw [dist_comm x a] at a2
        rw [a1] at b2 ⊢
        rw [y1, y2]
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (dist x w / (δ / 2))
  exact main n a x hax hxw h le_rfl ((div_le_iff₀ (half_pos hδ)).1 hn)

end Global

end PhysicalMemory
