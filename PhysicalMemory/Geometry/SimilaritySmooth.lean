module

public import PhysicalMemory.Geometry.ConformalIsometry

/-!
# Similarities are smooth

A map between closed Riemannian manifolds that multiplies all distances by the same positive number is smooth. The
squares of the distances to a few points nearby are coordinates, and the map takes such coordinates to such coordinates.
It follows that similar spaces have conformally isometric spacetimes.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module Bundle
open scoped ContDiff

section Distance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The square of the distance is differentiable `n` times near `q`. -/
theorem exists_contDiffAt_sq_dist (q : X) (n : ℕ) : ∃ r > 0, ∀ a, dist a q < r → a ∈ (extChartAt 𝓘(ℝ, E) q).source ∧
    ContDiffAt ℝ n (fun z : E × E => dist ((extChartAt 𝓘(ℝ, E) q).symm z.1) ((extChartAt 𝓘(ℝ, E) q).symm z.2) ^ 2)
      (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q a) := by
  obtain ⟨g, g', R, K, S, e, hg, hR, hT, H, P⟩ := exists_chart_segments (E := E) q (n := n + 1) (by omega)
  have hS := P.contDiffOn_sq_dist_of H ((hg.contDiffOn.mono hT).of_le
    (by exact_mod_cast (le_top : (((n + 1 : ℕ) + 1 : ℕ) : ℕ∞) ≤ ⊤)))
  set φ := extChartAt 𝓘(ℝ, E) q
  have hO : IsOpen (e.target ∩ ball (φ q) R ×ˢ ball (φ q) R) := e.open_target.inter (isOpen_ball.prod isOpen_ball)
  have h0 : (φ q, φ q) ∈ e.target ∩ ball (φ q) R ×ˢ ball (φ q) R :=
    ⟨by rw [← P.apply_rest]; exact e.map_source P.mem_source, mem_ball_self hR, mem_ball_self hR⟩
  have h1 : ∀ᶠ a in 𝓝 q, (φ q, φ a) ∈ e.target ∩ ball (φ q) R ×ˢ ball (φ q) R := by
    have : ContinuousAt (fun a => (φ q, φ a)) q := continuousAt_const.prodMk (continuousAt_extChartAt q)
    exact this.eventually_mem (hO.mem_nhds h0)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q))
  refine ⟨r, hr, fun a ha => ⟨(h2 ha).2, ?_⟩⟩
  exact (hS.contDiffAt (hO.mem_nhds (h2 ha).1)).of_le (by exact_mod_cast (by omega : n ≤ n + 1 + 1))

/-- In each direction there is a point nearby for which the gradient of the square of the distance is known. -/
theorem exists_gradient (q : X) : ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ, IsForm q g ∧
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ v, g (extChartAt 𝓘(ℝ, E) q q) v v = 1 → ∃ b, dist b q = r ∧
      ∀ T : E × E →L[ℝ] ℝ, HasFDerivAt (fun z : E × E =>
          dist ((extChartAt 𝓘(ℝ, E) q).symm z.1) ((extChartAt 𝓘(ℝ, E) q).symm z.2) ^ 2) T
        (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q b) →
      ∀ ξ, T (ξ, 0) = -(2 * r * g (extChartAt 𝓘(ℝ, E) q q) v ξ) := by
  obtain ⟨C, hC⟩ := exists_rayChart (E := E) q
  obtain ⟨r₀, h0, h1⟩ := C.exists_ray
  refine ⟨C.g, hC, r₀, h0, fun r hr hr' v hv => ?_⟩
  obtain ⟨k1, k2, k3, k4, -⟩ := h1 r hr hr' v hv
  have m0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have m1 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  refine ⟨C.ray r v r, ?_, fun T hT ξ => ?_⟩
  · have := k1 r m1 0 m0
    rwa [k3, zero_sub, abs_neg, abs_of_pos hr] at this
  · obtain ⟨γ, p, h2, h3, h4, h5⟩ := C.exists_path (k1.mono m0.1 le_rfl) hr
      fun s hs => k2 s ⟨m0.1.trans hs.1, hs.2⟩
    have e0 := h5 0 ⟨le_rfl, hr.le⟩
    have e1 := h5 r ⟨hr.le, le_rfl⟩
    have e2 := C.velocity_eq hr h4 h5 ⟨le_rfl, hr.le⟩ (C.hasDerivAt_ray k1 k2 ⟨by linarith, hr⟩)
    rw [sub_self] at e0 e2
    rw [k3] at e0
    rw [k4] at e2
    have e3 : (extChartAt 𝓘(ℝ, E) q q, extChartAt 𝓘(ℝ, E) q (C.ray r v r)) = (γ 0, γ (r - 0)) := Prod.ext e0 e1
    have e4 := C.metric.fderiv_sq_dist h2 h3 h4 (T := T) (by rw [← e3]; exact hT) ξ 0
    rw [e4, map_zero, ← e2, ← e0, sub_zero, zero_sub]
    simp only [RayChart.coord]; ring

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Y : Type} [MetricSpace Y] [CompactSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E') y)] [IsRiemannianManifold 𝓘(ℝ, E') Y]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : Y => TangentSpace 𝓘(ℝ, E') y)]

omit [FiniteDimensional ℝ E] [CompactSpace X] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
theorem IsForm.center_pos {q : X} {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : IsForm q g) {v : E} (hv : v ≠ 0) :
    0 < g (extChartAt 𝓘(ℝ, E) q q) v v := by
  rw [hg.center]
  have : 0 < speed q v := norm_pos_iff (E := TangentSpace 𝓘(ℝ, E) q).2 hv
  positivity

/-- The squares of the distances to a few points nearby are coordinates. -/
theorem exists_distance_coordinates (q : X) (n : ℕ) (hn : n ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (b : Fin (finrank ℝ E) → X) (L : (Fin (finrank ℝ E) → ℝ) → E), (∀ i, dist (b i) q < ρ) ∧
      ContDiffAt ℝ n L (fun i => dist q (b i) ^ 2) ∧
      ∀ᶠ x in 𝓝 (extChartAt 𝓘(ℝ, E) q q), L (fun i => dist ((extChartAt 𝓘(ℝ, E) q).symm x) (b i) ^ 2) = x := by
  obtain ⟨r₁, h1, hS⟩ := exists_contDiffAt_sq_dist (E := E) q n
  obtain ⟨g, hg, r₀, h0, hG⟩ := exists_gradient (E := E) q
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  set φ := extChartAt 𝓘(ℝ, E) q
  set o := φ q
  let r := min r₀ (min (r₁ / 2) (ρ / 2))
  have hr : 0 < r := lt_min h0 (lt_min (by linarith) (by linarith))
  have hr0 : r ≤ r₀ := min_le_left _ _
  have hr1 : r < r₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr2 : r < ρ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  let β := finBasis ℝ E
  have hβ : ∀ i, 0 < g o (β i) (β i) := fun i => hg.center_pos (β.ne_zero i)
  let c (i : Fin (finrank ℝ E)) : ℝ := (√(g o (β i) (β i)))⁻¹
  have hc : ∀ i, 0 < c i := fun i => inv_pos.2 (Real.sqrt_pos.2 (hβ i))
  have hv : ∀ i, g o (c i • β i) (c i • β i) = 1 := fun i => by
    simp only [map_smul, smul_apply, smul_eq_mul, c]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hβ i).le, inv_mul_cancel₀ (hβ i).ne']
  choose b b1 b2 using fun i => hG r hr hr0 (c i • β i) (hv i)
  have b3 := fun i => hS (b i) (by rw [b1]; exact hr1)
  let G (x : E) (i : Fin (finrank ℝ E)) : ℝ := dist (φ.symm x) (b i) ^ 2
  have e : ∀ i, (fun x => G x i) = (fun z : E × E => dist (φ.symm z.1) (φ.symm z.2) ^ 2) ∘ fun x => (x, φ (b i)) :=
    fun i => funext fun x => by simp only [G, Function.comp_apply, φ.left_inv (b3 i).1]
  have hGc : ContDiffAt ℝ n G o := contDiffAt_pi.2 fun i => by
    rw [e i]; exact ContDiffAt.comp o (b3 i).2 (contDiffAt_id.prodMk contDiffAt_const)
  let A : E →L[ℝ] Fin (finrank ℝ E) → ℝ := fderiv ℝ G o
  have hA : HasFDerivAt G A o := (hGc.differentiableAt hn').hasFDerivAt
  have hAe : ∀ ξ i, A ξ i = -(2 * r * g o (c i • β i) ξ) := fun ξ i => by
    have k1 := ((b3 i).2.differentiableAt hn').hasFDerivAt
    have k2 : HasFDerivAt (fun x : E => (x, φ (b i))) ((ContinuousLinearMap.id ℝ E).prod 0) o :=
      (hasFDerivAt_id o).prodMk (hasFDerivAt_const _ _)
    have k3 := HasFDerivAt.comp o k1 k2
    rw [← e i] at k3
    have k4 := congrArg (fun T : E →L[ℝ] ℝ => T ξ) ((hasFDerivAt_pi'.1 hA i).unique k3)
    exact k4.trans (b2 i _ k1 ξ)
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun ξ hξ => by
    by_contra hne
    have k1 : ∀ i, g o (β i) ξ = 0 := fun i => by
      have k := congrFun hξ i
      rw [hAe, map_smul, smul_apply, smul_eq_mul] at k
      have : r * c i * g o (β i) ξ = 0 := by simp only [Pi.zero_apply] at k; linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_pos hr (hc i)).ne'
    have k2 : ((g o).flip ξ : E →ₗ[ℝ] ℝ) = 0 := β.ext fun i => k1 i
    have k3 : g o ξ ξ = 0 := congrArg (fun T : E →ₗ[ℝ] ℝ => T ξ) k2
    exact (hg.center_pos hne).ne' k3
  let A' : E ≃L[ℝ] Fin (finrank ℝ E) → ℝ :=
    (LinearMap.linearEquivOfInjective (A : E →ₗ[ℝ] _) hinj (by simp)).toContinuousLinearEquiv
  have hA' : HasFDerivAt G (A' : E →L[ℝ] _) o := hA.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have ho : G o = fun i => dist q (b i) ^ 2 := by simp only [G, o, φ, extChartAt_to_inv]
  refine ⟨b, hGc.localInverse hA' hn', fun i => by rw [b1]; exact hr2, ?_, ?_⟩
  · rw [← ho]; exact hGc.to_localInverse hA' hn'
  · exact (hGc.hasStrictFDerivAt hA' hn').eventually_left_inverse

/-- A map onto `Y` that multiplies all distances by `c` is smooth. -/
theorem contMDiff_of_dist {f : X → Y} {c : ℝ} (hc : 0 < c) (hf : ∀ x y, dist (f x) (f y) = c * dist x y)
    (hs : Function.Surjective f) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) fun x y => (hf x y).le).continuous
  intro q
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  rw [show range 𝓘(ℝ, E) = univ by simp, contDiffWithinAt_univ, contDiffAt_infty]
  intro n
  refine ContDiffAt.of_le (n := ((n + 1 : ℕ) : ℕ∞ω)) ?_ (by exact_mod_cast n.le_succ)
  obtain ⟨r, hr, hS⟩ := exists_contDiffAt_sq_dist (E := E) q (n + 1)
  obtain ⟨b, L, b1, b2, b3⟩ := exists_distance_coordinates (E := E') (f q) (n + 1) n.succ_ne_zero (mul_pos hc hr)
  choose a ha using fun i => hs (b i)
  set φ := extChartAt 𝓘(ℝ, E) q
  set ψ := extChartAt 𝓘(ℝ, E') (f q)
  have ha1 : ∀ i, dist (a i) q < r := fun i => by
    have := b1 i
    rw [← ha, hf] at this
    exact lt_of_mul_lt_mul_left this hc.le
  let D (x : E) (i : Fin (finrank ℝ E')) : ℝ := c ^ 2 * dist (φ.symm x) (a i) ^ 2
  have hD : ContDiffAt ℝ (n + 1 : ℕ) D (φ q) := contDiffAt_pi.2 fun i => by
    have k := (hS (a i) (ha1 i)).2.comp (φ q) (contDiffAt_id.prodMk (contDiffAt_const (c := φ (a i))))
    refine contDiffAt_const.mul (k.congr_of_eventuallyEq (.of_forall fun x => ?_))
    simp only [Function.comp_apply, id_eq]
    rw [φ.left_inv (hS (a i) (ha1 i)).1]
  have hDq : D (φ q) = fun i => dist (f q) (b i) ^ 2 := funext fun i => by
    simp only [D, φ, extChartAt_to_inv]; rw [← ha, hf, mul_pow]
  have hφ : ContinuousAt (fun x => f (φ.symm x)) (φ q) :=
    ContinuousAt.comp hcont.continuousAt (continuousAt_extChartAt_symm q)
  have hφq : f (φ.symm (φ q)) = f q := by rw [extChartAt_to_inv]
  have hs1 : ∀ᶠ x in 𝓝 (φ q), f (φ.symm x) ∈ ψ.source :=
    hφ.eventually_mem (by rw [hφq]; exact extChartAt_source_mem_nhds _)
  have hs2 : Tendsto (fun x => ψ (f (φ.symm x))) (𝓝 (φ q)) (𝓝 (ψ (f q))) := by
    have k := ContinuousAt.comp (g := ψ) (f := fun x => f (φ.symm x)) (x := φ q)
      (by rw [hφq]; exact continuousAt_extChartAt _) hφ
    have k' := k.tendsto
    simp only [Function.comp_apply, hφq] at k'
    exact k'
  refine (ContDiffAt.comp (g := L) (φ q) (by rw [hDq]; exact b2) hD).congr_of_eventuallyEq ?_
  filter_upwards [hs1, hs2.eventually b3] with x k1 k2
  rw [ψ.left_inv k1] at k2
  refine k2.symm.trans (congrArg L (funext fun i => ?_))
  rw [← ha, hf, mul_pow]

omit [CompactSpace X] [CompactSpace Y] in
/-- The derivative of a map that multiplies all distances by `c` multiplies all norms by `c`. -/
theorem speed_of_dist {f : X → Y} {c : ℝ} (hc : 0 < c) (hf : ∀ x y, dist (f x) (f y) = c * dist x y) {q : X}
    {A : E →L[ℝ] E'} (hA : HasFDerivAt (fun x => extChartAt 𝓘(ℝ, E') (f q) (f ((extChartAt 𝓘(ℝ, E) q).symm x))) A
      (extChartAt 𝓘(ℝ, E) q q)) (v : E) : speed (f q) (A v) = c * speed q v := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) fun x y => (hf x y).le).continuous
  set φ := extChartAt 𝓘(ℝ, E) q
  let l (s : ℝ) : E := φ q + s • v
  let γ (s : ℝ) : X := φ.symm (l s)
  have l0 : l 0 = φ q := by simp [l]
  have hl : HasDerivAt l v 0 := 
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ q)).congr_deriv (one_smul ℝ v)
  have γ0 : γ 0 = q := by simp only [γ, l0, φ, extChartAt_to_inv]
  have hγ : ContinuousAt γ 0 :=
    ContinuousAt.comp (g := φ.symm) (by rw [l0]; exact continuousAt_extChartAt_symm q) hl.continuousAt
  have d1 : HasDerivAt (fun s => φ (γ s)) v 0 := hl.congr_of_eventuallyEq (by
    filter_upwards [hl.continuousAt.eventually_mem (by rw [l0]; exact extChartAt_target_mem_nhds q)] with s hs
    exact φ.right_inv hs)
  have d2 : HasDerivAt (fun s => extChartAt 𝓘(ℝ, E') (f q) (f (γ s))) (A v) 0 := by
    rw [← l0] at hA
    exact hA.comp_hasDerivAt (0 : ℝ) hl
  have t1 := tendsto_dist_div (E := E) (c := γ) (w := v) (S := univ) (s₀ := 0) hγ.continuousWithinAt
    (by rw [γ0]; exact d1.hasDerivWithinAt)
  have t2 := tendsto_dist_div (E := E') (c := fun s => f (γ s)) (w := A v) (S := univ) (s₀ := 0)
    (hcont.continuousAt.comp hγ).continuousWithinAt (by rw [γ0]; exact d2.hasDerivWithinAt)
  rw [γ0] at t1 t2
  have : (𝓝[univ \ {(0 : ℝ)}] 0).NeBot := by rw [← compl_eq_univ_sdiff]; infer_instance
  exact tendsto_nhds_unique t2 ((t1.const_mul c).congr fun s => by rw [hf, mul_div_assoc])

/-- Similar spaces have conformally isometric spacetimes. -/
theorem Similar.exists_isConformalIsometry (h : Similar X Y) : ∃ Φ : ℝ × X ≃ ℝ × Y,
    IsConformalIsometry E E' ∞ Φ ∧ ∀ p q, Before (Φ p) (Φ q) ↔ Before p q := by
  obtain ⟨c, hc, f, hf⟩ := h
  have hf' : ∀ x y, dist (f.symm x) (f.symm y) = c⁻¹ * dist x y := fun x y => by
    have := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at this
    rw [this, inv_mul_cancel_left₀ hc.ne']
  have s1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := contMDiff_of_dist hc hf f.surjective
  have s2 : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f.symm := contMDiff_of_dist (inv_pos.2 hc) hf' f.symm.surjective
  let Φ : ℝ × X ≃ ℝ × Y := (Equiv.mulLeft₀ c hc.ne').prodCongr f
  have m1 : ContMDiff (𝓔 E) (𝓔 E') ∞ Φ :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk (s1.comp contMDiff_snd)
  have m2 : ContMDiff (𝓔 E') (𝓔 E) ∞ Φ.symm :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk (s2.comp contMDiff_snd)
  refine ⟨Φ, ⟨m1, m2, fun _ => c ^ 2, fun _ => by positivity, fun p v => ?_⟩, fun p q => ?_⟩
  · have h1 := (contMDiffAt_iff.1 (s1 p.2)).2
    rw [show range 𝓘(ℝ, E) = univ by simp, contDiffWithinAt_univ] at h1
    have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
    have h3 := speed_of_dist hc hf h2 v.2
    have h4 := hasFDerivAt_inCharts (m1.contMDiffAt.mdifferentiableAt (x := p) (by simp))
    have h6 : HasFDerivAt (fun z : ℝ × E => extChartAt 𝓘(ℝ, E') (f p.2) (f ((extChartAt 𝓘(ℝ, E) p.2).symm z.2)))
        ((fderiv ℝ (extChartAt 𝓘(ℝ, E') (f p.2) ∘ f ∘ (extChartAt 𝓘(ℝ, E) p.2).symm)
          (extChartAt 𝓘(ℝ, E) p.2 p.2)).comp (ContinuousLinearMap.snd ℝ ℝ E)) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) :=
      HasFDerivAt.comp (g := extChartAt 𝓘(ℝ, E') (f p.2) ∘ f ∘ (extChartAt 𝓘(ℝ, E) p.2).symm)
        (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) h2 (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
    have h5 : HasFDerivAt (inCharts E E' Φ p.2 (Φ p).2) ((c • ContinuousLinearMap.fst ℝ ℝ E).prod
        ((fderiv ℝ (extChartAt 𝓘(ℝ, E') (f p.2) ∘ f ∘ (extChartAt 𝓘(ℝ, E) p.2).symm)
          (extChartAt 𝓘(ℝ, E) p.2 p.2)).comp (ContinuousLinearMap.snd ℝ ℝ E))) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) :=
      ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.const_smul c).prodMk h6
    rw [h4.unique h5]
    change speed (f p.2) _ ^ 2 - (c * v.1) ^ 2 = c ^ 2 * (speed p.2 v.2 ^ 2 - v.1 ^ 2)
    rw [mul_sub, ← mul_pow, ← mul_pow]
    exact congrArg (fun a => a ^ 2 - (c * v.1) ^ 2) h3
  · change dist (f p.2) (f q.2) < c * q.1 - c * p.1 ↔ dist p.2 q.2 < q.1 - p.1
    rw [hf, ← mul_sub]
    exact mul_lt_mul_iff_right₀ hc

end Distance

end PhysicalMemory
