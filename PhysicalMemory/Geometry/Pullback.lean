module

public import PhysicalMemory.Geometry.Finite

/-!
# The pullback of a velocity field

An isomorphism `Φ` takes a family `G` to the family `Φ⁻¹ G Φ`. This gives a linear map of the velocity fields. Along a
family `Φ = F s` its derivative at `s = 0` is the bracket of the two velocities.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) 2 X]

/-- An isomorphism that is twice continuously differentiable, read in charts. -/
theorem contDiffAt_inCharts_of_contMDiff {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MetricSpace Y]
    [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') 2 Y] {Φ : ℝ × X → ℝ × Y} (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) {q : X} {q' : Y}
    {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (hz' : (Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2 ∈ (extChartAt 𝓘(ℝ, E') q').source) :
    ContDiffAt ℝ 2 (inCharts E E' Φ q q') z := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓔 E) 2 (fun w : ℝ × E => (w.1, (extChartAt 𝓘(ℝ, E) q).symm w.2)) z := by
    refine contDiffAt_fst.contMDiffAt.prodMk ?_
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := (extChartAt 𝓘(ℝ, E) q).symm)
      (f := fun w : ℝ × E => w.2) z ?_ contDiffAt_snd.contMDiffAt
    exact (contMDiffOn_extChartAt_symm (n := 2) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓔 E') 2 (fun w : ℝ × E => Φ (w.1, (extChartAt 𝓘(ℝ, E) q).symm w.2)) z :=
    ContMDiffAt.comp (I' := 𝓔 E) (g := Φ) z h.contMDiffAt h1
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') 2
      (fun w : ℝ × E => extChartAt 𝓘(ℝ, E') q' (Φ (w.1, (extChartAt 𝓘(ℝ, E) q).symm w.2)).2) z := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E')) (g := extChartAt 𝓘(ℝ, E') q') z ?_ (contMDiffAt_snd.comp _ h2)
    exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E')])
  exact ((contMDiffAt_fst.comp _ h2).contDiffAt).prodMk h3.contDiffAt

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem Family.contMDiff_map (F : Family E X) (s : ℝ) : ContMDiff (𝓔 E) (𝓔 E) 2 (F.map s) :=
  F.smooth.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem Family.contMDiff_map_symm (F : Family E X) (s : ℝ) : ContMDiff (𝓔 E) (𝓔 E) 2 (F.map s).symm :=
  F.smooth_symm.comp (contMDiff_const.prodMk contMDiff_id)

/-- The velocity of the family `Φ⁻¹ G Φ`, computed with any chart at the image of the event. -/
theorem velocity_conj {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MetricSpace Y] [ChartedSpace E' Y]
    [IsManifold 𝓘(ℝ, E') 2 Y] (G : Family E' Y) (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ)
    (h' : ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm) (p : ℝ × X) {q' : Y}
    (hq : (Φ p).2 ∈ (extChartAt 𝓘(ℝ, E') q').source) :
    (G.conj Φ h h').velocity p = fderiv ℝ (inCharts E' E Φ.symm q' p.2) ((Φ p).1, extChartAt 𝓘(ℝ, E') q' (Φ p).2)
      (inChart q' G.velocity ((Φ p).1, extChartAt 𝓘(ℝ, E') q' (Φ p).2)) := by
  set z : ℝ × E' := ((Φ p).1, extChartAt 𝓘(ℝ, E') q' (Φ p).2) with hz
  have hzt : z.2 ∈ (extChartAt 𝓘(ℝ, E') q').target := (extChartAt 𝓘(ℝ, E') q').map_source hq
  have hzs : (extChartAt 𝓘(ℝ, E') q').symm z.2 = (Φ p).2 := (extChartAt 𝓘(ℝ, E') q').left_inv hq
  have h1 : ContDiffAt ℝ 2 (inCharts E' E Φ.symm q' p.2) z := by
    refine contDiffAt_inCharts_of_contMDiff h' hzt ?_
    rw [hzs, hz]
    simp only [Prod.mk.eta, Φ.symm_apply_apply]
    exact mem_extChartAt_source p.2
  have h2 := G.hasDerivAt_field hzt
  have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := inCharts E' E Φ.symm q' p.2) (f := fun s => G.local' q' (s, z))
    (by rw [G.local'_zero hzt]; exact (h1.differentiableAt two_ne_zero).hasFDerivAt) h2
  rw [G.field_eq hzt] at h3
  have hpt : extChartAt 𝓘(ℝ, E) p.2 p.2 ∈ (extChartAt 𝓘(ℝ, E) p.2).target := mem_extChartAt_target p.2
  refine ((G.conj Φ h h').hasDerivAt_field (q := p.2) (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hpt).unique
    (h3.congr_of_eventuallyEq ?_)
  have h4 : Continuous fun s => (G.map s (Φ p)).2 :=
    continuous_snd.comp (G.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), (G.map s (Φ p)).2 ∈ (extChartAt 𝓘(ℝ, E') q').source :=
    h4.continuousAt.eventually_mem ((isOpen_extChartAt_source q').mem_nhds (by rw [G.zero]; exact hq))
  filter_upwards [h5] with s hs
  have h6 : (extChartAt 𝓘(ℝ, E) p.2).symm (extChartAt 𝓘(ℝ, E) p.2 p.2) = p.2 := extChartAt_to_inv p.2
  simp only [Function.comp_apply, Family.local', inCharts, Family.conj, OrderMap.trans_apply, h6, hzs]
  simp only [hz, Prod.mk.eta, (extChartAt 𝓘(ℝ, E') q').left_inv hs]

/-- The pullback of a field. -/
noncomputable def pullback (Φ : OrderMap X X) : (ℝ × X → ℝ × E) →ₗ[ℝ] (ℝ × X → ℝ × E) where
  toFun K p := fderiv ℝ (inCharts E E Φ.symm (Φ p).2 p.2) ((Φ p).1, extChartAt 𝓘(ℝ, E) (Φ p).2 (Φ p).2)
      (inChart (Φ p).2 K ((Φ p).1, extChartAt 𝓘(ℝ, E) (Φ p).2 (Φ p).2))
  map_add' K K' := funext fun p => by rw [inChart_add, map_add]; rfl
  map_smul' c K := funext fun p => by rw [inChart_smul, map_smul]; rfl

theorem pullback_velocity (G : Family E X) (Φ : OrderMap X X) (h : ContMDiff (𝓔 E) (𝓔 E) 2 Φ)
    (h' : ContMDiff (𝓔 E) (𝓔 E) 2 Φ.symm) : pullback Φ G.velocity = (G.conj Φ h h').velocity :=
  funext fun p => (velocity_conj G Φ h h' p (mem_extChartAt_source _)).symm

/-- The velocity of the inverse maps. -/
theorem Family.field_symm (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    F.symm.field q z = -F.field q z := by
  have h1 := F.symm.field_comp F hz
  have h2 : (F.symm.comp F).field q z = 0 := by
    refine ((F.symm.comp F).hasDerivAt_field hz).unique ((hasDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
      (.of_forall fun s => ?_))
    simp only [Family.local', inCharts, Family.comp, Family.symm, OrderMap.trans_apply, OrderMap.symm_apply_apply,
      (extChartAt 𝓘(ℝ, E) q).right_inv hz]
  rw [h2] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- The derivative of the pullback along a family is a bracket. -/
theorem hasDerivAt_pullback (F G : Family E X) (p : ℝ × X) :
    HasDerivAt (fun s => pullback (F.map s) G.velocity p)
      (fderiv ℝ (inChart p.2 G.velocity) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) (F.velocity p) -
        fderiv ℝ (inChart p.2 F.velocity) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) (G.velocity p)) 0 := by
  set z : ℝ × E := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) with hz
  have hzt : z.2 ∈ (extChartAt 𝓘(ℝ, E) p.2).target := mem_extChartAt_target p.2
  have hzs : (extChartAt 𝓘(ℝ, E) p.2).symm z.2 = p.2 := extChartAt_to_inv p.2
  have hF : F.field p.2 z = F.velocity p := rfl
  have hG : inChart p.2 G.velocity z = G.velocity p := (G.field_eq hzt).symm
  -- the inverse maps and the field in the chart
  let W := F.symm.local' p.2
  have hW : ContDiffAt ℝ 2 W (0, z) := F.symm.contDiffAt_local' hzt
  have hc : HasDerivAt (fun s => F.local' p.2 (s, z)) (F.velocity p) 0 := F.hasDerivAt_field hzt
  have hc0 : F.local' p.2 (0, z) = z := F.local'_zero hzt
  have hKd : HasFDerivAt (inChart p.2 G.velocity) (fderiv ℝ (inChart p.2 G.velocity) z) (F.local' p.2 (0, z)) := by
    rw [hc0]
    exact ((contDiffAt_inChart ⟨G, rfl⟩ hzt).differentiableAt one_ne_zero).hasFDerivAt
  have hk : HasDerivAt (fun s => inChart p.2 G.velocity (F.local' p.2 (s, z)))
      (fderiv ℝ (inChart p.2 G.velocity) z (F.velocity p)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := inChart p.2 G.velocity) (f := fun s => F.local' p.2 (s, z)) hKd hc
  have hW1 : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) (0, z)) (0, F.local' p.2 (0, z)) := by
    rw [hc0]
    exact ((hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hW2 : HasDerivAt (fun s => fderiv ℝ W (s, F.local' p.2 (s, z)))
      (fderiv ℝ (fderiv ℝ W) (0, z) (1, F.velocity p)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => (s, F.local' p.2 (s, z))) hW1
      (hasDerivAt_pair (hasDerivAt_id (0 : ℝ)) hc)
  have h1 := hW2.clm_apply (hasDerivAt_pair (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hk)
  -- the pullback in these terms
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), pullback (F.map s) G.velocity p =
      fderiv ℝ W (s, F.local' p.2 (s, z)) (0, inChart p.2 G.velocity (F.local' p.2 (s, z))) := by
    have k1 : Continuous fun s => (F.map s p).2 :=
      continuous_snd.comp (F.smooth.continuous.comp (continuous_id.prodMk continuous_const))
    have k2 : ∀ᶠ s in 𝓝 (0 : ℝ), (F.map s p).2 ∈ (extChartAt 𝓘(ℝ, E) p.2).source :=
      k1.continuousAt.eventually_mem ((isOpen_extChartAt_source p.2).mem_nhds (by
        rw [F.zero]; exact mem_extChartAt_source p.2))
    have k3 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 W (s, F.local' p.2 (s, z)) := by
      have : Tendsto (fun s => (s, F.local' p.2 (s, z))) (𝓝 0) (𝓝 (0, z)) := by
        have := (hasDerivAt_pair (hasDerivAt_id (0 : ℝ)) hc).continuousAt.tendsto
        simpa only [id_eq, hc0] using this
      exact this.eventually (hW.eventually (by simp))
    filter_upwards [k2, k3] with s hs hs'
    rw [pullback_velocity G (F.map s) (F.contMDiff_map s) (F.contMDiff_map_symm s),
      velocity_conj G (F.map s) _ _ p hs]
    have k4 : F.local' p.2 (s, z) = ((F.map s p).1, extChartAt 𝓘(ℝ, E) p.2 (F.map s p).2) := by
      simp only [Family.local', inCharts, hzs]; rfl
    rw [k4] at hs' ⊢
    have k5 := HasFDerivAt.comp ((F.map s p).1, extChartAt 𝓘(ℝ, E) p.2 (F.map s p).2) (g := W)
      (f := fun w : ℝ × E => (s, w)) (hs'.differentiableAt two_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right s _)
    have k6 : HasFDerivAt (inCharts E E (F.map s).symm p.2 p.2) _
      ((F.map s p).1, extChartAt 𝓘(ℝ, E) p.2 (F.map s p).2) := k5
    rw [k6.fderiv]; rfl
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [hc0, hG]
  -- exchange the derivatives
  have h3 : fderiv ℝ W (0, z) (0, fderiv ℝ (inChart p.2 G.velocity) z (F.velocity p)) =
      fderiv ℝ (inChart p.2 G.velocity) z (F.velocity p) := by
    rw [F.symm.fderiv_local' hzt, zero_smul, zero_add]
  have h4 : fderiv ℝ (fderiv ℝ W) (0, z) (1, F.velocity p) (0, G.velocity p) =
      -fderiv ℝ (inChart p.2 F.velocity) z (G.velocity p) := by
    have hsym : IsSymmSndFDerivAt ℝ W (0, z) := hW.isSymmSndFDerivAt (by simp)
    rw [hsym]
    have k1 : HasFDerivAt (fun w : ℝ × E => fderiv ℝ W (0, w) (1, F.velocity p))
        (((ContinuousLinearMap.apply ℝ (ℝ × E) ((1 : ℝ), F.velocity p)).comp (fderiv ℝ (fderiv ℝ W) (0, z))).comp
          (.inr ℝ ℝ (ℝ × E))) z := by
      have k2 : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) (0, z)) (0, z) := by rwa [hc0] at hW1
      exact (ContinuousLinearMap.apply ℝ (ℝ × E) ((1 : ℝ), F.velocity p)).hasFDerivAt.comp z
        (k2.comp z (hasFDerivAt_prodMk_right 0 z))
    have k3 : ∀ᶠ w in 𝓝 z, fderiv ℝ W (0, w) (1, F.velocity p) = -inChart p.2 F.velocity w + F.velocity p := by
      filter_upwards [continuousAt_snd.eventually_mem ((isOpen_extChartAt_target p.2).mem_nhds hzt)] with w hw
      rw [F.symm.fderiv_local' hw, one_smul, F.field_symm hw, F.field_eq hw]
    have k4 : HasFDerivAt (fun w => -inChart p.2 F.velocity w + F.velocity p)
        (-fderiv ℝ (inChart p.2 F.velocity) z) z :=
      ((contDiffAt_inChart ⟨F, rfl⟩ hzt).differentiableAt one_ne_zero).hasFDerivAt.neg.add_const _
    exact congrArg (fun T => T (G.velocity p)) (k1.unique (k4.congr_of_eventuallyEq k3))
  rw [h3, h4]; abel

end PhysicalMemory
