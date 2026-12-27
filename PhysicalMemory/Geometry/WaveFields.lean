module

public import PhysicalMemory.Geometry.WaveRegular
public import PhysicalMemory.Geometry.LightField

/-!
# The symmetries of the plane wave as fields on the spacetime

A symmetry of the plane wave gives a field on the region that preserves light, so it is conformal. The accelerations of
these fields at one event span a space of one dimension less than the space.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X]
  [ChartedSpace E X] {q : X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace RayChart

variable (C : RayChart E q)

theorem symm_event {a : ℝ × X} (ha : a.2 ∈ ball q C.r) :
    ((C.event a).1, (extChartAt 𝓘(ℝ, E) q).symm (C.event a).2) = a := Prod.ext rfl (C.symm_coord ha)

/-- The set of events in the chart is open. -/
theorem isOpen_event {O : Set (ℝ × X)} (hO : IsOpen O) (h : ∀ a ∈ O, a.2 ∈ ball q C.r) : IsOpen (C.event '' O) := by
  let f (z : ℝ × E) : ℝ × X := (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)
  have hT : IsOpen ((univ : Set ℝ) ×ˢ (extChartAt 𝓘(ℝ, E) q).target) := isOpen_univ.prod (isOpen_extChartAt_target q)
  have hf : ContinuousOn f ((univ : Set ℝ) ×ˢ (extChartAt 𝓘(ℝ, E) q).target) := continuousOn_fst.prodMk
    ((continuousOn_extChartAt_symm q).comp continuousOn_snd fun z hz => hz.2)
  convert hf.isOpen_inter_preimage hT hO using 1
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨trivial, C.subset (C.near _ (h a ha)).2⟩, ?_⟩
    change f (C.event a) ∈ O
    rw [show f (C.event a) = a from C.symm_event (h a ha)]; exact ha
  · rintro ⟨hz, hz'⟩
    exact ⟨f z, hz', Prod.ext rfl ((extChartAt 𝓘(ℝ, E) q).right_inv hz.2)⟩

/-- Close to a point, the distance in the chart is at most a multiple of the distance. -/
theorem eventually_norm_le {x : E} (hx : x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) :
    ∀ᶠ y in 𝓝 x, ‖y - x‖ ^ 2 ≤ 2 * C.K * C.D x y ^ 2 := by
  have hK := C.metric.one_le
  have h1 : ∀ᶠ y in 𝓝 x, C.K ^ 2 * ‖y - x‖ < 1 / 2 :=
    (by fun_prop : Continuous fun y => C.K ^ 2 * ‖y - x‖).continuousAt.eventually_lt_const (by simp)
  filter_upwards [h1, isOpen_ball.mem_nhds hx] with y h2 hy
  have h3 := (abs_le.1 (C.metric.near x hx y hy)).1
  have h4 := C.metric.lower x hx (y - x)
  have h5 : C.K * (C.K * ‖y - x‖ ^ 3) ≤ 1 / 2 * ‖y - x‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2.le (sq_nonneg ‖y - x‖)
    linarith
  change -(C.K * ‖y - x‖ ^ 3) ≤ C.D x y ^ 2 - _ at h3
  have h6 : C.K * C.g x (y - x) (y - x) ≤ C.K * (C.D x y ^ 2 + C.K * ‖y - x‖ ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

end RayChart

/-- The derivative of a symmetry. -/
theorem WaveForm.hasFDerivAt_flowField {β : ℝ → F} {p : ℝ → F →L[ℝ] ℝ} {P : ℝ × ℝ × F}
    (hβ : DifferentiableAt ℝ β P.2.1) (hp : DifferentiableAt ℝ p P.2.1) (k : ℝ) :
    HasFDerivAt (WaveForm.flowField β p k) ((((p P.2.1).comp ((ContinuousLinearMap.snd ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F))) +
      ((fderiv ℝ p P.2.1).comp ((ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F)))).flip P.2.2)).prod
        ((0 : ℝ × ℝ × F →L[ℝ] ℝ).prod
          ((fderiv ℝ β P.2.1).comp ((ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F)))))) P := by
  have k0 : HasFDerivAt (fun P : ℝ × ℝ × F => P.2) (.snd ℝ ℝ (ℝ × F)) P := hasFDerivAt_snd
  have k1 := HasFDerivAt.comp (g := p) (f := fun P : ℝ × ℝ × F => P.2.1) P hp.hasFDerivAt k0.fst
  have k2 := HasFDerivAt.comp (g := β) (f := fun P : ℝ × ℝ × F => P.2.1) P hβ.hasFDerivAt k0.fst
  exact ((k1.clm_apply k0.snd).add_const k).prodMk ((hasFDerivAt_const (0 : ℝ) P).prodMk k2)

/-- A symmetry of the wave as a field on the events in the chart. -/
noncomputable def pullField [Nonempty X] (C : RayChart E q) (O : Set (ℝ × X)) (Ψ : ℝ × X → ℝ × ℝ × F) (β : ℝ → F)
    (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) (z : ℝ × E) : ℝ × E :=
  fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2))
    (WaveForm.flowField β p k (Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)))

/-- The time component of the field. It does not depend on the chart. -/
noncomputable def pullTime [Nonempty X] (O : Set (ℝ × X)) (Ψ : ℝ × X → ℝ × ℝ × F) (β : ℝ → F)
    (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) (a : ℝ × X) : ℝ :=
  deriv (fun ε => (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a))).1) 0

namespace WaveMap

variable [FiniteDimensional ℝ E] [Nonempty X] [FiniteDimensional ℝ F] [Nontrivial F] {m : WaveForm F} {O : Set (ℝ × X)}
  {Ψ : ℝ × X → ℝ × ℝ × F} (h : WaveMap m O Ψ) (C : RayChart E q) {r₁ : ℝ} (hC : C.IsShort r₁)
  (hO : ∀ a ∈ O, a.2 ∈ ball q r₁) (hd : finrank ℝ E = finrank ℝ F + 1) {a : ℝ × X} (ha : a ∈ O)
include h hC hO hd ha

theorem hasFDerivAt_inv : HasFDerivAt (fun P => C.event (waveInv O Ψ P))
    (fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ a)) (Ψ a) :=
  ((h.contDiffAt C hC hO hd ha).1.differentiableAt two_ne_zero).hasFDerivAt

/-- The derivatives of the map and of the inverse. -/
theorem fderiv_comp (y : ℝ × ℝ × F) : fderiv ℝ (fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a)
    (fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ a) y) = y := by
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  have h1 := h.hasFDerivAt_inv C hC hO hd ha
  have h2 := ((h.contDiffAt C hC hO hd ha).2.differentiableAt two_ne_zero).hasFDerivAt
  have h3 := HasFDerivAt.comp (g := fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2))
    (f := fun P => C.event (waveInv O Ψ P)) (Ψ a) (by rw [h.symm_apply ha]; exact h2) h1
  have h4 := h3.unique ((hasFDerivAt_id (Ψ a)).congr_of_eventuallyEq (by
    filter_upwards [h.image_mem_nhds hd ha (h.isOpen.mem_nhds ha)] with P hP
    obtain ⟨k1, k2⟩ := waveInv_spec hP
    simp only [Function.comp_apply, C.symm_event (hbig _ k1), k2, id]))
  exact congrArg (fun T : ℝ × ℝ × F →L[ℝ] ℝ × ℝ × F => T y) h4

/-- The motion along the symmetry. -/
theorem hasDerivAt_flow (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) :
    HasDerivAt (fun ε => C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a))))
      (pullField C O Ψ β p k (C.event a)) 0 := by
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  rw [pullField, C.symm_event (hbig a ha)]
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun P => C.event (waveInv O Ψ P))
    (f := fun ε => WaveForm.flowMap β p k ε (Ψ a)) (by
      rw [WaveForm.flowMap_zero]; exact h.hasFDerivAt_inv C hC hO hd ha) (WaveForm.hasDerivAt_flowMap β p k (Ψ a))

theorem pullField_fst (β : ℝ → F) (p : ℝ → F →L[ℝ] ℝ) (k : ℝ) :
    (pullField C O Ψ β p k (C.event a)).1 = pullTime O Ψ β p k a := by
  have k1 : HasDerivAt (fun ε => (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a))).1)
      (pullField C O Ψ β p k (C.event a)).1 0 := (h.hasDerivAt_flow C hC hO hd ha β p k).fst
  exact k1.deriv.symm

omit ha in
/-- The field is conformal. -/
theorem isConformal_pullField {r₀ : ℝ} (hr₀ : ∀ (V : Set (ℝ × E)) (K : ℝ × E → ℝ × E), IsOpen V →
      (∀ z ∈ V, z.2 ∈ C.coord '' ball q r₀) → ContDiffOn ℝ 1 K V → C.IsLightField V K → IsConformal C.g V K)
    (hO' : ∀ a ∈ O, a.2 ∈ ball q r₀) {I : Set ℝ} {β : ℝ → F} {p : ℝ → F →L[ℝ] ℝ} (hJ : m.JacobiField I β p)
    (hI : ∀ a ∈ O, (Ψ a).2.1 ∈ I) (k : ℝ) : IsConformal C.g (C.event '' O) (pullField C O Ψ β p k) := by
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  refine hr₀ _ _ (C.isOpen_event h.isOpen hbig) ?_ ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩; exact ⟨a.2, hO' a ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨k1, k2⟩ := h.contDiffAt C hC hO hd ha
    have k3 : ContDiffAt ℝ 1 (fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a) :=
      k2.of_le (by norm_num)
    have hs := C.symm_event (hbig a ha)
    have k4 : ContDiffAt ℝ 1 (fderiv ℝ (fun P => C.event (waveInv O Ψ P))) (Ψ a) := k1.fderiv_right (by norm_num)
    have hIn : I ∈ 𝓝 (Ψ a).2.1 := hJ.isOpen.mem_nhds (hI a ha)
    have k5 : ContDiffAt ℝ 1 (WaveForm.flowField β p k) (Ψ a) := by
      have l1 : ContDiffAt ℝ 1 (fun P : ℝ × ℝ × F => p P.2.1) (Ψ a) :=
        ContDiffAt.comp (g := p) (f := fun P : ℝ × ℝ × F => P.2.1) (Ψ a)
          ((hJ.contDiffOn'.contDiffAt hIn).of_le (by norm_num)) (by fun_prop)
      have l2 : ContDiffAt ℝ 1 (fun P : ℝ × ℝ × F => β P.2.1) (Ψ a) :=
        ContDiffAt.comp (g := β) (f := fun P : ℝ × ℝ × F => P.2.1) (Ψ a)
          ((hJ.contDiffOn.contDiffAt hIn).of_le (by norm_num)) (by fun_prop)
      exact ((l1.clm_apply (by fun_prop)).add contDiffAt_const).prodMk (contDiffAt_const.prodMk l2)
    refine ContDiffAt.clm_apply ?_ ?_
    · exact ContDiffAt.comp (g := fderiv ℝ (fun P => C.event (waveInv O Ψ P))) (C.event a) (by rw [hs]; exact k4) k3
    · exact ContDiffAt.comp (g := WaveForm.flowField β p k) (C.event a) (by rw [hs]; exact k5) k3
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hab
    have hnull : Null a b := by
      have : C.D (C.event a).2 (C.event b).2 = dist a.2 b.2 := by
        simp only [RayChart.event, RayChart.D, C.symm_coord (hbig a ha), C.symm_coord (hbig b hb)]
      rw [this] at hab
      exact hab.symm
    have hL := (h.null hd ha hb).1 hnull
    have da := h.hasDerivAt_flow C hC hO hd ha β p k
    have db := h.hasDerivAt_flow C hC hO hd hb β p k
    have e0 : ∀ a ∈ O, C.event (waveInv O Ψ (WaveForm.flowMap β p k 0 (Ψ a))) = C.event a := fun a ha => by
      rw [WaveForm.flowMap_zero, h.symm_apply ha]
    have hD := C.segments.hasFDerivAt_dist C.metric C.contDiffOn (fun _ _ => dist_nonneg)
      (q := ((C.event a).2, (C.event b).2)) (C.near₂ _ (hbig a ha) _ (hbig b hb)) (C.near _ (hbig a ha)).2 hne
    have hD : HasFDerivAt (fun z : E × E => C.D z.1 z.2) (fderiv ℝ (fun z : E × E => C.D z.1 z.2)
        ((C.event a).2, (C.event b).2)) ((C.event a).2, (C.event b).2) := hD.differentiableAt.hasFDerivAt
    have dab : HasDerivAt (fun ε => ((C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a)))).2,
        (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b)))).2))
        ((pullField C O Ψ β p k (C.event a)).2, (pullField C O Ψ β p k (C.event b)).2) 0 := da.snd.prodMk db.snd
    have d2 : ∀ {b : ℝ × X}, HasDerivAt (fun ε => C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b))))
        (pullField C O Ψ β p k (C.event b)) 0 → HasDerivAt
          (fun ε => (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b)))).1)
            (pullField C O Ψ β p k (C.event b)).1 0 := fun d => d.fst
    have dt : HasDerivAt (fun ε => (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b)))).1 -
        (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a)))).1)
        ((pullField C O Ψ β p k (C.event b)).1 - (pullField C O Ψ β p k (C.event a)).1) 0 :=
      (d2 db).fun_sub (d2 da)
    have d1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun z : E × E => C.D z.1 z.2)
      (f := fun ε => ((C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a)))).2,
        (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b)))).2)) (by rw [e0 a ha, e0 b hb]; exact hD)
      dab
    refine dt.unique (d1.congr_of_eventuallyEq ?_)
    have hin : ∀ a ∈ O, ∀ᶠ ε in 𝓝 (0 : ℝ), WaveForm.flowMap β p k ε (Ψ a) ∈ Ψ '' O := fun a ha =>
      (WaveForm.continuous_flowMap β p k (Ψ a)).continuousAt.eventually_mem (by
        rw [WaveForm.flowMap_zero]; exact h.image_mem_nhds hd ha (h.isOpen.mem_nhds ha))
    filter_upwards [hin a ha, hin b hb] with ε h1 h2
    obtain ⟨l1, l2⟩ := waveInv_spec h1
    obtain ⟨l3, l4⟩ := waveInv_spec h2
    have l5 : Null (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a))) (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b))) := by
      rw [h.null hd l1 l3, l2, l4]
      exact ⟨hJ.le_flowMap (hI a ha) (hI b hb) hL.1 k ε,
        fun c => hL.2 ((hJ.before_flowMap (hI a ha) (hI b hb) k ε).1 c)⟩
    have l6 : C.D (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a)))).2
        (C.event (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b)))).2 =
          dist (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ a))).2 (waveInv O Ψ (WaveForm.flowMap β p k ε (Ψ b))).2 := by
      simp only [RayChart.event, RayChart.D, C.symm_coord (hbig _ l1), C.symm_coord (hbig _ l3)]
    simp only [Function.comp_apply]
    rw [l6]
    exact l5.symm

/-- The direction `∂_u` of the wave has a time component. -/
theorem time_ne_zero : (fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ a) (1, 0, 0)).1 ≠ 0 := by
  intro h0
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  set L := fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ a)
  let c (s : ℝ) : ℝ × ℝ × F := Ψ a + s • (1, 0, 0)
  have hc0 : c 0 = Ψ a := by simp [c]
  have hc : HasDerivAt c (1, 0, 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0, 0) : ℝ × ℝ × F)).const_add (Ψ a)
    rw [one_smul] at this
    exact this
  have hd1 : HasDerivAt (fun s => C.event (waveInv O Ψ (c s))) (L (1, 0, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := fun P => C.event (waveInv O Ψ P)) (f := c)
      (by rw [hc0]; exact h.hasFDerivAt_inv C hC hO hd ha) hc
  have hds : HasDerivAt (fun s => (C.event (waveInv O Ψ (c s))).2) (L (1, 0, 0)).2 0 := hd1.snd
  have hdf : HasDerivAt (fun s => (C.event (waveInv O Ψ (c s))).1) (L (1, 0, 0)).1 0 := hd1.fst
  have hx := (hasDerivAt_iff_tendsto_slope_zero.1 hds).mono_left (nhdsGT_le_nhdsNE 0)
  have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hdf).mono_left (nhdsGT_le_nhdsNE 0)
  simp only [zero_add, hc0, h.symm_apply ha] at hx ht
  have hcoord : Tendsto (fun s => (C.event (waveInv O Ψ (c s))).2) (𝓝[>] 0) (𝓝 (C.event a).2) := by
    have := hds.continuousAt.tendsto
    simp only [hc0, h.symm_apply ha] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), c s ∈ Ψ '' O :=
    (hc.continuousAt.eventually_mem (by rw [hc0]; exact h.image_mem_nhds hd ha (h.isOpen.mem_nhds ha))).filter_mono
      nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto (hx.norm.pow 2) ((ht.pow 2).const_mul (2 * C.K)) (by
    filter_upwards [hin, hcoord.eventually (C.eventually_norm_le (C.near _ (hbig a ha)).2), self_mem_nhdsWithin]
      with s h1 h2 h3
    have h3 : 0 < s := h3
    obtain ⟨k1, k2⟩ := waveInv_spec h1
    have hnull : Null a (waveInv O Ψ (c s)) := (h.null hd ha k1).2 (by
      rw [k2]
      refine ⟨WaveForm.le_of_line (h.mem a ha) (by simp [c]) (by simp [c, h3.le]), fun k => ?_⟩
      have := k.1
      simp [c] at this)
    have hD : C.D (C.event a).2 (C.event (waveInv O Ψ (c s))).2 = (C.event (waveInv O Ψ (c s))).1 - (C.event a).1 := by
      simp only [RayChart.event, RayChart.D, C.symm_coord (hbig a ha), C.symm_coord (hbig _ k1)]
      exact hnull
    rw [hD] at h2
    simp only [norm_smul, smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg s⁻¹)
    linarith)
  rw [h0] at hle
  have hξ : (L (1, 0, 0)).2 = 0 := by
    have : ‖(L (1, 0, 0)).2‖ ^ 2 = 0 := le_antisymm (by simpa using hle) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hL : L (1, 0, 0) = 0 := Prod.ext h0 hξ
  have := h.fderiv_comp C hC hO hd ha (1, 0, 0)
  rw [show fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ a) (1, 0, 0) = 0 from hL, map_zero] at this
  exact one_ne_zero (congrArg Prod.fst this).symm

/-- Symmetries with independent momenta that vanish at the event have independent accelerations. -/
theorem linearIndependent_pullField {r₀ : ℝ} (hr₀ : ∀ (V : Set (ℝ × E)) (K : ℝ × E → ℝ × E), IsOpen V →
      (∀ z ∈ V, z.2 ∈ C.coord '' ball q r₀) → ContDiffOn ℝ 1 K V → C.IsLightField V K → IsConformal C.g V K)
    (hO' : ∀ a ∈ O, a.2 ∈ ball q r₀) {ι : Type} [Fintype ι] {I : ι → Set ℝ} {β : ι → ℝ → F} {p : ι → ℝ → F →L[ℝ] ℝ}
    (hJ : ∀ i, m.JacobiField (I i) (β i) (p i)) (hI : ∀ i, ∀ a ∈ O, (Ψ a).2.1 ∈ I i) (hβ : ∀ i, β i (Ψ a).2.1 = 0)
    (hp : LinearIndependent ℝ fun i => p i (Ψ a).2.1) : LinearIndependent ℝ fun i =>
      (fderiv ℝ (pullField C O Ψ (β i) (p i) (-(p i (Ψ a).2.1 (Ψ a).2.2))) (C.event a) (1, 0)).2 := by
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  have hs := C.symm_event (hbig a ha)
  obtain ⟨g1, g2⟩ := h.contDiffAt C hC hO hd ha
  set L := fderiv ℝ (fun P => C.event (waveInv O Ψ P)) (Ψ a)
  set M := fderiv ℝ (fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a)
  have hω : (L (1, 0, 0)).1 ≠ 0 := h.time_ne_zero C hC hO hd ha
  have hLM : ∀ y, M (L y) = y := h.fderiv_comp C hC hO hd ha
  -- the derivative of a field at the event, where the symmetry vanishes
  have hder : ∀ i, ∀ (v : E) (δ : ℝ) (ξ : F), M (0, v) = (δ, 0, ξ) →
      fderiv ℝ (pullField C O Ψ (β i) (p i) (-(p i (Ψ a).2.1 (Ψ a).2.2))) (C.event a) (0, v) =
        L (p i (Ψ a).2.1 ξ, 0, 0) := fun i v δ ξ hv => by
    have k1 : DifferentiableAt ℝ (fderiv ℝ (fun P => C.event (waveInv O Ψ P))) (Ψ a) :=
      (g1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have k2 := (g2.differentiableAt two_ne_zero).hasFDerivAt
    have k3 := HasFDerivAt.comp (g := fderiv ℝ (fun P => C.event (waveInv O Ψ P))) (C.event a)
      (by rw [hs]; exact k1.hasFDerivAt) k2
    have hIn := (hJ i).isOpen.mem_nhds (hI i a ha)
    have k4 := WaveForm.hasFDerivAt_flowField (((hJ i).contDiffOn.contDiffAt hIn).differentiableAt two_ne_zero)
      (((hJ i).contDiffOn'.contDiffAt hIn).differentiableAt two_ne_zero) (-(p i (Ψ a).2.1 (Ψ a).2.2))
    have k5 := HasFDerivAt.comp (g := WaveForm.flowField (β i) (p i) (-(p i (Ψ a).2.1 (Ψ a).2.2))) (C.event a)
      (by rw [hs]; exact k4) k2
    have k6 := k3.clm_apply k5
    have e0 : WaveForm.flowField (β i) (p i) (-(p i (Ψ a).2.1 (Ψ a).2.2)) (Ψ a) = 0 := by
      simp only [WaveForm.flowField, hβ i, add_neg_cancel]; rfl
    have k7 : HasFDerivAt (pullField C O Ψ (β i) (p i) (-(p i (Ψ a).2.1 (Ψ a).2.2))) _ (C.event a) := k6
    rw [k7.fderiv]
    have hv' : fderiv ℝ (fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a) (0, v) = (δ, 0, ξ) := hv
    have e1 : (WaveForm.flowField (β i) (p i) (-(p i (Ψ a).2.1 (Ψ a).2.2)) ∘
        fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a) = 0 := by
      rw [Function.comp_apply, hs, e0]
    rw [add_apply, ContinuousLinearMap.flip_apply, e1, map_zero, add_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hv', Function.comp_apply, hs]
    refine congrArg L (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  have hsp := fun i => (h.isConformal_pullField C hC hO hd hr₀ hO' (hJ i) (hI i)
    (-(p i (Ψ a).2.1 (Ψ a).2.2))).space (C.event a) ⟨a, ha, rfl⟩
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro c hc
  refine hp c (ContinuousLinearMap.ext fun ξ => ?_)
  -- a displacement of the place with the given change of `ζ`
  let δ : ℝ := -(L (0, 0, ξ)).1 / (L (1, 0, 0)).1
  have hy : L (δ, 0, ξ) = (0, (L (δ, 0, ξ)).2) := by
    refine Prod.ext ?_ rfl
    have e : ((δ, 0, ξ) : ℝ × ℝ × F) = (0, 0, ξ) + δ • (1, 0, 0) := by simp
    rw [e, map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, div_mul_cancel₀ _ hω, add_neg_cancel]
  have hM : M (0, (L (δ, 0, ξ)).2) = (δ, 0, ξ) := by rw [← hy, hLM]
  have k1 : ∀ i, C.g (C.event a).2 (L (δ, 0, ξ)).2 (fderiv ℝ (pullField C O Ψ (β i) (p i)
      (-(p i (Ψ a).2.1 (Ψ a).2.2))) (C.event a) (1, 0)).2 = p i (Ψ a).2.1 ξ * (L (1, 0, 0)).1 := fun i => by
    rw [← hsp i, hder i _ δ ξ hM]
    have e : ((p i (Ψ a).2.1 ξ, 0, 0) : ℝ × ℝ × F) = p i (Ψ a).2.1 ξ • (1, 0, 0) := by simp
    rw [e, map_smul]; rfl
  have k2 := congrArg (C.g (C.event a).2 (L (δ, 0, ξ)).2) hc
  simp only [map_sum, map_smul, k1, map_zero, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul] at k2
  have k3 : (∑ i, c i • p i (Ψ a).2.1) ξ = ∑ i, c i * p i (Ψ a).2.1 ξ :=
    map_sum (ContinuousLinearMap.apply ℝ ℝ ξ) _ _
  rw [k3, zero_apply]
  exact (mul_eq_zero.1 k2).resolve_right hω

end WaveMap

end PhysicalMemory
