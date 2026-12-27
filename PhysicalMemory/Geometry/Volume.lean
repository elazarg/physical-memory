module

public import PhysicalMemory.Geometry.SimilaritySmooth
public import PhysicalMemory.Geometry.Random
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Volumes, and random events over similar spaces

The volume of a closed Riemannian manifold of dimension `d` is its Hausdorff measure of dimension `d`, up to a constant
factor that depends on `d` only. It is finite, and nonempty open sets have positive volume. A similarity takes a
probability measure with a continuous positive density to another one, and preserves the law of the order of random
events.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module Bundle MeasureTheory Measure
open scoped ContDiff ENNReal NNReal

section Volume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- A chart changes the distances by a bounded factor near its center. -/
theorem exists_lipschitz_chart (q : X) : ∃ (R : ℝ) (K : ℝ≥0), 0 < R ∧
    ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧
    LipschitzOnWith K (extChartAt 𝓘(ℝ, E) q).symm (ball (extChartAt 𝓘(ℝ, E) q q) R) ∧
    LipschitzOnWith K (extChartAt 𝓘(ℝ, E) q)
      ((extChartAt 𝓘(ℝ, E) q).symm '' ball (extChartAt 𝓘(ℝ, E) q q) R) := by
  obtain ⟨g, hg⟩ := exists_isForm (E := E) q
  obtain ⟨g', R, K, hR, hT, H⟩ := hg.exists_localMetric
  have hK := H.one_le
  have hR1 : R ≤ 1 / 8 := by nlinarith [H.radius, one_le_pow₀ hK (n := 2)]
  have hL : (Real.toNNReal (2 * K) : ℝ) = 2 * K := Real.coe_toNNReal _ (by positivity)
  refine ⟨R, Real.toNNReal (2 * K), hR, hT, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  · rw [hL, dist_comm a, dist_eq_norm]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 := (abs_le.1 (H.near a ha b hb)).2
    have h2 : g (extChartAt 𝓘(ℝ, E) q q + (a - extChartAt 𝓘(ℝ, E) q q)) (b - a) (b - a) ≤ K * ‖b - a‖ * ‖b - a‖ := by
      rw [add_sub_cancel]
      exact (le_abs_self _).trans (abs_apply_le_of_le (H.bound a ha) le_rfl le_rfl)
    rw [add_sub_cancel] at h2
    have h3 : ‖b - a‖ ≤ 1 := by
      have := norm_sub_le (b - extChartAt 𝓘(ℝ, E) q q) (a - extChartAt 𝓘(ℝ, E) q q)
      rw [sub_sub_sub_cancel_right] at this
      linarith [mem_ball_iff_norm.1 ha, mem_ball_iff_norm.1 hb]
    have h4 : ‖b - a‖ ^ 3 ≤ ‖b - a‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) h3 (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ K)
    have h6 : 2 * K * ‖b - a‖ ^ 2 ≤ (2 * K) ^ 2 * ‖b - a‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    rw [mul_pow]
    linarith
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hL, (extChartAt 𝓘(ℝ, E) q).right_inv (hT ha), (extChartAt 𝓘(ℝ, E) q).right_inv (hT hb), dist_comm a,
      dist_eq_norm]
    exact H.norm_le ha hb dist_nonneg

variable [MeasurableSpace X] [BorelSpace X]

variable (E X) in
/-- Compact sets have finite volume. -/
theorem isLocallyFiniteMeasure_hausdorff : IsLocallyFiniteMeasure (μH[finrank ℝ E] : Measure X) := by
  borelize E
  refine ⟨fun q => ?_⟩
  obtain ⟨R, K, hR, hT, h1, -⟩ := exists_lipschitz_chart (E := E) q
  refine ⟨_, ?_, (h1.hausdorffMeasure_image_le (d := finrank ℝ E) (by positivity)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)) measure_ball_lt_top)⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q,
    (continuousAt_extChartAt (I := 𝓘(ℝ, E)) q).preimage_mem_nhds (ball_mem_nhds _ hR)] with x hx hx'
  exact ⟨_, hx', (extChartAt 𝓘(ℝ, E) q).left_inv hx⟩

variable (E X) in
/-- Nonempty open sets have positive volume. -/
theorem isOpenPosMeasure_hausdorff : (μH[finrank ℝ E] : Measure X).IsOpenPosMeasure := by
  borelize E
  refine ⟨fun U hU ⟨q, hq⟩ h0 => ?_⟩
  obtain ⟨R, K, hR, hT, -, h1⟩ := exists_lipschitz_chart (E := E) q
  have h2 : ∀ᶠ a in 𝓝 (extChartAt 𝓘(ℝ, E) q q), (extChartAt 𝓘(ℝ, E) q).symm a ∈ U :=
    (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) q).eventually_mem
      (hU.mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds _ hR))
  set φ := extChartAt 𝓘(ℝ, E) q
  have h4 : φ '' (φ.symm '' ball (φ q) r) = ball (φ q) r := by
    rw [image_image]
    exact (image_congr fun a ha => φ.right_inv (hT (h3 ha).2)).trans (image_id _)
  have h5 := (h1.mono (image_mono fun a ha => (h3 ha).2)).hausdorffMeasure_image_le (d := finrank ℝ E)
    (by positivity)
  rw [h4, measure_mono_null (image_subset_iff.2 fun a ha => (h3 ha).1) h0, mul_zero] at h5
  exact (measure_ball_pos _ (φ q) hr).ne' (nonpos_iff_eq_zero.1 h5)

end Volume

section Density

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The measure `m` on the events over a space of dimension `d` has a continuous positive density. The density refers to
the product of the length of the time and the Hausdorff measure of dimension `d`. For a Riemannian manifold this is the
volume of `ℝ × X` up to a constant factor, which does not matter here. -/
def HasPositiveDensity (d : ℕ) (m : Measure (ℝ × X)) : Prop := ∃ ρ : ℝ × X → ℝ, Continuous ρ ∧ (∀ p, 0 < ρ p) ∧
  m = ((volume : Measure ℝ).prod μH[d]).withDensity fun p => ENNReal.ofReal (ρ p)

theorem HasPositiveDensity.isOpenPosMeasure [SecondCountableTopology X] {d : ℕ} {m : Measure (ℝ × X)}
    [SFinite (μH[d] : Measure X)] [(μH[d] : Measure X).IsOpenPosMeasure] (h : HasPositiveDensity d m) :
    m.IsOpenPosMeasure := by
  obtain ⟨ρ, h1, h2, rfl⟩ := h
  refine (withDensity_absolutelyContinuous' ?_ ?_).isOpenPosMeasure
  · exact (ENNReal.measurable_ofReal.comp h1.measurable).aemeasurable
  · exact .of_forall fun p => (ENNReal.ofReal_pos.2 (h2 p)).ne'

/-- A space of finite positive volume has a probability measure with a continuous positive density on its events. -/
theorem exists_hasPositiveDensity (d : ℕ) [IsFiniteMeasure (μH[d] : Measure X)] (h0 : (μH[d] : Measure X) univ ≠ 0) :
    ∃ m : Measure (ℝ × X), IsProbabilityMeasure m ∧ HasPositiveDensity d m := by
  set V := (μH[d] : Measure X) univ
  have hV : 0 < V.toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  refine ⟨_, ?_, fun p => ProbabilityTheory.gaussianPDFReal 0 1 p.1 * V.toReal⁻¹, ?_, fun p => ?_, rfl⟩
  · refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    have h1 : ∀ p : ℝ × X, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 p.1 * V.toReal⁻¹) =
        ProbabilityTheory.gaussianPDF 0 1 p.1 * V⁻¹ := fun p => by
      rw [ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _), ENNReal.ofReal_inv_of_pos hV,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
    simp only [h1]
    rw [lintegral_prod_mul (ProbabilityTheory.measurable_gaussianPDF 0 1).aemeasurable aemeasurable_const,
      ProbabilityTheory.lintegral_gaussianPDF_eq_one _ one_ne_zero, one_mul, lintegral_const,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]
  · have : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
      unfold ProbabilityTheory.gaussianPDFReal; fun_prop
    exact (this.comp continuous_fst).mul continuous_const
  · exact mul_pos (ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero) (inv_pos.2 hV)

theorem map_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α)
    (f : α → ℝ≥0∞) : (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs, e.restrict_map, lintegral_map_equiv]
  simp

/-- A map that multiplies the distances by `c` multiplies the Hausdorff measure of dimension `d` by `c ^ d`. -/
theorem map_hausdorffMeasure_of_dist {f : X ≃ₜ Y} {c : ℝ≥0} (hc : c ≠ 0)
    (hf : ∀ x y, dist (f x) (f y) = c * dist x y) (d : ℕ) :
    (μH[d] : Measure X).map f = (((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d) • (μH[d] : Measure Y) := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : LipschitzWith c f := .of_dist_le_mul fun x y => (hf x y).le
  have h2 : LipschitzWith c⁻¹ f.symm := .of_dist_le_mul fun x y => by
    have := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at this
    rw [this, NNReal.coe_inv, inv_mul_cancel_left₀ (by exact_mod_cast hc)]
  ext s hs
  rw [Measure.map_apply f.measurable hs, smul_apply, smul_eq_mul]
  have h3 := h1.hausdorffMeasure_image_le hd (f ⁻¹' s)
  have h4 := h2.hausdorffMeasure_image_le hd s
  rw [ENNReal.rpow_natCast] at h3 h4
  rw [f.image_preimage] at h3
  rw [f.symm.image_eq_preimage_symm, f.symm_symm] at h4
  refine h4.antisymm ?_
  calc ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d * μH[d] s ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d * ((c : ℝ≥0∞) ^ d * μH[d] (f ⁻¹' s)) := by gcongr
    _ = μH[d] (f ⁻¹' s) := by
      rw [← mul_assoc, ← mul_pow, ← ENNReal.coe_mul, inv_mul_cancel₀ hc, ENNReal.coe_one, one_pow, one_mul]

/-- Similar spaces have random events with the same law of the orders. -/
theorem Similar.exists_measures [SecondCountableTopology X] [SecondCountableTopology Y] (h : Similar X Y) (d : ℕ)
    [IsFiniteMeasure (μH[d] : Measure X)] [IsFiniteMeasure (μH[d] : Measure Y)]
    (h0 : (μH[d] : Measure X) univ ≠ 0) :
    ∃ (m : Measure (ℝ × X)) (m' : Measure (ℝ × Y)), IsProbabilityMeasure m ∧ IsProbabilityMeasure m' ∧
      HasPositiveDensity d m ∧ HasPositiveDensity d m' ∧ ∀ (σ : Type) [Fintype σ] (r : σ → σ → Prop),
        Measure.pi (fun _ : σ => m) {z | ∃ e : σ ≃ σ, ∀ i j, r i j ↔ Before (z (e i)) (z (e j))} =
          Measure.pi (fun _ : σ => m') {z | ∃ e : σ ≃ σ, ∀ i j, r i j ↔ Before (z (e i)) (z (e j))} := by
  obtain ⟨c, hc, f, hf⟩ := h
  lift c to ℝ≥0 using hc.le
  have hc0 : c ≠ 0 := by rintro rfl; exact lt_irrefl _ hc
  have hf' : ∀ x y, dist (f.symm x) (f.symm y) = (c⁻¹ : ℝ≥0) * dist x y := fun x y => by
    have := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply] at this
    rw [this, NNReal.coe_inv, inv_mul_cancel_left₀ hc.ne']
  let F : X ≃ₜ Y := ⟨f, (LipschitzWith.of_dist_le_mul fun x y => (hf x y).le).continuous,
    (LipschitzWith.of_dist_le_mul fun x y => (hf' x y).le).continuous⟩
  let T : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (c : ℝ) hc.ne'
  let Φ : ℝ × X ≃ₜ ℝ × Y := T.prodCongr F
  have hΦ : ∀ p q, Before (Φ p) (Φ q) ↔ Before p q := fun p q => by
    change dist (f p.2) (f q.2) < c * q.1 - c * p.1 ↔ dist p.2 q.2 < q.1 - p.1
    rw [hf, ← mul_sub]
    exact mul_lt_mul_iff_right₀ hc
  obtain ⟨m, hm, ρ, r1, r2, r3⟩ := exists_hasPositiveDensity (X := X) d h0
  -- the volume changes by a constant factor
  let C : ℝ := (c : ℝ)⁻¹ * (c : ℝ)⁻¹ ^ d
  have hC : 0 < C := by positivity
  have hvol : ((volume : Measure ℝ).prod (μH[d] : Measure X)).map Φ =
      ENNReal.ofReal C • (volume : Measure ℝ).prod (μH[d] : Measure Y) := by
    have k1 : (volume : Measure ℝ).map T = ENNReal.ofReal (c : ℝ)⁻¹ • volume := by
      rw [← abs_of_pos (inv_pos.2 hc)]; exact Real.map_volume_mul_left hc.ne'
    have k2 : (μH[d] : Measure X).map F = _ := map_hausdorffMeasure_of_dist (f := F) hc0 hf d
    have k3 := Measure.map_prod_map (volume : Measure ℝ) (μH[d] : Measure X) T.measurable F.measurable
    have k4 : (((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ d) = ENNReal.ofReal ((c : ℝ)⁻¹ ^ d) := by
      rw [ENNReal.ofReal_pow (by positivity), ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
    rw [k1, k2, k4, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (by positivity)] at k3
    exact k3.symm
  have hm' : IsProbabilityMeasure (m.map Φ) := (isProbabilityMeasure_map_iff Φ.measurable.aemeasurable).2 hm
  refine ⟨m, m.map Φ, hm, hm', ⟨ρ, r1, r2, r3⟩, ⟨fun p => C * ρ (Φ.symm p), ?_, fun p => mul_pos hC (r2 _), ?_⟩,
    fun σ _ r => ?_⟩
  · exact continuous_const.mul (r1.comp Φ.symm.continuous)
  · have k := map_withDensity Φ.toMeasurableEquiv ((volume : Measure ℝ).prod (μH[d] : Measure X))
      fun p => ENNReal.ofReal (ρ p)
    rw [← r3] at k
    change m.map Φ = Measure.withDensity (Measure.map Φ _) _ at k
    rw [k, hvol, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine congrArg _ (funext fun p => ?_)
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hC.le]; rfl
  · have k := measurePreserving_pi (fun _ : σ => m) (fun _ : σ => m.map Φ)
      fun _ => (⟨Φ.measurable, rfl⟩ : MeasurePreserving Φ m (m.map Φ))
    let e : (σ → ℝ × X) ≃ᵐ (σ → ℝ × Y) := MeasurableEquiv.piCongrRight fun _ => Φ.toMeasurableEquiv
    have k' : MeasurePreserving e (Measure.pi fun _ : σ => m) (Measure.pi fun _ : σ => m.map Φ) := k
    rw [← k'.measure_preimage_equiv]
    refine congrArg _ (Set.ext fun z => exists_congr fun s => forall₂_congr fun i j => ?_)
    exact iff_congr Iff.rfl (hΦ _ _).symm

end Density

end PhysicalMemory
