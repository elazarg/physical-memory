module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicalMemory.Geometry.Conformal

/-!
# Averages of conformal fields over the time

The average of a conformal field over short times is again a conformal field, and it is differentiable once more in the
time. So a continuously differentiable conformal field is close to one that has several derivatives in time.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {a b ε : ℝ} {B : Set E} {K : ℝ × E → ℝ × E}

/-- The average over the times between `t` and `t + ε`. -/
noncomputable def average (ε : ℝ) (K : ℝ × E → ℝ × E) (z : ℝ × E) : ℝ × E :=
  ∫ r in (0 : ℝ)..1, K (z.1 + ε * r, z.2)

/-- The change between `t` and `t + ε`, divided by `ε`. -/
noncomputable def change (ε : ℝ) (K : ℝ × E → ℝ × E) (z : ℝ × E) : ℝ × E :=
  ε⁻¹ • (K (z.1 + ε, z.2) - K z)

theorem hasFDerivAt_translate {z : ℝ × E} {s : ℝ} (hK : DifferentiableAt ℝ K (z.1 + s, z.2)) :
    HasFDerivAt (fun y : ℝ × E => K (y.1 + s, y.2)) (fderiv ℝ K (z.1 + s, z.2)) z := by
  have h1 : HasFDerivAt (fun y : ℝ × E => (y.1 + s, y.2)) (ContinuousLinearMap.id ℝ (ℝ × E)) z :=
    ((hasFDerivAt_fst.add_const s).prodMk hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
  exact (hK.hasFDerivAt.comp z h1).congr_fderiv (ContinuousLinearMap.comp_id _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_translate (hε : 0 < ε) {z : ℝ × E} (hz : z ∈ Ioo a (b - ε) ×ˢ B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (z.1 + ε * r, z.2) ∈ Ioo a b ×ˢ B := by
  have h1 : ε * r ≤ ε := mul_le_of_le_one_right hε.le hr.2
  have h2 : 0 ≤ ε * r := mul_nonneg hε.le hr.1
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

theorem contDiffOn_translates (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) :
    ContDiffOn ℝ 1 (Function.uncurry fun (z : ℝ × E) (r : ℝ) => K (z.1 + ε * r, z.2))
      ((Ioo a (b - ε) ×ˢ B) ×ˢ uIcc 0 1) := by
  refine hK.comp (f := fun y : (ℝ × E) × ℝ => (y.1.1 + ε * y.2, y.1.2)) (by fun_prop) fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hy
  exact mem_translate hε hy.1 hy.2

theorem fderiv_translate (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε) ×ˢ B) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun y : ℝ × E => K (y.1 + ε * r, y.2)) (fderiv ℝ K (z.1 + ε * r, z.2)) z :=
  hasFDerivAt_translate ((hK.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds (mem_translate hε hz hr))).differentiableAt
    one_ne_zero)

theorem hasFDerivAt_average (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε) ×ˢ B) :
    HasFDerivAt (average ε K) (∫ r in (0 : ℝ)..1, fderiv ℝ K (z.1 + ε * r, z.2)) z := by
  refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    ((isOpen_Ioo.prod hB).mem_nhds hz) (contDiffOn_translates hε hK)).congr_fderiv ?_
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le zero_le_one] at hr
  exact (fderiv_translate hε hB hK hz hr).fderiv

theorem contDiffOn_average (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) :
    ContDiffOn ℝ 1 (average ε K) (Ioo a (b - ε) ×ˢ B) :=
  ContDiffOn.parametric_intervalIntegral (n := 1) (isOpen_Ioo.prod hB) (contDiffOn_translates hε hK)

theorem continuousOn_translates (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε) ×ˢ B) : ContinuousOn (fun r : ℝ => K (z.1 + ε * r, z.2)) (Icc 0 1) :=
  hK.continuousOn.comp (by fun_prop) fun _ hr => mem_translate hε hz hr

theorem continuousOn_fderiv_translates (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε) ×ˢ B) : ContinuousOn (fun r : ℝ => fderiv ℝ K (z.1 + ε * r, z.2)) (Icc 0 1) :=
  (hK.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod hB) le_rfl).comp (by fun_prop) fun _ hr => mem_translate hε hz hr

theorem fderiv_average_time [CompleteSpace E] (hε : 0 < ε) (hB : IsOpen B)
    (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε) ×ˢ B) : fderiv ℝ (average ε K) z (1, 0) = change ε K z := by
  have h1 := (continuousOn_fderiv_translates hε hB hK hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [(hasFDerivAt_average hε hB hK hz).fderiv, ContinuousLinearMap.intervalIntegral_apply h1]
  have h2 : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r => K (z.1 + ε * r, z.2))
      (ε • fderiv ℝ K (z.1 + ε * r, z.2) (1, 0)) r := fun r hr => by
    rw [uIcc_of_le zero_le_one] at hr
    have k1 := (hK.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds (mem_translate hε hz hr))).differentiableAt one_ne_zero
    have k2 : HasDerivAt (fun r : ℝ => (z.1 + ε * r, z.2)) (ε, (0 : E)) r :=
      (by simpa using ((hasDerivAt_id r).const_mul ε).const_add z.1 : HasDerivAt (fun r => z.1 + ε * r) ε r).prodMk
        (hasDerivAt_const r z.2)
    refine (k1.hasFDerivAt.comp_hasDerivAt r k2).congr_deriv ?_
    rw [← map_smul]; simp
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (by
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact ((continuousOn_fderiv_translates hε hB hK hz).clm_apply continuousOn_const).const_smul ε)
  rw [intervalIntegral.integral_smul] at h3
  rw [change, ← inv_smul_smul₀ hε.ne' (∫ _ in (0 : ℝ)..1, _), h3]
  simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_shrink (hε : 0 < ε) {z : ℝ × E} (hz : z ∈ Ioo a (b - ε) ×ˢ B) :
    z ∈ Ioo a b ×ˢ B ∧ (z.1 + ε, z.2) ∈ Ioo a b ×ˢ B :=
  ⟨⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩, ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩⟩

theorem hasFDerivAt_change (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε) ×ˢ B) :
    HasFDerivAt (change ε K) (ε⁻¹ • (fderiv ℝ K (z.1 + ε, z.2) - fderiv ℝ K z)) z := by
  have hd : ∀ y ∈ Ioo a b ×ˢ B, DifferentiableAt ℝ K y := fun y hy =>
    (hK.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨h1, h2⟩ := mem_shrink hε hz
  have h3 : HasFDerivAt (fun y => K (y.1 + ε, y.2) - K y) _ z :=
    (hasFDerivAt_translate (hd _ h2)).sub (hd _ h1).hasFDerivAt
  exact h3.const_smul ε⁻¹

theorem contDiffOn_change (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) :
    ContDiffOn ℝ 1 (change ε K) (Ioo a (b - ε) ×ˢ B) := by
  refine ContDiffOn.const_smul _ (ContDiffOn.sub ?_ (hK.mono fun z hz => (mem_shrink hε hz).1))
  exact hK.comp (f := fun y : ℝ × E => (y.1 + ε, y.2)) (by fun_prop) fun z hz => (mem_shrink hε hz).2

theorem change_average (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) {z : ℝ × E}
    (hz : z ∈ Ioo a (b - ε - ε) ×ˢ B) : change ε (average ε K) z = average ε (change ε K) z := by
  obtain ⟨h1, h2⟩ := mem_shrink hε hz
  simp only [change, average]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub]
  · simp only [add_right_comm]
  · have := (continuousOn_translates hε hK h2).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    simpa only [add_right_comm] using this
  · exact (continuousOn_translates hε hK h1).intervalIntegrable_of_Icc zero_le_one

theorem IsConformal.mono {U V : Set (ℝ × E)} (hK : IsConformal g U K) (h : V ⊆ U) : IsConformal g V K :=
  ⟨hK.contDiffOn.mono h, fun z hz => hK.space z (h hz), fun z hz => hK.time z (h hz)⟩

theorem IsConformal.change (hε : 0 < ε) (hB : IsOpen B) (hK : IsConformal g (Ioo a b ×ˢ B) K) :
    IsConformal g (Ioo a (b - ε) ×ˢ B) (change ε K) := by
  refine ⟨contDiffOn_change hε hK.contDiffOn, fun z hz v => ?_, fun z hz v => ?_⟩ <;>
    obtain ⟨h1, h2⟩ := mem_shrink hε hz <;> rw [(hasFDerivAt_change hε hB hK.contDiffOn hz).fderiv]
  · have k1 := hK.space _ h1 v
    have k2 := hK.space _ h2 v
    simp only [smul_apply, sub_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, map_smul, map_sub,
      smul_eq_mul, k1, k2]
  · have k1 := hK.time _ h1 v
    have k2 := hK.time _ h2 v
    simp only [PhysicalMemory.change, smul_apply, sub_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      map_smul, map_sub, smul_eq_mul] at k1 k2 ⊢
    linear_combination ε⁻¹ * (k2 - k1)

theorem IsConformal.average [CompleteSpace E] (hε : 0 < ε) (hB : IsOpen B) (hK : IsConformal g (Ioo a b ×ˢ B) K) :
    IsConformal g (Ioo a (b - ε) ×ˢ B) (average ε K) := by
  refine ⟨contDiffOn_average hε hB hK.contDiffOn, fun z hz v => ?_, fun z hz v => ?_⟩ <;>
    rw [(hasFDerivAt_average hε hB hK.contDiffOn hz).fderiv] <;>
    have i1 := (continuousOn_fderiv_translates hε hB hK.contDiffOn hz).intervalIntegrable_of_Icc (μ := volume)
      zero_le_one
  · let l : (ℝ × E →L[ℝ] ℝ × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp (.apply ℝ (ℝ × E) (0, v)) -
      ((g z.2 v).comp (.snd ℝ ℝ E)).comp (.apply ℝ (ℝ × E) (1, 0))
    have h1 := l.intervalIntegral_comp_comm i1
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))] at h1
    · simp only [intervalIntegral.integral_zero] at h1
      exact sub_eq_zero.1 h1.symm
    · intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      exact sub_eq_zero.2 (hK.space _ (mem_translate hε hz hr) v)
  · let l : (ℝ × E →L[ℝ] ℝ × E) →L[ℝ] ℝ := ((g z.2 v).comp (.snd ℝ ℝ E)).comp (.apply ℝ (ℝ × E) (0, v)) -
      (g z.2 v v) • (ContinuousLinearMap.fst ℝ ℝ E).comp (.apply ℝ (ℝ × E) (1, 0))
    let l' : ℝ × E →L[ℝ] ℝ := (1 / 2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ v).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp (fderiv ℝ g z.2))).comp (.snd ℝ ℝ E)
    have i2 := (continuousOn_translates hε hK.contDiffOn hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have h1 := l.intervalIntegral_comp_comm i1
    have h2 := l'.intervalIntegral_comp_comm i2
    have h3 : ∫ r in (0 : ℝ)..1, l' (K (z.1 + ε * r, z.2)) =
        ∫ r in (0 : ℝ)..1, -l (fderiv ℝ K (z.1 + ε * r, z.2)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      have := hK.time _ (mem_translate hε hz hr) v
      simp [l, l'] at this ⊢
      linarith
    rw [intervalIntegral.integral_neg, h1, h2] at h3
    simp [l, l'] at h3
    simp only [PhysicalMemory.average]
    linarith

/-- The averages of a conformal field with their derivatives in time. -/
noncomputable def averages (ε : ℝ) (K : ℝ × E → ℝ × E) (j : ℕ) : ℝ × E → ℝ × E := (change ε)^[j] ((average ε)^[4 - j] K)

theorem contDiffOn_iterate_change (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) (j : ℕ) :
    ContDiffOn ℝ 1 ((change ε)^[j] K) (Ioo a (b - j * ε) ×ˢ B) := by
  induction j with
  | zero => simpa using hK
  | succ j ih =>
    rw [Function.iterate_succ_apply', show b - ((j + 1 : ℕ) : ℝ) * ε = b - j * ε - ε by push_cast; ring]
    exact contDiffOn_change hε ih

theorem iterate_change_average (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) (j : ℕ) :
    EqOn ((change ε)^[j] (average ε K)) (average ε ((change ε)^[j] K)) (Ioo a (b - j * ε - ε) ×ˢ B) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro z hz
    have e : b - ((j + 1 : ℕ) : ℝ) * ε - ε = b - j * ε - ε - ε := by push_cast; ring
    rw [e] at hz
    obtain ⟨h1, h2⟩ := mem_shrink hε hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← change_average hε (contDiffOn_iterate_change hε hK j) hz]
    simp only [change]
    rw [ih h1, ih h2]

theorem isChain_averages [CompleteSpace E] (hε : 0 < ε) (hB : IsOpen B) (hK : IsConformal g (Ioo a b ×ˢ B) K) :
    IsChain g (Ioo a (b - 4 * ε) ×ˢ B) (averages ε K) := by
  have h1 : ∀ n : ℕ, IsConformal g (Ioo a (b - n * ε) ×ˢ B) ((average ε)^[n] K) := fun n => by
    induction n with
    | zero => simpa using hK
    | succ n ih =>
      rw [Function.iterate_succ_apply', show b - ((n + 1 : ℕ) : ℝ) * ε = b - n * ε - ε by push_cast; ring]
      exact ih.average hε hB
  have h2 : ∀ (n j : ℕ), IsConformal g (Ioo a (b - n * ε - j * ε) ×ˢ B) ((change ε)^[j] ((average ε)^[n] K)) :=
    fun n j => by
      induction j with
      | zero => simpa using h1 n
      | succ j ih =>
        rw [Function.iterate_succ_apply',
          show b - n * ε - ((j + 1 : ℕ) : ℝ) * ε = b - n * ε - j * ε - ε by push_cast; ring]
        exact ih.change hε hB
  refine ⟨fun j hj => ?_, fun j hj z hz => ?_⟩
  · have h3 := h2 (4 - j) j
    rw [show b - ((4 - j : ℕ) : ℝ) * ε - j * ε = b - 4 * ε by rw [Nat.cast_sub hj]; push_cast; ring] at h3
    exact h3
  · set L := (average ε)^[3 - j] K
    have hL := (h1 (3 - j)).contDiffOn
    have e1 : averages ε K j = (change ε)^[j] (average ε L) := by
      rw [averages, show 4 - j = (3 - j) + 1 by omega, Function.iterate_succ_apply']
    have e2 : averages ε K (j + 1) = change ε ((change ε)^[j] L) := by
      rw [averages, show 4 - (j + 1) = 3 - j by omega, Function.iterate_succ_apply']
    have e3 : b - 4 * ε = b - ((3 - j : ℕ) : ℝ) * ε - j * ε - ε := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e3] at hz
    have h4 : averages ε K j =ᶠ[𝓝 z] average ε ((change ε)^[j] L) := by
      filter_upwards [(isOpen_Ioo.prod hB).mem_nhds hz] with y hy
      rw [e1]; exact iterate_change_average hε hL j hy
    rw [h4.fderiv_eq, e2, fderiv_average_time hε hB (contDiffOn_iterate_change hε hL j) hz]

end PhysicalMemory
