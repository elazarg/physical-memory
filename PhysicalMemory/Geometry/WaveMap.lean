module

public import PhysicalMemory.Geometry.Through
public import PhysicalMemory.Geometry.WaveFlow

/-!
# Maps from a region of events to a plane wave

A continuous injective map from an open set of events to a plane wave that preserves and reflects the strict order. Its
image is open. It also preserves and reflects the causal order and light.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Ψ` embeds the open set `O` of events in the plane wave `m`. -/
structure WaveMap (m : WaveForm F) (O : Set (ℝ × X)) (Ψ : ℝ × X → ℝ × ℝ × F) : Prop where
  isOrder : m.IsOrder
  contDiffOn : ContDiffOn ℝ 2 (fun x : ℝ × ℝ => m.form x.1 x.2) (m.dom ×ˢ m.dom)
  isOpen : IsOpen O
  continuousOn : ContinuousOn Ψ O
  injOn : InjOn Ψ O
  mem : ∀ a ∈ O, (Ψ a).2.1 ∈ m.dom
  before : ∀ a ∈ O, ∀ b ∈ O, Before a b ↔ m.Before (Ψ a) (Ψ b)

/-- Two points on one null line, the first one before the second. -/
def WaveForm.Light (m : WaveForm F) (P Q : ℝ × ℝ × F) : Prop := m.Le P Q ∧ ¬ m.Before P Q

/-- The inverse of an embedding of a region. -/
noncomputable def waveInv [Nonempty X] (O : Set (ℝ × X)) (Ψ : ℝ × X → ℝ × ℝ × F) : ℝ × ℝ × F → ℝ × X :=
  Function.invFunOn Ψ O

namespace WaveMap

variable {m : WaveForm F} {O : Set (ℝ × X)} {Ψ : ℝ × X → ℝ × ℝ × F} (h : WaveMap m O Ψ)
include h

theorem mono {O' : Set (ℝ × X)} (hO : IsOpen O') (hs : O' ⊆ O) : WaveMap m O' Ψ :=
  ⟨h.isOrder, h.contDiffOn, hO, h.continuousOn.mono hs, h.injOn.mono hs, fun a ha => h.mem a (hs ha),
    fun a ha b hb => h.before a (hs ha) b (hs hb)⟩

theorem symm_apply [Nonempty X] {a : ℝ × X} (ha : a ∈ O) : waveInv O Ψ (Ψ a) = a := h.injOn.leftInvOn_invFunOn ha

omit h [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem _root_.PhysicalMemory.waveInv_spec [Nonempty X] {P : ℝ × ℝ × F} (hP : P ∈ Ψ '' O) :
    waveInv O Ψ P ∈ O ∧ Ψ (waveInv O Ψ P) = P := Function.invFunOn_pos hP

/-- The image of a neighborhood is a neighborhood. -/
theorem image_mem_nhds [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ChartedSpace E X]
    (hd : finrank ℝ E = finrank ℝ F + 1) {a : ℝ × X} (ha : a ∈ O) {U : Set (ℝ × X)} (hU : U ∈ 𝓝 a) :
    Ψ '' U ∈ 𝓝 (Ψ a) := by
  let c := (extChartAt 𝓘(ℝ, E) a.2).symm
  let f (z : ℝ × E) : ℝ × X := (z.1, c z.2)
  have hc0 : c (extChartAt 𝓘(ℝ, E) a.2 a.2) = a.2 := extChartAt_to_inv (I := 𝓘(ℝ, E)) a.2
  let z₀ : ℝ × E := (a.1, extChartAt 𝓘(ℝ, E) a.2 a.2)
  have hf0 : f z₀ = a := Prod.ext rfl hc0
  let T : Set (ℝ × E) := univ ×ˢ (extChartAt 𝓘(ℝ, E) a.2).target
  have hT : T ∈ 𝓝 z₀ := prod_mem_nhds univ_mem (extChartAt_target_mem_nhds a.2)
  have hfT : ContinuousOn f T := continuousOn_fst.prodMk
    ((continuousOn_extChartAt_symm a.2).comp continuousOn_snd fun z hz => hz.2)
  have hfa : ContinuousAt f z₀ := hfT.continuousAt hT
  have h1 : T ∩ f ⁻¹' (U ∩ O) ∈ 𝓝 z₀ := inter_mem hT (hfa.preimage_mem_nhds (by
    rw [hf0]; exact inter_mem hU (h.isOpen.mem_nhds ha)))
  have h2 := image_mem_nhds_of_injOn (f := fun z => Ψ (f z)) (by simp [finrank_prod, hd]; ring) h1
    (h.continuousOn.comp (hfT.mono inter_subset_left) fun z hz => hz.2.2) (fun z hz w hw e => by
      have e1 := h.injOn hz.2.2 hw.2.2 e
      obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e1
      exact Prod.ext e2 ((extChartAt 𝓘(ℝ, E) a.2).symm.injOn hz.1.2 hw.1.2 e3))
  simp only [hf0] at h2
  refine mem_of_superset h2 ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hz.2.1, rfl⟩

theorem continuousAt_symm [Nonempty X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ChartedSpace E X]
    (hd : finrank ℝ E = finrank ℝ F + 1) {a : ℝ × X} (ha : a ∈ O) : ContinuousAt (waveInv O Ψ) (Ψ a) := by
  intro U hU
  rw [h.symm_apply ha] at hU
  change ∀ᶠ P in 𝓝 (Ψ a), waveInv O Ψ P ∈ U
  filter_upwards [h.image_mem_nhds hd ha (inter_mem hU (h.isOpen.mem_nhds ha))]
  rintro _ ⟨b, hb, rfl⟩
  rw [h.symm_apply hb.2]; exact hb.1

/-- The causal order is preserved and reflected. -/
theorem causal [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ChartedSpace E X]
    (hd : finrank ℝ E = finrank ℝ F + 1) {a b : ℝ × X} (ha : a ∈ O) (hb : b ∈ O) : Causal a b ↔ m.Le (Ψ a) (Ψ b) := by
  constructor
  · intro hab
    by_contra hn
    let Φ (x : O) : m.Point := ⟨Ψ x.1, h.mem _ x.2⟩
    have hΦ : Continuous Φ := (continuousOn_iff_continuous_domRestrict.1 h.continuousOn).subtype_mk _
    have h1 : IsOpen {x : O | ¬ m.Le (Ψ a) (Ψ x.1)} :=
      (WaveForm.isClosed_le.preimage (by fun_prop : Continuous fun x : O => (Φ ⟨a, ha⟩, Φ x))).isOpen_compl
    obtain ⟨U, hU, hU'⟩ := isOpen_induced_iff.1 h1
    have hbU : b ∈ U := by
      have : (⟨b, hb⟩ : O) ∈ Subtype.val ⁻¹' U := by rw [hU']; exact hn
      exact this
    obtain ⟨r, hr, hbr⟩ := exists_after ((hU.inter h.isOpen).mem_nhds ⟨hbU, hb⟩)
    have h2 : (⟨r, hr.2⟩ : O) ∈ Subtype.val ⁻¹' U := hr.1
    rw [hU'] at h2
    exact h2 ((h.before a ha r hr.2).1 (hab.trans_before hbr)).le
  · intro hab
    by_contra hn
    have h1 : IsOpen {x : ℝ × X | ¬ Causal a x} :=
      (isClosed_causal.preimage (by fun_prop : Continuous fun x => (a, x))).isOpen_compl
    have h2 := h.image_mem_nhds hd hb (inter_mem (h1.mem_nhds hn) (h.isOpen.mem_nhds hb))
    obtain ⟨_, ⟨r, hr, rfl⟩, -, hr'⟩ := hab.exists_before_right (h.mem a ha) (h.mem b hb) h2
    exact hr.1 ((h.before a ha r hr.2).2 hr').causal

/-- Light is preserved and reflected. -/
theorem null [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [ChartedSpace E X]
    (hd : finrank ℝ E = finrank ℝ F + 1) {a b : ℝ × X} (ha : a ∈ O) (hb : b ∈ O) : Null a b ↔ m.Light (Ψ a) (Ψ b) := by
  rw [null_iff, h.causal hd ha hb, h.before a ha b hb, WaveForm.Light]

end WaveMap

/-- The points of a light ray that is given by some parameter. -/
theorem exists_ray_of_null {c : ℝ → ℝ × X} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hi : InjOn c (Icc a b))
    (h1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Null (c s) (c t)) : ∃ σ : ℝ → X,
      StrictMonoOn (fun s => (c s).1) (Icc a b) ∧ IsRay σ (c a).1 (c b).1 ∧ ∀ s ∈ Icc a b, σ (c s).1 = (c s).2 := by
  have hmono : StrictMonoOn (fun s => (c s).1) (Icc a b) := fun s hs t ht hst => by
    have h2 := h1 s hs t ht hst.le
    have h3 : (c s).1 ≤ (c t).1 := by unfold Null at h2; linarith [dist_nonneg.trans_eq h2]
    refine lt_of_le_of_ne h3 fun h4 => hst.ne (hi hs ht (Prod.ext h4 ?_))
    exact dist_eq_zero.1 (h2.trans (sub_eq_zero.2 h4.symm))
  have hc1 : ContinuousOn (fun s => (c s).1) (Icc a b) := continuous_fst.comp_continuousOn hc
  let σ (u : ℝ) : X := (c (Function.invFunOn (fun s => (c s).1) (Icc a b) u)).2
  have h2 : ∀ s ∈ Icc a b, σ (c s).1 = (c s).2 := fun s hs => by
    have := hmono.injOn.leftInvOn_invFunOn hs
    simp only [σ]
    exact congrArg (fun r => (c r).2) this
  refine ⟨σ, hmono, fun u hu v hv => ?_, h2⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hc1 hu
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab hc1 hv
  rw [h2 s hs, h2 t ht]
  rcases le_total s t with h | h
  · rw [h1 s hs t ht h, abs_of_nonneg (sub_nonneg.2 (hmono.monotoneOn hs ht h))]
  · rw [dist_comm, h1 t ht s hs h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono.monotoneOn ht hs h))]

end PhysicalMemory
