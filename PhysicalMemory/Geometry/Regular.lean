module

public import PhysicalMemory.Geometry.OrderMap
public import PhysicalMemory.Geometry.Web
public import PhysicalMemory.Geometry.Directions

/-!
# Isomorphisms of the order are twice differentiable

Close to an event, clocks on `d + 2` light rays in general position determine the event. An isomorphism takes each
clock to a clock on the image of the ray, up to a change of time. So it is twice continuously differentiable in charts.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y] [ChartedSpace E' Y] {q : X} {q' : Y}

namespace RayChart

theorem symm_center (C : RayChart E q) (v w : E) : C.g (C.coord q) v w = C.g (C.coord q) w v :=
  C.metric.symm _ (C.near q C.center_mem).2 v w

theorem form_pos (C : RayChart E q) {x : E} (hx : x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) {v : E} (hv : v ≠ 0) :
    0 < C.g x v v := by
  have h1 := C.metric.lower x hx v
  have h2 : 0 < ‖v‖ ^ 2 := by positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) (zero_le_one.trans C.metric.one_le)

/-- Unit vectors with scalar product one are equal. -/
theorem eq_of_apply_eq_one (C : RayChart E q) {x : E} (hx : x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) {v w : E}
    (hv : C.g x v v = 1) (hw : C.g x w w = 1) (h : C.g x v w = 1) : v = w := by
  by_contra hne
  have h1 := C.form_pos hx (sub_ne_zero.2 hne)
  simp only [map_sub, sub_apply, hv, hw, h, C.metric.symm x hx w v] at h1
  norm_num at h1

theorem continuousOn_coord (C : RayChart E q) : ContinuousOn C.coord (ball q C.r) :=
  (continuousOn_extChartAt q).mono fun x hx => (C.near x hx).1

end RayChart

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (C : RayChart E q) (C' : RayChart E' q') (Φ : OrderMap X Y)

/-- `σ` is a light ray through the event `(0, q)`. -/
structure Through (C : RayChart E q) (σ : ℝ → X) (a : ℝ) : Prop where
  pos : 0 < a
  ray : IsRay σ (-a) a
  mem : ∀ s ∈ Icc (-a) a, σ s ∈ ball q C.r
  zero : σ 0 = q

omit [FiniteDimensional ℝ E] in
theorem Through.mono {C : RayChart E q} {σ : ℝ → X} {a b : ℝ} (h : Through C σ a) (hb : 0 < b) (hba : b ≤ a) :
    Through C σ b :=
  ⟨hb, h.ray.mono (by linarith) hba, fun s hs => h.mem s ⟨by linarith [hs.1], hs.2.trans hba⟩, h.zero⟩

/-- `Φ` takes the ray `σ` through `(0, q)` to the ray `σ'` through `(0, q')`, close to these events. -/
structure Sends (Φ : OrderMap X Y) (σ : ℝ → X) (σ' : ℝ → Y) : Prop where
  image : ∀ᶠ s in 𝓝 (0 : ℝ), (Φ (s, σ s)).2 = σ' (Φ (s, σ s)).1
  preimage : ∀ᶠ u in 𝓝 (0 : ℝ), (Φ.symm (u, σ' u)).2 = σ (Φ.symm (u, σ' u)).1

variable {C C' Φ}

theorem Sends.symm {σ : ℝ → X} {σ' : ℝ → Y} (h : Sends Φ σ σ') : Sends Φ.symm σ' σ := ⟨h.preimage, h.image⟩

omit [FiniteDimensional ℝ E] in
theorem Through.continuousAt {σ : ℝ → X} {a : ℝ} (h : Through C σ a) : ContinuousAt σ 0 :=
  h.ray.continuousOn.continuousAt (Icc_mem_nhds (by linarith [h.pos]) h.pos)

omit [FiniteDimensional ℝ E'] in
/-- The image of a ray depends only on the direction. -/
theorem Sends.velocity_eq {σ₁ σ₂ : ℝ → X} {σ₁' σ₂' : ℝ → Y} {a₁ a₂ a₁' : ℝ} (hΦ : Φ (0, q) = (0, q'))
    (h₁ : Sends Φ σ₁ σ₁') (h₂ : Sends Φ σ₂ σ₂') (t₁ : Through C σ₁ a₁) (t₂ : Through C σ₂ a₂) (t₁' : Through C' σ₁' a₁')
    (hv : C.velocity σ₁ 0 = C.velocity σ₂ 0) : C'.velocity σ₁' 0 = C'.velocity σ₂' 0 := by
  have hr : 0 < min a₁ a₂ := lt_min t₁.pos t₂.pos
  have k1 := t₁.mono hr (min_le_left _ _)
  have k2 := t₂.mono hr (min_le_right _ _)
  have heq : ∀ᶠ s in 𝓝 (0 : ℝ), σ₁ s = σ₂ s := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hr) hr] with s hs
    exact C.eq_of_velocity_eq (τ := 0) (r := min a₁ a₂) (by simpa using k1.ray) (by simpa using k2.ray)
      (by simpa using k1.mem) (by simpa using k2.mem) (t₁.zero.trans t₂.zero.symm) hv (by simpa using hs)
  have hc : Tendsto (fun u => (Φ.symm (u, σ₁' u)).1) (𝓝 0) (𝓝 0) := by
    have h3 : ContinuousAt (fun u => (Φ.symm (u, σ₁' u)).1) 0 :=
      (continuous_fst.comp Φ.symm.continuous).continuousAt.comp (f := fun u => (u, σ₁' u))
        (continuousAt_id.prodMk t₁'.continuousAt)
    have h4 : (Φ.symm (0, σ₁' 0)).1 = 0 := by rw [t₁'.zero, ← hΦ, Φ.symm_apply_apply]
    have h5 := h3.tendsto
    rwa [h4] at h5
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [h₁.preimage, hc.eventually heq, hc.eventually h₂.image] with u h3 h4 h5
  have h6 : ((Φ.symm (u, σ₁' u)).1, σ₂ (Φ.symm (u, σ₁' u)).1) = Φ.symm (u, σ₁' u) :=
    Prod.ext rfl (h4.symm.trans h3.symm)
  rw [h6, Φ.apply_symm_apply] at h5
  exact congrArg _ h5

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The image of a ray, with the change of time. -/
theorem Through.exists_image {σ : ℝ → X} {r : ℝ} (hΦ : Φ (0, q) = (0, q')) (h : Through C σ r)
    (hreg : ∀ s ∈ Icc (-r) r, (Φ (s, σ s)).2 ∈ ball q' C'.r) :
    ∃ θ : ℝ → ℝ, ∃ σ' : ℝ → Y, StrictMonoOn θ (Icc (-r) r) ∧ ContinuousOn θ (Icc (-r) r) ∧ θ 0 = 0 ∧
      IsRay σ' (θ (-r)) (θ r) ∧ (∀ u ∈ Icc (θ (-r)) (θ r), σ' u ∈ ball q' C'.r) ∧
      (∀ s ∈ Icc (-r) r, Φ (s, σ s) = (θ s, σ' (θ s))) ∧ (∃ a, Through C' σ' a) ∧ Sends Φ σ σ' := by
  have hr := h.pos
  have hrr : -r ≤ r := by linarith
  obtain ⟨θ, σ', h1, h2, h3, h4⟩ := Φ.exists_image hrr h.ray
  have m0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have h5 := h4 0 m0
  rw [h.zero, hΦ] at h5
  have hθ0 : θ 0 = 0 := (congrArg Prod.fst h5).symm
  have hσ0 : σ' 0 = q' := by
    have h6 := congrArg Prod.snd h5
    simp only [hθ0] at h6
    exact h6.symm
  have hlo : θ (-r) < 0 := hθ0 ▸ h1 ⟨le_rfl, hrr⟩ m0 (by linarith)
  have hhi : 0 < θ r := hθ0 ▸ h1 m0 ⟨hrr, le_rfl⟩ hr
  have hmem : ∀ u ∈ Icc (θ (-r)) (θ r), σ' u ∈ ball q' C'.r := fun u hu => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hrr h2 hu
    have := hreg s hs
    rwa [h4 s hs] at this
  refine ⟨θ, σ', h1, h2, hθ0, h3, hmem, h4, ⟨min (-θ (-r)) (θ r), lt_min (by linarith) hhi, ?_, ?_, hσ0⟩, ?_, ?_⟩
  · exact h3.mono (by linarith [min_le_left (-θ (-r)) (θ r)]) (min_le_right _ _)
  · exact fun u hu => hmem u ⟨by linarith [hu.1, min_le_left (-θ (-r)) (θ r)], hu.2.trans (min_le_right _ _)⟩
  · filter_upwards [Icc_mem_nhds (by linarith : -r < 0) hr] with s hs
    rw [h4 s hs]
  · filter_upwards [Icc_mem_nhds hlo hhi] with u hu
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hrr h2 hu
    rw [← h4 s hs, Φ.symm_apply_apply]

/-- The isomorphism in charts. -/
noncomputable def inCharts (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [ChartedSpace E X] [ChartedSpace E' Y] (Φ : ℝ × X → ℝ × Y) (q : X) (q' : Y) (z : ℝ × E) :
    ℝ × E' :=
  ((Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).1, extChartAt 𝓘(ℝ, E') q' (Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem inCharts_center (C : RayChart E q) (hΦ : Φ (0, q) = (0, q')) :
    inCharts E E' Φ q q' (0, C.coord q) = (0, extChartAt 𝓘(ℝ, E') q' q') := by
  unfold inCharts
  simp only [C.symm_coord C.center_mem, hΦ]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem continuousAt_symm (C : RayChart E q) :
    ContinuousAt (fun z : ℝ × E => (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (0, C.coord q) :=
  continuousAt_fst.prodMk (ContinuousAt.comp (g := (extChartAt 𝓘(ℝ, E) q).symm) (f := Prod.snd)
    (continuousAt_extChartAt_symm q) continuousAt_snd)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
theorem continuousAt_inCharts (C : RayChart E q) (hΦ : Φ (0, q) = (0, q')) :
    ContinuousAt (inCharts E E' Φ q q') (0, C.coord q) := by
  have h1 : ContinuousAt (fun z : ℝ × E => Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (0, C.coord q) :=
    Φ.continuous.continuousAt.comp (continuousAt_symm C)
  have h2 : Φ (0, (extChartAt 𝓘(ℝ, E) q).symm (C.coord q)) = (0, q') := by rw [C.symm_coord C.center_mem, hΦ]
  refine h1.fst.prodMk ?_
  refine ContinuousAt.comp (g := extChartAt 𝓘(ℝ, E') q')
    (f := fun z : ℝ × E => (Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2) ?_ h1.snd
  simp only [h2]
  exact continuousAt_extChartAt q'

/-- One clock, and its image. -/
theorem exists_clocks {σ : ℝ → X} {σ' : ℝ → Y} {r : ℝ} (hΦ : Φ (0, q) = (0, q')) (h : Through C σ r)
    (hreg : ∀ s ∈ Icc (-r) r, ∀ x, dist x q ≤ r → (Φ (s, x)).2 ∈ ball q' C'.r) (hs : Sends Φ σ σ') :
    ∃ (U : ℝ × E → ℝ) (U' : ℝ × E' → ℝ) (θ : ℝ → ℝ) (κ κ' : ℝ), κ ≠ 0 ∧ κ' ≠ 0 ∧ ContDiffAt ℝ 2 U (0, C.coord q) ∧
      ContDiffAt ℝ 2 U' (0, C'.coord q') ∧
      fderiv ℝ U (0, C.coord q) = κ • covector (C.g (C.coord q)) (C.velocity σ 0) ∧
      fderiv ℝ U' (0, C'.coord q') = κ' • covector (C'.g (C'.coord q')) (C'.velocity σ' 0) ∧
      (∃ V ∈ 𝓝 (U (0, C.coord q)), MonotoneOn θ V ∧ ContinuousOn θ V) ∧
      ∀ᶠ z in 𝓝 (0, C.coord q), U' (inCharts E E' Φ q q' z) = θ (U z) := by
  have hr := h.pos
  have hdq : ∀ s ∈ Icc (-r) r, dist (σ s) q = |s| := fun s hs => by
    rw [← h.zero, h.ray s hs 0 ⟨by linarith, hr.le⟩, zero_sub, abs_neg]
  have hdq' : ∀ s ∈ Icc (-r) r, dist (σ s) q ≤ r := fun s hs => by rw [hdq s hs]; exact abs_le.2 hs
  obtain ⟨θ₁, σ₁, a1, a2, a3, a4, a5, a6, ⟨a₁, a7⟩, a8⟩ := h.exists_image hΦ fun s hs' => hreg s hs' _ (hdq' s hs')
  have hv' : C'.velocity σ₁ 0 = C'.velocity σ' 0 := a8.velocity_eq hΦ hs h h a7 rfl
  set ρ := r / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hmρ : -ρ ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  -- the transverse ray
  let L (s : ℝ) : X := σ (-(2 * ρ) - s)
  have hLm : ∀ s ∈ Icc (-(2 * ρ)) 0, -(2 * ρ) - s ∈ Icc (-r) r := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hL : IsRay L (-(2 * ρ)) 0 := fun s hs t ht => by
    rw [h.ray _ (hLm s hs) _ (hLm t ht), abs_sub_comm]; congr 1; ring
  have hLb : ∀ s ∈ Icc (-(2 * ρ)) 0, L s ∈ ball q C.r := fun s hs => h.mem _ (hLm s hs)
  have hLρ : L (-ρ) = σ (-ρ) := by simp only [L]; congr 1; ring
  obtain ⟨θ, σ₂, b1, b2, b3, b4⟩ := Φ.exists_image (by linarith) hL
  have hsub : ∀ s ∈ Icc (-(2 * ρ)) 0, s ∈ Icc (-r) r := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have b5 : ∀ u ∈ Icc (θ (-(2 * ρ))) (θ 0), σ₂ u ∈ ball q' C'.r := fun u hu => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by linarith) b2 hu
    have := hreg s (hsub s hs) _ (hdq' _ (hLm s hs))
    rwa [show Φ (s, σ (-(2 * ρ) - s)) = _ from b4 s hs] at this
  have hi : -ρ ∈ Ioo (-(2 * ρ)) 0 := ⟨by linarith, by linarith⟩
  have hiI := Ioo_subset_Icc_self hi
  set τ := θ (-ρ)
  have hQ : θ₁ (-ρ) = τ ∧ σ₁ τ = σ₂ τ := by
    have k1 := a6 _ hmρ
    have k2 := b4 _ hiI
    rw [hLρ, k1] at k2
    have k3 := congrArg Prod.fst k2
    have k4 := congrArg Prod.snd k2
    simp only at k3 k4
    exact ⟨k3, by rw [k3] at k4; exact k4⟩
  have hm1 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hm2 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hm0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hτ1 : τ ∈ Ioo (θ₁ (-r)) (θ₁ r) := by
    rw [← hQ.1]; exact ⟨a1 hm1 hmρ (by linarith), a1 hmρ hm2 (by linarith)⟩
  have hτ2 : τ ∈ Ioo (θ (-(2 * ρ))) (θ 0) :=
    ⟨b1 ⟨le_rfl, by linarith⟩ hiI hi.1, b1 hiI ⟨by linarith, le_rfl⟩ hi.2⟩
  have hτ0 : τ < 0 := by rw [← hQ.1, ← a3]; exact a1 hmρ hm0 (by linarith)
  have h01 : (0 : ℝ) ∈ Ioo (θ₁ (-r)) (θ₁ r) := by
    rw [← a3]; exact ⟨a1 hm1 hm0 (by linarith), a1 hm0 hm2 hr⟩
  have hσ₁0 : σ₁ 0 = q' := a7.zero
  -- the clock in the source
  obtain ⟨V0, V1⟩ := C.velocity_ends h.ray h.mem (s := -ρ) (t := 0) ⟨by linarith, by linarith⟩ ⟨by linarith, hr⟩
    (by linarith)
  rw [h.zero] at V0 V1
  have hLv : C.velocity L (-ρ) = -C.velocity σ (-ρ) := by
    have k1 := C.hasDerivAt_ray h.ray h.mem (t := -ρ) ⟨by linarith, by linarith⟩
    have k2 : HasDerivAt (fun s => C.coord (σ (-(2 * ρ) - s))) (-C.velocity σ (-ρ)) (-ρ) := by
      refine HasDerivAt.comp_const_sub (f := fun s => C.coord (σ s)) (-(2 * ρ)) (-ρ) ?_
      rwa [show -(2 * ρ) - -ρ = -ρ by ring]
    exact k2.deriv
  have hσρ := h.mem _ hmρ
  have hne : C.coord (σ (-ρ)) ≠ C.coord q := fun k => by
    have k1 := hdq _ hmρ
    rw [C.coord_inj hσρ C.center_mem k, dist_self, abs_neg, abs_of_pos hρ0] at k1
    linarith
  have hsp := C.speed_ray h.ray h.mem (t := -ρ) ⟨by linarith, by linarith⟩
  obtain ⟨U, u1, u2, u3, u4⟩ := C.segments.exists_clock (x := C.coord q) C.metric C.contDiffOn (fun _ _ => dist_nonneg)
    (C.contDiffAt_ray hL hLb hi) (C.hasDerivAt_ray hL hLb hi) (congrArg C.coord hLρ)
    (C.near₂ _ hσρ _ C.center_mem) (C.near _ hσρ).2 (C.near _ C.center_mem).2 hne (t := 0)
    (by rw [C.symm_coord hσρ, C.symm_coord C.center_mem, hdq _ hmρ, abs_neg, abs_of_pos hρ0]; ring)
    (by rw [V0, hLv, map_neg, hsp]; norm_num)
  -- the clock in the target
  obtain ⟨V0', V1'⟩ := C'.velocity_ends a4 a5 hτ1 h01 hτ0
  rw [hσ₁0] at V0' V1'
  have hσ₁τ := a5 _ (Ioo_subset_Icc_self hτ1)
  have hdτ : dist (σ₁ τ) q' = -τ := by
    rw [← hσ₁0, a4 _ (Ioo_subset_Icc_self hτ1) _ (Ioo_subset_Icc_self h01), zero_sub, abs_neg, abs_of_neg hτ0]
  have hne' : C'.coord (σ₁ τ) ≠ C'.coord q' := fun k => by
    rw [C'.coord_inj hσ₁τ C'.center_mem k, dist_self] at hdτ
    linarith
  have htr : C'.g (C'.coord (σ₁ τ)) (C'.velocity σ₁ τ) (C'.velocity σ₂ τ) ≠ 1 := fun k => by
    have k1 := C'.speed_ray a4 a5 hτ1
    have k2 := C'.speed_ray b3 b5 hτ2
    rw [← hQ.2] at k2
    have k3 := C'.eq_of_apply_eq_one (C'.near _ hσ₁τ).2 k1 k2 k
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter isOpen_Ioo) τ ⟨hτ1, hτ2⟩
    have k4 : ∀ s ∈ Icc (τ - ε / 2) (τ + ε / 2), s ∈ Ioo (θ₁ (-r)) (θ₁ r) ∩ Ioo (θ (-(2 * ρ))) (θ 0) :=
      fun s hs => hε' (by
        rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have e1 := k4 (τ - ε / 2) ⟨le_rfl, by linarith⟩
    have e2 := k4 (τ + ε / 2) ⟨by linarith, le_rfl⟩
    have k5 := C'.eq_of_velocity_eq (a4.mono e1.1.1.le e2.1.2.le) (b3.mono e1.2.1.le e2.2.2.le)
      (fun s hs => a5 s (Ioo_subset_Icc_self (k4 s hs).1)) (fun s hs => b5 s (Ioo_subset_Icc_self (k4 s hs).2)) hQ.2 k3
    -- a second common event of the two rays in the source
    have k6 : ∀ᶠ s in 𝓝 (-ρ), θ s ∈ Icc (τ - ε / 2) (τ + ε / 2) ∧ s ∈ Icc (-(2 * ρ)) 0 :=
      ((b2.continuousAt (Icc_mem_nhds hi.1 hi.2)).eventually_mem
        (Icc_mem_nhds (by linarith : τ - ε / 2 < τ) (by linarith))).and (Icc_mem_nhds hi.1 hi.2)
    obtain ⟨s, ⟨k7, k8⟩, k9⟩ := ((k6.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := -ρ) (s := Ioi (-ρ)))).exists
    obtain ⟨s', hs', e3⟩ := intermediate_value_Icc (by linarith) a2 (Ioo_subset_Icc_self (k4 _ k7).1)
    have e4 := a6 s' hs'
    rw [e3, k5 k7, ← b4 s k8] at e4
    have e5 := Φ.injective e4
    have e6 : s' = s := congrArg Prod.fst e5
    have e7 : σ s' = L s := congrArg Prod.snd e5
    rw [e6] at e7
    have e8 := h.ray s (hsub s k8) _ (hLm s k8)
    rw [e7, dist_self] at e8
    have := abs_eq_zero.1 e8.symm
    have k9' : -ρ < s := k9
    linarith
  obtain ⟨U', w1, w2, w3, w4⟩ := C'.segments.exists_clock (x := C'.coord q') C'.metric C'.contDiffOn
    (fun _ _ => dist_nonneg)
    (C'.contDiffAt_ray b3 b5 hτ2) (C'.hasDerivAt_ray b3 b5 hτ2) (congrArg C'.coord hQ.2.symm)
    (C'.near₂ _ hσ₁τ _ C'.center_mem) (C'.near _ hσ₁τ).2 (C'.near _ C'.center_mem).2 hne' (t := 0)
    (by rw [C'.symm_coord hσ₁τ, C'.symm_coord C'.center_mem, hdτ, zero_sub])
    (by rw [V0']; exact htr)
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ w : ℝ × E, fderiv ℝ U (0, C.coord q) w =
      κ * (w.1 - C.g (C.coord q) (C.velocity σ 0) w.2) := by
    refine ⟨_, ?_, fun w => (u4 w).trans (by rw [V1])⟩
    rw [V0, hLv, map_neg, hsp]; norm_num
  obtain ⟨κ', hκ1, hκ1'⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ w : ℝ × E', fderiv ℝ U' (0, C'.coord q') w =
      κ * (w.1 - C'.g (C'.coord q') (C'.velocity σ' 0) w.2) := by
    refine ⟨_, ?_, fun w => (w4 w).trans (by rw [V1', hv'])⟩
    rw [V0']; exact inv_ne_zero (sub_ne_zero.2 htr.symm)
  refine ⟨U, U', θ, κ, κ', hκ, hκ1, u1, w1, ContinuousLinearMap.ext hκ', ContinuousLinearMap.ext hκ1',
    ⟨Icc (-(2 * ρ)) 0, by rw [u2]; exact Icc_mem_nhds hi.1 hi.2, b1.monotoneOn, b2⟩, ?_⟩
  have hU : Tendsto U (𝓝 (0, C.coord q)) (𝓝 (-ρ)) := by have := u1.continuousAt.tendsto; rwa [u2] at this
  have hθ : Tendsto (fun z => θ (U z)) (𝓝 (0, C.coord q)) (𝓝 τ) :=
    (b2.continuousAt (Icc_mem_nhds hi.1 hi.2)).tendsto.comp hU
  have hΨ := (continuousAt_inCharts (E' := E') C hΦ).tendsto
  rw [inCharts_center C hΦ] at hΨ
  have c1 := (tendsto_id.prodMk_nhds hU).eventually u3
  have c2 := (hΨ.prodMk_nhds hθ).eventually w3
  have c3 : ∀ᶠ z in 𝓝 (0, C.coord q), (Φ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2 ∈ ball q' C'.r := by
    have k1 := (Φ.continuous.continuousAt.comp (continuousAt_symm C)).snd
    refine k1.eventually_mem (isOpen_ball.mem_nhds ?_)
    simp only [Function.comp_apply, C.symm_coord C.center_mem, hΦ]
    exact C'.center_mem
  filter_upwards [c1, c2, c3, hU.eventually_mem (Icc_mem_nhds hi.1 hi.2)] with z d1 d2 d3 d4
  refine d2.1 ?_
  have d5 := d1.2 rfl
  simp only [id_eq] at d5
  rw [C.symm_coord (hLb _ d4)] at d5
  have d6 : Null (U z, L (U z)) (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2) := d5.symm
  have d7 := (Φ.null _ _).2 d6
  rw [b4 _ d4] at d7
  have d8 := b5 (θ (U z)) ⟨b1.monotoneOn ⟨le_rfl, by linarith⟩ d4 d4.1, b1.monotoneOn d4 ⟨by linarith, le_rfl⟩ d4.2⟩
  simp only [inCharts]
  rw [C'.symm_coord d8]
  exact d7.symm.trans (congrArg _ (C'.symm_coord d3).symm)

/-- An isomorphism of the orders is twice continuously differentiable in charts. -/
theorem contDiffAt_inCharts (C : RayChart E q) (C' : RayChart E' q') (h2 : 2 ≤ finrank ℝ E)
    (hdim : finrank ℝ E' = finrank ℝ E) (hΦ : Φ (0, q) = (0, q')) :
    ContDiffAt ℝ 2 (inCharts E E' Φ q q') (0, C.coord q) := by
  -- a common length for the rays
  have reg : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y]
      [ChartedSpace E' Y] {q : X} {q' : Y} (C : RayChart E q) (C' : RayChart E' q') (Φ : OrderMap X Y),
      Φ (0, q) = (0, q') → ∃ r > 0, (∀ s ∈ Icc (-r) r, ∀ x, dist x q ≤ r → (Φ (s, x)).2 ∈ ball q' C'.r) ∧
        ∀ v, C.g (C.coord q) v v = 1 → Through C (C.ray r v) r ∧ C.velocity (C.ray r v) 0 = v ∧
          (C.coord q, r • v) ∈ C.e.source := by
    intro E E' _ _ _ _ _ _ X Y _ _ _ _ q q' C C' Φ hΦ
    obtain ⟨r₀, h0, h1⟩ := C.exists_ray
    have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), q), (Φ p).2 ∈ ball q' C'.r :=
      (continuous_snd.comp Φ.continuous).continuousAt.eventually_mem
        (isOpen_ball.mem_nhds (by simp only [Function.comp_apply, hΦ]; exact C'.center_mem))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min r₀ (ε / 2), lt_min h0 (by linarith), fun s hs x hx => h3 ?_, fun v hv => ?_⟩
    · rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ((abs_le.2 hs).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
        (hx.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
    · obtain ⟨k1, k2, k3, k4, k5⟩ := h1 (min r₀ (ε / 2)) (lt_min h0 (by linarith)) (min_le_left _ _) v hv
      exact ⟨⟨lt_min h0 (by linarith), k1, k2, k3⟩, k4, k5⟩
  -- the map of the directions
  have dir : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y]
      [ChartedSpace E' Y] {q : X} {q' : Y} (C : RayChart E q) (C' : RayChart E' q') (Φ : OrderMap X Y),
      Φ (0, q) = (0, q') → ∃ (r : ℝ) (f : UnitVector (C.g (C.coord q)) → UnitVector (C'.g (C'.coord q'))), 0 < r ∧
        (∀ s ∈ Icc (-r) r, ∀ x, dist x q ≤ r → (Φ (s, x)).2 ∈ ball q' C'.r) ∧ Continuous f ∧
        ∀ v, ∃ σ' a, Through C (C.ray r v.1) r ∧ Through C' σ' a ∧ Sends Φ (C.ray r v.1) σ' ∧
          C.velocity (C.ray r v.1) 0 = v.1 ∧ C'.velocity σ' 0 = (f v).1 := by
    intro E E' _ _ _ _ _ _ X Y _ _ _ _ q q' C C' Φ hΦ
    obtain ⟨r, hr, h1, h2⟩ := reg C C' Φ hΦ
    have hdq : ∀ v : UnitVector (C.g (C.coord q)), ∀ s ∈ Icc (-r) r, dist (C.ray r v.1 s) q ≤ r := fun v s hs => by
      have k := (h2 v.1 v.2).1
      have k1 := k.ray s hs 0 ⟨by linarith, hr.le⟩
      rw [k.zero, zero_sub, abs_neg] at k1
      exact k1.trans_le (abs_le.2 hs)
    choose θ σ' b1 b2 b3 b4 b5 b6 b7 b8 using fun v : UnitVector (C.g (C.coord q)) =>
      (h2 v.1 v.2).1.exists_image (C' := C') hΦ fun s hs => h1 s hs _ (hdq v s hs)
    have hm : -(r / 2) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    have hm0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    have hm1 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
    have hm2 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
    have h01 : ∀ v, (0 : ℝ) ∈ Ioo (θ v (-r)) (θ v r) := fun v => by
      constructor
      · rw [← b3 v]; exact b1 v hm1 hm0 (by linarith)
      · rw [← b3 v]; exact b1 v hm0 hm2 hr
    have hτ : ∀ v, θ v (-(r / 2)) ∈ Ioo (θ v (-r)) (θ v r) := fun v =>
      ⟨b1 v hm1 hm (by linarith), b1 v hm hm2 (by linarith)⟩
    have hτ0 : ∀ v, θ v (-(r / 2)) < 0 := fun v => by rw [← b3 v]; exact b1 v hm hm0 (by linarith)
    have hσ0 : ∀ v, σ' v 0 = q' := fun v => (b7 v).choose_spec.zero
    have hspeed : ∀ v, C'.g (C'.coord q') (C'.velocity (σ' v) 0) (C'.velocity (σ' v) 0) = 1 := fun v => by
      have := C'.speed_ray (b4 v) (b5 v) (h01 v)
      rwa [hσ0 v] at this
    refine ⟨r, fun v => ⟨C'.velocity (σ' v) 0, hspeed v⟩, hr, h1, ?_, fun v =>
      ⟨σ' v, _, (h2 v.1 v.2).1, (b7 v).choose_spec, b8 v, (h2 v.1 v.2).2.1, rfl⟩⟩
    refine Continuous.subtype_mk ?_ _
    -- the velocity is that of the segment from an earlier event
    have hx : ∀ v, σ' v (θ v (-(r / 2))) = (Φ (-(r / 2), C.ray r v.1 (-(r / 2)))).2 := fun v => by rw [b6 v _ hm]
    have hvel : ∀ v : UnitVector (C.g (C.coord q)), Segments.lastVelocity
        (fun a b => dist ((extChartAt 𝓘(ℝ, E') q').symm a) ((extChartAt 𝓘(ℝ, E') q').symm b)) C'.S C'.e
        (C'.coord (Φ (-(r / 2), C.ray r v.1 (-(r / 2)))).2, C'.coord q') = C'.velocity (σ' v) 0 := fun v => by
      have := (C'.velocity_ends (b4 v) (b5 v) (hτ v) (h01 v) (hτ0 v)).2
      rwa [hσ0 v, hx v] at this
    refine Continuous.congr ?_ hvel
    have c1 : Continuous fun v : UnitVector (C.g (C.coord q)) => C.coord (C.ray r v.1 (-(r / 2))) :=
      continuousOn_iff_continuous_domRestrict.1 (C.continuousOn_ray (T := {v | C.g (C.coord q) v v = 1})
        (fun v hv => ⟨(h2 v hv).2.2, (h2 v hv).1.mem⟩) hr hm)
    have c2 : Continuous fun v : UnitVector (C.g (C.coord q)) => C.ray r v.1 (-(r / 2)) := by
      have k1 : ContinuousOn (extChartAt 𝓘(ℝ, E) q).symm (extChartAt 𝓘(ℝ, E) q).target := continuousOn_extChartAt_symm q
      have k2 := k1.comp_continuous c1 fun v =>
        C.subset (C.near _ ((h2 v.1 v.2).1.mem _ hm)).2
      exact k2.congr fun v => C.symm_coord ((h2 v.1 v.2).1.mem _ hm)
    have hin : ∀ v : UnitVector (C.g (C.coord q)), (Φ (-(r / 2), C.ray r v.1 (-(r / 2)))).2 ∈ ball q' C'.r := fun v =>
      h1 _ hm _ (hdq v _ hm)
    have c3 : Continuous fun v : UnitVector (C.g (C.coord q)) => (Φ (-(r / 2), C.ray r v.1 (-(r / 2)))).2 :=
      continuous_snd.comp (Φ.continuous.comp (continuous_const.prodMk c2))
    have c4 := C'.continuousOn_coord.comp_continuous c3 hin
    have c5 : Continuous fun v : UnitVector (C.g (C.coord q)) =>
        C'.S (C'.e.symm (C'.coord (Φ (-(r / 2), C.ray r v.1 (-(r / 2)))).2, C'.coord q')) := by
      have k1 : ContinuousOn (fun z => C'.S (C'.e.symm z)) C'.e.target :=
        C'.segments.contDiffOn_velocity.continuousOn.comp C'.e.continuousOn_symm fun z hz => C'.e.map_target hz
      exact k1.comp_continuous (c4.prodMk continuous_const) fun v => C'.near₂ _ (hin v) _ C'.center_mem
    refine Continuous.smul (Continuous.div₀ continuous_const ?_ fun v => ?_)
      ((ContinuousMap.evalCLM ℝ (last : Times)).continuous.comp c5)
    · refine (c3.dist (continuous_const (y := q'))).congr fun v => ?_
      simp only [C'.symm_coord (hin v), C'.symm_coord C'.center_mem]
    · simp only [C'.symm_coord (hin v), C'.symm_coord C'.center_mem]
      rw [← hx v]
      have := b4 v _ (Ioo_subset_Icc_self (hτ v)) _ (Ioo_subset_Icc_self (h01 v))
      rw [hσ0 v] at this
      rw [this, zero_sub, abs_neg]
      exact (abs_pos.2 (hτ0 v).ne).ne'
  obtain ⟨r, f, hr, hreg, hf, hfs⟩ := dir C C' Φ hΦ
  have hΦ' : Φ.symm (0, q') = (0, q) := by rw [← hΦ, Φ.symm_apply_apply]
  obtain ⟨r', f', -, -, hf', hfs'⟩ := dir C' C Φ.symm hΦ'
  have hinv : ∀ v, f' (f v) = v := fun v => Subtype.ext <| by
    obtain ⟨σ', a, t1, t2, s1, v1, v2⟩ := hfs v
    obtain ⟨σ, b, t3, t4, s2, v3, v4⟩ := hfs' (f v)
    rw [← v4, ← v1]
    exact s2.velocity_eq hΦ' s1.symm t3 t2 t4 (v3.trans v2.symm)
  have hinv' : ∀ v, f (f' v) = v := fun v => Subtype.ext <| by
    obtain ⟨σ', a, t1, t2, s1, v1, v2⟩ := hfs' v
    obtain ⟨σ, b, t3, t4, s2, v3, v4⟩ := hfs (f' v)
    rw [← v4, ← v1]
    exact s2.velocity_eq hΦ s1.symm t3 t2 t4 (v3.trans v2.symm)
  let F : UnitVector (C.g (C.coord q)) ≃ₜ UnitVector (C'.g (C'.coord q')) := ⟨⟨f, f', hinv, hinv'⟩, hf, hf'⟩
  have g1 := generic_covector C.symm_center (fun v hv => C.form_pos (C.near q C.center_mem).2 hv) h2
  have g2 := generic_covector C'.symm_center (fun v hv => C'.form_pos (C'.near q' C'.center_mem).2 hv)
    (by rw [hdim]; exact h2)
  have g3 : Generic fun v : UnitVector (C.g (C.coord q)) => covector (C'.g (C'.coord q')) (f v).1 := fun p hp =>
    ⟨(g2 p hp).1.preimage hf, (g2 p hp).2.preimage F.isOpenMap⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (UnitVector (C.g (C.coord q))) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨c, -, hc⟩ := exists_unit (fun v hv => C.form_pos (C.near q C.center_mem).2 hv) hv
    exact ⟨⟨_, hc⟩⟩
  have hfin : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      finrank ℝ (ℝ × F →L[ℝ] ℝ) = finrank ℝ F + 1 := fun F _ _ _ => by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × F) (F' := ℝ)).finrank_eq]
    refine (Subspace.dual_finrank_eq (K := ℝ) (V := ℝ × F)).trans ?_
    rw [Module.finrank_prod, Module.finrank_self, add_comm]
  obtain ⟨v, hv⟩ := exists_general_position g1 g3 (hfin E) ((hfin E').trans (by rw [hdim])) (finrank ℝ E + 1 + 1)
  choose σ' a t1 t2 s1 v1 v2 using hfs
  choose U U' θ κ κ' k0 k0' k1 k2 k3 k4 k5 k6 using fun i => exists_clocks hΦ (t1 (v i)) hreg (s1 (v i))
  have hc := inCharts_center (E' := E') C hΦ
  refine contDiffAt_of_clocks (n := finrank ℝ E + 1) (by omega) (by simp [add_comm]) (by simp [add_comm, hdim])
    k1 (by rw [hc]; exact k2) (fun s hs => ?_) (fun s hs => ?_) (continuousAt_inCharts C hΦ) k5 k6
  · have := (hv s hs).1
    simp only [k3, v1]
    exact LinearIndependent.units_smul this fun i => Units.mk0 _ (k0 i)
  · have := (hv s hs).2
    simp only [hc]
    change LinearIndepOn ℝ (fun i => fderiv ℝ (U' i) (0, C'.coord q')) _
    simp only [k4, v2]
    exact LinearIndependent.units_smul this fun i => Units.mk0 _ (k0' i)

end PhysicalMemory
