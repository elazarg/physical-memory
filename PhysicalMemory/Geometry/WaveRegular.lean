module

public import PhysicalMemory.Geometry.WaveClock

/-!
# The map to the plane wave is twice differentiable

A null line of the plane wave on which only `u` changes comes from a light ray in the spacetime. So the clocks on these
lines are clocks on rays, up to a change of time. As in `Regular.lean`, clocks in general position give the regularity
of the map and of its inverse.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type} [MetricSpace X]
  [ChartedSpace E X] {q : X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace RayChart

/-- The velocity at `y` of the ray from `x` to `y`. -/
noncomputable def arrival (C : RayChart E q) (x y : X) : E := Segments.lastVelocity
  (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e (C.coord x, C.coord y)

/-- An event in the chart. -/
noncomputable def event (C : RayChart E q) (a : ℝ × X) : ℝ × E := (a.1, C.coord a.2)

/-- The size of a ball in which the points lie on rays that continue on both sides. -/
def IsShort (C : RayChart E q) (r₁ : ℝ) : Prop := 0 < r₁ ∧ r₁ ≤ C.r ∧ ∀ x ∈ ball q r₁, ∀ y ∈ ball q r₁, x ≠ y →
  ∃ σ : ℝ → X, IsRay σ (-(2 * r₁)) (dist x y + 2 * r₁) ∧
    (∀ s ∈ Icc (-(2 * r₁)) (dist x y + 2 * r₁), σ s ∈ ball q C.r) ∧ σ 0 = x ∧ σ (dist x y) = y ∧ dist x y < 2 * r₁

omit [FiniteDimensional ℝ E] in
theorem velocity_sub_const (C : RayChart E q) (σ : ℝ → X) (a t : ℝ) :
    C.velocity (fun s => σ (s - a)) t = C.velocity σ (t - a) := deriv_comp_sub_const (fun s => C.coord (σ s)) a t

omit [FiniteDimensional ℝ E] in
theorem velocity_const_add (C : RayChart E q) (σ : ℝ → X) (a t : ℝ) :
    C.velocity (fun s => σ (a + s)) t = C.velocity σ (a + t) := deriv_comp_const_add (fun s => C.coord (σ s)) a t

omit [FiniteDimensional ℝ E] in
theorem continuousAt_arrival (C : RayChart E q) {x y : X} (hx : x ∈ ball q C.r) (hy : y ∈ ball q C.r) (hxy : x ≠ y) :
    ContinuousAt (fun x => C.arrival x y) x := by
  have hcx : ContinuousAt C.coord x := C.continuousOn_coord.continuousAt (isOpen_ball.mem_nhds hx)
  have k1 : ContinuousAt (fun z => C.S (C.e.symm z)) (C.coord x, C.coord y) := by
    have : ContinuousOn (fun z => C.S (C.e.symm z)) C.e.target :=
      C.segments.contDiffOn_velocity.continuousOn.comp C.e.continuousOn_symm fun z hz => C.e.map_target hz
    exact this.continuousAt (C.e.open_target.mem_nhds (C.near₂ _ hx _ hy))
  have k2 : ContinuousAt (fun x => C.S (C.e.symm (C.coord x, C.coord y))) x :=
    ContinuousAt.comp (g := fun z => C.S (C.e.symm z)) (f := fun x => (C.coord x, C.coord y)) k1
      (hcx.prodMk continuousAt_const)
  have k3 : ContinuousAt (fun x => dist x y) x := continuousAt_id.dist continuousAt_const
  have k4 : ContinuousAt (fun x' => (2 / dist x' y) • C.S (C.e.symm (C.coord x', C.coord y)) last) x :=
    (continuousAt_const.div₀ k3 (dist_pos.2 hxy).ne').smul
      ((ContinuousMap.evalCLM ℝ (last : Times)).continuous.continuousAt.comp k2)
  refine k4.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with x' hx'
  simp only [arrival, Segments.lastVelocity, C.symm_coord hx', C.symm_coord hy]

/-- The ray that ends at `y` with the time zero. -/
theorem IsShort.exists_ray {C : RayChart E q} {r₁ : ℝ} (h : C.IsShort r₁) {x y : X} (hx : x ∈ ball q r₁)
    (hy : y ∈ ball q r₁) (hxy : x ≠ y) : ∃ σ : ℝ → X, IsRay σ (0 - 2 * r₁) (0 + 2 * r₁) ∧
      (∀ s ∈ Icc (0 - 2 * r₁) (0 + 2 * r₁), σ s ∈ ball q C.r) ∧ σ 0 = y ∧ σ (-dist x y) = x ∧ dist x y < 2 * r₁ ∧
      C.velocity σ 0 = C.arrival x y := by
  obtain ⟨ρ, e1, e2, e3, e4, e5⟩ := h.2.2 x hx y hy hxy
  have hD0 := dist_pos.2 hxy
  have hr₁ := h.1
  have hs : ∀ s ∈ Icc (0 - 2 * r₁) (0 + 2 * r₁), dist x y + s ∈ Icc (-(2 * r₁)) (dist x y + 2 * r₁) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨-, V1⟩ := C.velocity_ends e1 e2 (s := 0) (t := dist x y) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ hD0
  rw [e3, e4] at V1
  refine ⟨fun s => ρ (dist x y + s), fun s h1 t h2 => (e1 _ (hs s h1) _ (hs t h2)).trans (congrArg _ (by ring)),
    fun s h1 => e2 _ (hs s h1), by simp only [add_zero, e4], by simp only [add_neg_cancel, e3], e5, ?_⟩
  rw [C.velocity_const_add, add_zero, ← V1, arrival]

end RayChart

/-- The inverse of an increasing function. -/
theorem exists_inverse {θ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hθ : StrictMonoOn θ (Icc a b))
    (hc : ContinuousOn θ (Icc a b)) :
    ∃ ϑ : ℝ → ℝ, MonotoneOn ϑ (Ioo (θ a) (θ b)) ∧ ContinuousOn ϑ (Ioo (θ a) (θ b)) ∧ ∀ s ∈ Icc a b, ϑ (θ s) = s := by
  have himg : θ '' Ioo a b = Ioo (θ a) (θ b) := hc.image_Ioo_of_strictMonoOn hab.le hθ
  let ϑ := Function.invFunOn θ (Icc a b)
  have h1 : ∀ s ∈ Icc a b, ϑ (θ s) = s := fun s hs => hθ.injOn.leftInvOn_invFunOn hs
  have h2 : StrictMonoOn ϑ (Ioo (θ a) (θ b)) := by
    rw [← himg]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [h1 s (Ioo_subset_Icc_self hs), h1 t (Ioo_subset_Icc_self ht)]
    exact (hθ.lt_iff_lt (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)).1 hst
  refine ⟨ϑ, h2.monotoneOn, fun u hu => ContinuousAt.continuousWithinAt ?_, h1⟩
  refine h2.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hu) ?_
  have h3 : ϑ '' Ioo (θ a) (θ b) = Ioo a b := by
    rw [← himg, image_image]
    exact (image_congr fun s hs => h1 s (Ioo_subset_Icc_self hs)).trans (image_id' _)
  rw [h3]
  rw [← himg] at hu
  obtain ⟨s, hs, rfl⟩ := hu
  rw [h1 s (Ioo_subset_Icc_self hs)]
  exact isOpen_Ioo.mem_nhds hs

namespace WaveMap

variable [Nonempty X] [FiniteDimensional ℝ F] {m : WaveForm F} {O : Set (ℝ × X)} {Ψ : ℝ × X → ℝ × ℝ × F}
  (h : WaveMap m O Ψ)
  (C : RayChart E q) {r₁ : ℝ} (hC : C.IsShort r₁) (hO : ∀ a ∈ O, a.2 ∈ ball q r₁) {a₀ : ℝ × X} (ha₀ : a₀ ∈ O)
include h

omit [Nonempty X] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [ChartedSpace E X] in
/-- There are enough lines whose clocks can be read at the given point. -/
theorem exists_lines (hU : Ψ '' O ∈ 𝓝 (Ψ a₀)) (ha₀ : a₀ ∈ O) : ∃ v₁ ∈ m.dom, v₁ < (Ψ a₀).2.1 ∧ ∃ A : Set F, IsOpen A ∧
    A.Nonempty ∧ ∀ ζ ∈ A, (m.clock v₁ ζ (Ψ a₀), v₁, ζ) ∈ Ψ '' O := by
  set P := Ψ a₀
  have hP : P.2.1 ∈ m.dom := h.mem _ ha₀
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : ∀ᶠ v in 𝓝 P.2.1, -(ε / 2 * |v - P.2.1|) ≤ m.form v P.2.1 (P.2.2, P.2.2) (P.2.2, P.2.2) := by
    have k : Tendsto (fun v : ℝ => ((v, P.2.1), (P.2.2, P.2.2))) (𝓝 P.2.1) (𝓝 ((P.2.1, P.2.1), (P.2.2, P.2.2))) :=
      (by fun_prop : Continuous _).tendsto _
    exact k.eventually (m.flat _ hP P.2.2 (ε / 2) (by positivity))
  have h2 : ∀ᶠ v in 𝓝 P.2.1, m.form v P.2.1 (P.2.2, P.2.2) (P.2.2, P.2.2) ≤ ε / 2 * |v - P.2.1| := by
    have k : Tendsto (fun v : ℝ => (v, P.2.1)) (𝓝 P.2.1) (𝓝 (P.2.1, P.2.1)) := (by fun_prop : Continuous _).tendsto _
    exact k.eventually (m.flat_diag _ hP P.2.2 (ε / 2) (by positivity))
  have h3 : ∀ᶠ v in 𝓝[<] P.2.1, v < P.2.1 := self_mem_nhdsWithin
  obtain ⟨v₁, k1, k2, k3, k4, k5⟩ := (h3.and ((h1.and (h2.and ((m.isOpen_dom.eventually_mem hP).and
    (Metric.ball_mem_nhds P.2.1 hε)))).filter_mono nhdsWithin_le_nhds)).exists
  have hv := sub_pos.2 k1
  rw [abs_sub_comm, abs_of_pos hv] at k2 k3
  have hc0 : |m.cost v₁ P.2.1 P.2.2 P.2.2| < ε := by
    rw [WaveForm.cost, abs_div, abs_of_pos hv, div_lt_iff₀ hv, abs_lt]
    constructor <;> nlinarith [mul_pos hε hv]
  have hc : Continuous fun ζ => m.cost v₁ P.2.1 ζ P.2.2 := by unfold WaveForm.cost; fun_prop
  refine ⟨v₁, k4, k1, ball P.2.2 ε ∩ {ζ | |m.cost v₁ P.2.1 ζ P.2.2| < ε},
    isOpen_ball.inter (isOpen_lt hc.abs continuous_const), ⟨P.2.2, mem_ball_self hε, hc0⟩, fun ζ hζ => hU ?_⟩
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
  refine max_lt ?_ (max_lt k5 hζ.1)
  have : m.clock v₁ ζ P - P.1 = -m.cost v₁ P.2.1 ζ P.2.2 := by rw [WaveForm.clock]; ring
  rw [Real.dist_eq, this, abs_neg]
  exact hζ.2

/-- The start of light on one of the lines. -/
theorem line_spec (hd : finrank ℝ E = finrank ℝ F + 1) (ha₀ : a₀ ∈ O) {v₁ : ℝ} (hv : v₁ < (Ψ a₀).2.1) {ζ : F}
    (hζ : (m.clock v₁ ζ (Ψ a₀), v₁, ζ) ∈ Ψ '' O) : ∃ b ∈ O, waveInv O Ψ (m.clock v₁ ζ (Ψ a₀), v₁, ζ) = b ∧
      Ψ b = (m.clock v₁ ζ (Ψ a₀), v₁, ζ) ∧ dist b.2 a₀.2 = a₀.1 - b.1 ∧ b.2 ≠ a₀.2 := by
  obtain ⟨h1, h2⟩ := waveInv_spec hζ
  set b := waveInv O Ψ (m.clock v₁ ζ (Ψ a₀), v₁, ζ)
  have h3 : Null b a₀ := (h.null hd h1 ha₀).2 (by rw [h2]; exact (WaveForm.light_iff_clock hv).2 rfl)
  refine ⟨b, h1, rfl, h2, h3, fun k => ?_⟩
  unfold Null at h3
  rw [k, dist_self] at h3
  have h4 : b = a₀ := Prod.ext (by linarith) k
  rw [h4] at h2
  rw [h2] at hv
  exact lt_irrefl _ hv

include hC hO

/-- One clock. -/
theorem exists_clock (hd : finrank ℝ E = finrank ℝ F + 1) (ha₀ : a₀ ∈ O) {v₁ : ℝ} (hv : v₁ < (Ψ a₀).2.1)
    (hv₁ : v₁ ∈ m.dom) {ζ : F} (hζ : (m.clock v₁ ζ (Ψ a₀), v₁, ζ) ∈ Ψ '' O) :
    ∃ (U : ℝ × E → ℝ) (θ : ℝ → ℝ) (κ a b : ℝ), κ ≠ 0 ∧ ContDiffAt ℝ 2 U (C.event a₀) ∧
      fderiv ℝ U (C.event a₀) = κ • covector (C.g (C.coord a₀.2))
        (C.arrival (waveInv O Ψ (m.clock v₁ ζ (Ψ a₀), v₁, ζ)).2 a₀.2) ∧
      StrictMonoOn θ (Icc a b) ∧ ContinuousOn θ (Icc a b) ∧ m.clock v₁ ζ (Ψ a₀) ∈ Ioo a b ∧
      ∀ᶠ P in 𝓝 (Ψ a₀), U (C.event (waveInv O Ψ P)) = θ (m.clock v₁ ζ P) := by
  obtain ⟨b, hbO, hb, hΨb, hdist, hne⟩ := h.line_spec hd ha₀ hv hζ
  rw [hb]
  set r := m.clock v₁ ζ (Ψ a₀)
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  have himgO : Ψ '' O ∈ 𝓝 (Ψ b) := h.image_mem_nhds hd hbO (h.isOpen.mem_nhds hbO)
  -- the line, and its preimage
  let Q (s : ℝ) : ℝ × ℝ × F := (s, v₁, ζ)
  have hQ : Continuous Q := by fun_prop
  have hQr : Q r = Ψ b := hΨb.symm
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (hQ.continuousAt.eventually_mem (by rw [hQr]; exact himgO))
  have hmem : ∀ s ∈ Icc (r - η / 2) (r + η / 2), Q s ∈ Ψ '' O := fun s hs => hη' (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  let c (s : ℝ) : ℝ × X := waveInv O Ψ (Q s)
  have hcO : ∀ s ∈ Icc (r - η / 2) (r + η / 2), c s ∈ O ∧ Ψ (c s) = Q s := fun s hs => waveInv_spec (hmem s hs)
  have hinv : ∀ P ∈ Ψ '' O, ContinuousAt (waveInv O Ψ) P := by
    rintro _ ⟨a, ha, rfl⟩; exact h.continuousAt_symm hd ha
  have hcc : ContinuousOn c (Icc (r - η / 2) (r + η / 2)) := fun s hs =>
    (ContinuousAt.comp (g := waveInv O Ψ) (f := Q) (hinv _ (hmem s hs)) hQ.continuousAt).continuousWithinAt
  have hci : InjOn c (Icc (r - η / 2) (r + η / 2)) := fun s hs t ht e => by
    have := (hcO s hs).2.symm.trans ((congrArg Ψ e).trans (hcO t ht).2)
    exact congrArg Prod.fst this
  have hcr : c r = b := hb
  obtain ⟨σ, hθ, hσ, hσc⟩ := exists_ray_of_null (by linarith) hcc hci fun s hs t ht hst =>
    (h.null hd (hcO s hs).1 (hcO t ht).1).2 (by
      rw [(hcO s hs).2, (hcO t ht).2]
      exact ⟨WaveForm.le_of_line hv₁ rfl hst, fun k => lt_irrefl _ k.1⟩)
  have hθc : ContinuousOn (fun s => (c s).1) (Icc (r - η / 2) (r + η / 2)) := continuous_fst.comp_continuousOn hcc
  have hrm : r ∈ Ioo (r - η / 2) (r + η / 2) := ⟨by linarith, by linarith⟩
  have hrI := Ioo_subset_Icc_self hrm
  have hlo : r - η / 2 ∈ Icc (r - η / 2) (r + η / 2) := ⟨le_rfl, by linarith⟩
  have hhi : r + η / 2 ∈ Icc (r - η / 2) (r + η / 2) := ⟨by linarith, le_rfl⟩
  have hσm : ∀ u ∈ Icc (c (r - η / 2)).1 (c (r + η / 2)).1, σ u ∈ ball q C.r := fun u hu => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by linarith) hθc hu
    rw [hσc s hs]
    exact hbig _ (hcO s hs).1
  have hτ : b.1 ∈ Ioo (c (r - η / 2)).1 (c (r + η / 2)).1 := by
    rw [← hcr]; exact ⟨hθ hlo hrI hrm.1, hθ hrI hhi hrm.2⟩
  have hστ : σ b.1 = b.2 := by have := hσc r hrI; rwa [hcr] at this
  -- the ray to the given event
  obtain ⟨ρ, e1, e2, e3, e4, e5⟩ := hC.2.2 b.2 (hO b hbO) a₀.2 (hO a₀ ha₀) hne
  have hD0 := dist_pos.2 hne
  have hr₁ := hC.1
  have m0 : (0 : ℝ) ∈ Ioo (-(2 * r₁)) (dist b.2 a₀.2 + 2 * r₁) := ⟨by linarith, by linarith⟩
  have mD : dist b.2 a₀.2 ∈ Ioo (-(2 * r₁)) (dist b.2 a₀.2 + 2 * r₁) := ⟨by linarith, by linarith⟩
  obtain ⟨V0, V1⟩ := C.velocity_ends e1 e2 m0 mD hD0
  rw [e3, e4] at V0 V1
  have htr : C.g (C.coord b.2) (C.velocity ρ 0) (C.velocity σ b.1) ≠ 1 := fun k => by
    have k1 := C.speed_ray e1 e2 m0
    have k2 := C.speed_ray hσ hσm hτ
    rw [e3] at k1
    rw [hστ] at k2
    have k3 := C.eq_of_apply_eq_one (C.near _ (hbig b hbO)).2 k1 k2 k
    -- the rays agree close to `b`
    have hopen : ∀ᶠ s in 𝓝 b.1, s ∈ Ioo (c (r - η / 2)).1 (c (r + η / 2)).1 ∧
        s - b.1 ∈ Ioo (-(2 * r₁)) (dist b.2 a₀.2) :=
      (isOpen_Ioo.eventually_mem hτ).and ((by fun_prop : Continuous fun s : ℝ => s - b.1).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (by rw [sub_self]; exact ⟨by linarith, hD0⟩)))
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hopen
    have k4 : ∀ s ∈ Icc (b.1 - ε / 2) (b.1 + ε / 2), _ := fun s hs => hε' (y := s) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    have l1 := k4 (b.1 - ε / 2) ⟨le_rfl, by linarith⟩
    have l2 := k4 (b.1 + ε / 2) ⟨by linarith, le_rfl⟩
    have k5 := C.eq_of_velocity_eq (σ := fun s => ρ (s - b.1)) (σ₁ := σ) (τ := b.1) (r := ε / 2)
      (fun s hs t ht => (e1 _ ⟨by linarith [hs.1, l1.2.1], by linarith [hs.2, l2.2.2]⟩ _
        ⟨by linarith [ht.1, l1.2.1], by linarith [ht.2, l2.2.2]⟩).trans (congrArg _ (by ring)))
      (hσ.mono l1.1.1.le l2.1.2.le)
      (fun s hs => e2 _ ⟨by linarith [hs.1, l1.2.1], by linarith [hs.2, l2.2.2]⟩)
      (fun s hs => hσm s (Ioo_subset_Icc_self (k4 s hs).1)) (by simp only [sub_self, e3, hστ])
      (by rw [C.velocity_sub_const, sub_self, k3])
    -- a later point of the line from which light arrives
    have k6 : ∀ᶠ s in 𝓝[>] r, (c s).1 ∈ Icc (b.1 - ε / 2) (b.1 + ε / 2) ∧ s ∈ Icc (r - η / 2) (r + η / 2) := by
      have := (hθc.continuousAt (Icc_mem_nhds hrm.1 hrm.2)).eventually_mem (s := Icc (b.1 - ε / 2) (b.1 + ε / 2))
        (by rw [hcr]; exact Icc_mem_nhds (by linarith) (by linarith))
      exact (this.and (Icc_mem_nhds hrm.1 hrm.2)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, ⟨k7, k8⟩, k9⟩ := (k6.and self_mem_nhdsWithin).exists
    have k9 : r < s := k9
    have k10 := k5 k7
    simp only at k10
    rw [hσc s k8] at k10
    have k11 := (k4 _ k7).2
    have k12 : Null (c s) a₀ := by
      unfold Null
      rw [← k10]
      nth_rewrite 1 [← e4]
      rw [e1 _ ⟨k11.1.le, by linarith [k11.2]⟩ _ (Ioo_subset_Icc_self mD), abs_of_pos (by linarith [k11.2])]
      linarith
    have k13 := (h.null hd (hcO s k8).1 ha₀).1 k12
    rw [(hcO s k8).2] at k13
    exact k9.ne ((WaveForm.light_iff_clock hv).1 k13)
  have hcoord : C.coord b.2 ≠ C.coord a₀.2 := fun k => hne (C.coord_inj (hbig b hbO) (hbig a₀ ha₀) k)
  obtain ⟨U, w1, w2, w3, w4⟩ := C.segments.exists_clock (x := C.coord a₀.2) C.metric C.contDiffOn
    (fun _ _ => dist_nonneg) (C.contDiffAt_ray hσ hσm hτ) (C.hasDerivAt_ray hσ hσm hτ) (congrArg C.coord hστ)
    (C.near₂ _ (hbig b hbO) _ (hbig a₀ ha₀)) (C.near _ (hbig b hbO)).2 (C.near _ (hbig a₀ ha₀)).2 hcoord (t := a₀.1)
    (by rw [C.symm_coord (hbig b hbO), C.symm_coord (hbig a₀ ha₀), hdist])
    (by rw [V0]; exact htr)
  refine ⟨U, fun s => (c s).1, _, r - η / 2, r + η / 2, ?_, w1, ContinuousLinearMap.ext w4, hθ, hθc, hrm, ?_⟩
  · rw [V0]; exact inv_ne_zero (sub_ne_zero.2 htr.symm)
  -- the clocks agree
  have hclock : ContinuousAt (m.clock v₁ ζ) (Ψ a₀) :=
    (WaveForm.contDiffAt_clock h.contDiffOn hv₁ (h.mem _ ha₀) hv ζ).continuousAt
  have hG := h.continuousAt_symm hd ha₀
  have hGa := h.symm_apply ha₀
  have hev : ContinuousAt (fun P => C.event (waveInv O Ψ P)) (Ψ a₀) := by
    refine hG.fst.prodMk (ContinuousAt.comp (g := C.coord) (f := fun P => (waveInv O Ψ P).2) ?_ hG.snd)
    rw [hGa]
    exact C.continuousOn_coord.continuousAt (isOpen_ball.mem_nhds (hbig a₀ ha₀))
  have ht : Tendsto (fun P => (C.event (waveInv O Ψ P), (c (m.clock v₁ ζ P)).1)) (𝓝 (Ψ a₀)) (𝓝 (C.event a₀, b.1)) := by
    have k1 := hev.tendsto
    rw [hGa] at k1
    have k2 := (hθc.continuousAt (Icc_mem_nhds hrm.1 hrm.2)).tendsto.comp hclock.tendsto
    rw [hcr] at k2
    exact k1.prodMk_nhds k2
  have hlt : ∀ᶠ P : ℝ × ℝ × F in 𝓝 (Ψ a₀), v₁ < P.2.1 :=
    (by fun_prop : Continuous fun P : ℝ × ℝ × F => P.2.1).continuousAt.eventually_const_lt hv
  filter_upwards [ht.eventually w3, hlt, h.image_mem_nhds hd ha₀ (h.isOpen.mem_nhds ha₀),
    hclock.eventually_mem (Icc_mem_nhds hrm.1 hrm.2)] with P d1 d2 d3 d4
  refine d1.1 ?_
  obtain ⟨d5, d6⟩ := waveInv_spec d3
  have d7 : Null (c (m.clock v₁ ζ P)) (waveInv O Ψ P) := (h.null hd (hcO _ d4).1 d5).2 (by
    rw [(hcO _ d4).2, d6]; exact (WaveForm.light_iff_clock d2).2 rfl)
  simp only [RayChart.event]
  rw [C.symm_coord (hbig _ d5), hσc _ d4, C.symm_coord (hbig _ (hcO _ d4).1)]
  exact d7.symm

/-- The map in the chart and its inverse are twice continuously differentiable. -/
theorem contDiffAt (hd : finrank ℝ E = finrank ℝ F + 1) [Nontrivial F] (ha₀ : a₀ ∈ O) :
    ContDiffAt ℝ 2 (fun P => C.event (waveInv O Ψ P)) (Ψ a₀) ∧
      ContDiffAt ℝ 2 (fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a₀) := by
  have hbig : ∀ a ∈ O, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.2.1 (hO a ha)
  have hx₀ := hbig a₀ ha₀
  have hF : 0 < finrank ℝ F := finrank_pos
  obtain ⟨v₁, hv₁, hv, A, hA, ⟨ζ₀, hζ₀⟩, hAm⟩ := h.exists_lines (h.image_mem_nhds hd ha₀ (h.isOpen.mem_nhds ha₀)) ha₀
  have hR := (C.near _ hx₀).2
  -- the directions of light in the chart
  let b (ζ : F) : ℝ × X := waveInv O Ψ (m.clock v₁ ζ (Ψ a₀), v₁, ζ)
  have hb : ∀ ζ ∈ A, b ζ ∈ O ∧ Ψ (b ζ) = (m.clock v₁ ζ (Ψ a₀), v₁, ζ) ∧ dist (b ζ).2 a₀.2 = a₀.1 - (b ζ).1 ∧
      (b ζ).2 ≠ a₀.2 := fun ζ hζ => by
    obtain ⟨b', k1, k2, k3, k4, k5⟩ := h.line_spec hd ha₀ hv (hAm ζ hζ)
    have k2 : b ζ = b' := k2
    rw [k2]; exact ⟨k1, k3, k4, k5⟩
  have hbc : ContinuousOn b A := fun ζ hζ => by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := waveInv O Ψ) (f := fun ζ => (m.clock v₁ ζ (Ψ a₀), v₁, ζ)) ?_ ?_
    · rw [← (hb ζ hζ).2.1]; exact h.continuousAt_symm hd (hb ζ hζ).1
    · unfold WaveForm.clock WaveForm.cost; fun_prop
  have hVc : ContinuousOn (fun ζ => C.arrival (b ζ).2 a₀.2) A := fun ζ hζ =>
    ContinuousAt.comp_continuousWithinAt (g := fun x => C.arrival x a₀.2) (f := fun ζ => (b ζ).2)
      (C.continuousAt_arrival (hbig _ (hb ζ hζ).1) hx₀ (hb ζ hζ).2.2.2) (hbc ζ hζ).snd
  have hVu : ∀ ζ ∈ A, C.g (C.coord a₀.2) (C.arrival (b ζ).2 a₀.2) (C.arrival (b ζ).2 a₀.2) = 1 := fun ζ hζ => by
    obtain ⟨σ, k1, k2, k3, k4, k5, k6⟩ := hC.exists_ray (hO _ (hb ζ hζ).1) (hO _ ha₀) (hb ζ hζ).2.2.2
    have := C.speed_ray k1 k2 (t := 0) ⟨by linarith [hC.1], by linarith [hC.1]⟩
    rwa [k3, k6] at this
  have hVi : InjOn (fun ζ => C.arrival (b ζ).2 a₀.2) A := by
    have key : ∀ ζ ∈ A, ∀ ζ' ∈ A, C.arrival (b ζ).2 a₀.2 = C.arrival (b ζ').2 a₀.2 →
        dist (b ζ).2 a₀.2 ≤ dist (b ζ').2 a₀.2 → ζ' = ζ := fun ζ hζ ζ' hζ' he hle => by
      obtain ⟨σ, k1, k2, k3, k4, k5, k6⟩ := hC.exists_ray (hO _ (hb ζ hζ).1) (hO _ ha₀) (hb ζ hζ).2.2.2
      obtain ⟨σ', l1, l2, l3, l4, l5, l6⟩ := hC.exists_ray (hO _ (hb ζ' hζ').1) (hO _ ha₀) (hb ζ' hζ').2.2.2
      have hagree := C.eq_of_velocity_eq k1 l1 k2 l2 (k3.trans l3.symm) (k6.trans (he.trans l6.symm))
      have n1 := dist_nonneg (x := (b ζ).2) (y := a₀.2)
      have n2 := dist_nonneg (x := (b ζ').2) (y := a₀.2)
      have hm : -dist (b ζ').2 a₀.2 ∈ Icc (0 - 2 * r₁) (0 + 2 * r₁) := ⟨by linarith, by linarith [hC.1]⟩
      have hm' : -dist (b ζ).2 a₀.2 ∈ Icc (0 - 2 * r₁) (0 + 2 * r₁) := ⟨by linarith, by linarith [hC.1]⟩
      have k7 : Null (b ζ') (b ζ) := by
        have := l1 _ hm _ hm'
        rw [← hagree hm', l4, k4, abs_of_nonneg (by linarith)] at this
        unfold Null
        rw [this]
        linarith [(hb ζ hζ).2.2.1, (hb ζ' hζ').2.2.1]
      have k8 := ((h.null hd (hb ζ' hζ').1 (hb ζ hζ).1).1 k7).1
      rw [(hb ζ' hζ').2.1, (hb ζ hζ).2.1] at k8
      exact congrArg Prod.snd (k8.eq_of_eq hv₁ rfl).1
    intro ζ hζ ζ' hζ' he
    rcases le_total (dist (b ζ).2 a₀.2) (dist (b ζ').2 a₀.2) with k | k
    · exact (key ζ hζ ζ' hζ' he k).symm
    · exact key ζ' hζ' ζ hζ he.symm k
  -- lines in general position on both sides
  have g1 := generic_of_injOn (C.metric.symm _ hR) (fun v hv => C.form_pos hR hv) hd (by omega) hA hVc hVi hVu
  have g2 := WaveForm.generic_clock h.contDiffOn hv₁ (h.mem _ ha₀) hv h.isOrder hA
  have : Nonempty A := ⟨⟨ζ₀, hζ₀⟩⟩
  have hfin : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      finrank ℝ (V →L[ℝ] ℝ) = finrank ℝ V := fun V _ _ _ => by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq (K := ℝ) (V := V)
  have n1 : finrank ℝ (ℝ × E) = finrank ℝ E + 1 := by simp [add_comm]
  have n2 : finrank ℝ (ℝ × ℝ × F) = finrank ℝ E + 1 := by simp [hd]; ring
  obtain ⟨ζ, hζ⟩ := exists_general_position g1 g2 ((hfin _).trans n1) ((hfin _).trans n2) (finrank ℝ E + 1 + 1)
  choose U θ κ a' b' k0 k1 k2 k3 k4 k5 k6 using fun i => h.exists_clock C hC hO hd ha₀ hv hv₁ (hAm _ (ζ i).2)
  have hGa := h.symm_apply ha₀
  have hli1 : ∀ s : Finset (Fin (finrank ℝ E + 1 + 1)), s.card ≤ finrank ℝ E + 1 →
      LinearIndepOn ℝ (fun i => fderiv ℝ (U i) (C.event a₀)) (s : Set _) := fun s hs => by
    have := (hζ s hs).1
    simp only [k2]
    exact LinearIndependent.units_smul this fun i => Units.mk0 _ (k0 i)
  have hli2 : ∀ s : Finset (Fin (finrank ℝ E + 1 + 1)), s.card ≤ finrank ℝ E + 1 →
      LinearIndepOn ℝ (fun i => fderiv ℝ (m.clock v₁ (ζ i)) (Ψ a₀)) (s : Set _) := fun s hs => (hζ s hs).2
  have hcl : ∀ i, ContDiffAt ℝ 2 (m.clock v₁ (ζ i)) (Ψ a₀) := fun i =>
    WaveForm.contDiffAt_clock h.contDiffOn hv₁ (h.mem _ ha₀) hv _
  have hcx : ContinuousAt C.coord a₀.2 := C.continuousOn_coord.continuousAt (isOpen_ball.mem_nhds hx₀)
  have hU0 : ∀ i, U i (C.event a₀) = θ i (m.clock v₁ (ζ i) (Ψ a₀)) := fun i => by
    have := (k6 i).self_of_nhds
    rwa [hGa] at this
  constructor
  · refine contDiffAt_of_clocks (n := finrank ℝ E + 1) (by omega) n2 n1 hcl (by simp only [hGa]; exact k1) hli2
      (by simp only [hGa]; exact hli1) ?_ (fun i => ⟨_, Icc_mem_nhds (k5 i).1 (k5 i).2, (k3 i).monotoneOn, k4 i⟩) k6
    have hG := h.continuousAt_symm hd ha₀
    exact hG.fst.prodMk (ContinuousAt.comp (g := C.coord) (f := fun P => (waveInv O Ψ P).2)
      (by rw [hGa]; exact hcx) hG.snd)
  · choose ϑ t1 t2 t3 using fun i => exists_inverse ((k5 i).1.trans (k5 i).2) (k3 i) (k4 i)
    have hs0 : ((C.event a₀).1, (extChartAt 𝓘(ℝ, E) q).symm (C.event a₀).2) = a₀ :=
      Prod.ext rfl (C.symm_coord hx₀)
    have hsc : ContinuousAt (fun z : ℝ × E => (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := (extChartAt 𝓘(ℝ, E) q).symm) (f := Prod.snd)
        ((continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds (C.subset hR)))
        continuousAt_snd)
    have hΨc : ContinuousAt (fun z : ℝ × E => Ψ (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) (C.event a₀) :=
      ContinuousAt.comp (g := Ψ) (by rw [hs0]; exact h.continuousOn.continuousAt (h.isOpen.mem_nhds ha₀)) hsc
    refine contDiffAt_of_clocks (n := finrank ℝ E + 1) (by omega) n1 n2 k1 (by simp only [hs0]; exact hcl) hli1
      (by simp only [hs0]; exact hli2) hΨc (θ := ϑ) (fun i => ⟨_, ?_, t1 i, t2 i⟩) fun i => ?_
    · rw [hU0]
      exact Ioo_mem_nhds (k3 i ⟨le_rfl, ((k5 i).1.trans (k5 i).2).le⟩ (Ioo_subset_Icc_self (k5 i)) (k5 i).1)
        (k3 i (Ioo_subset_Icc_self (k5 i)) ⟨((k5 i).1.trans (k5 i).2).le, le_rfl⟩ (k5 i).2)
    · have c1 := hΨc.tendsto
      simp only [hs0] at c1
      filter_upwards [c1.eventually (k6 i), hsc.eventually_mem (by rw [hs0]; exact h.isOpen.mem_nhds ha₀),
        c1.eventually ((hcl i).continuousAt.eventually_mem (Icc_mem_nhds (k5 i).1 (k5 i).2)),
        continuousAt_snd.eventually_mem ((isOpen_extChartAt_target q).mem_nhds (C.subset hR))] with z d1 d2 d3 d4
      rw [h.symm_apply d2] at d1
      have d5 : C.event (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2) = z :=
        Prod.ext rfl ((extChartAt 𝓘(ℝ, E) q).right_inv d4)
      rw [d5] at d1
      rw [d1, t3 i _ d3]

end WaveMap

end PhysicalMemory
