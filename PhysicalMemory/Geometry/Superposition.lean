module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Applying a function at every point

A function `F` on an open set acts on the continuous maps from a compact space into this set, by `p ↦ F ∘ p`. If `F` is
continuously differentiable `n` times, then so is this map between spaces of continuous maps.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

universe u

variable {α : Type*} [TopologicalSpace α] [CompactSpace α] {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

open Classical in
/-- The map `F ∘ p`, or zero if this is not continuous. -/
noncomputable def superpose (α : Type*) [TopologicalSpace α] (F : Z → W) (p : C(α, Z)) : C(α, W) :=
  if h : Continuous (F ∘ p) then ⟨F ∘ p, h⟩ else 0

omit [CompactSpace α] [NormedSpace ℝ Z] [NormedSpace ℝ W] in
theorem superpose_apply {F : Z → W} {U : Set Z} (hF : ContinuousOn F U) {p : C(α, Z)} (hp : ∀ a, p a ∈ U) (a : α) :
    superpose α F p a = F (p a) := by
  rw [superpose, dite_eq_left (hF.comp_continuous p.continuous hp)]; rfl

omit [NormedSpace ℝ Z] [NormedSpace ℝ W] in
/-- A continuous function is uniformly continuous close to a compact set. -/
theorem eventually_uniform {F : Z → W} {U : Set Z} (hU : IsOpen U) (hF : ContinuousOn F U) {p : C(α, Z)}
    (hp : ∀ a, p a ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a, ∀ z ∈ ball (p a) δ, z ∈ U ∧ ‖F z - F (p a)‖ < ε := by
  have h : ∀ᶠ y : Z in 𝓝 0, ∀ a ∈ (univ : Set α), p a + y ∈ U ∧ ‖F (p a + y) - F (p a)‖ < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    have h1 : ContinuousAt (fun q : Z × α => p q.2 + q.1) (0, a) := by fun_prop
    have h2 : U ∈ 𝓝 (p a + 0) := hU.mem_nhds (by rw [add_zero]; exact hp a)
    have h3 : ContinuousAt (fun q : Z × α => F (p q.2 + q.1)) (0, a) :=
      (hF.continuousAt h2).comp (f := fun q : Z × α => p q.2 + q.1) h1
    have h4 : ContinuousAt (fun q : Z × α => F (p q.2)) (0, a) :=
      (hF.continuousAt (hU.mem_nhds (hp a))).comp (f := fun q : Z × α => p q.2) (by fun_prop)
    have h5 : ContinuousAt (fun q : Z × α => ‖F (p q.2 + q.1) - F (p q.2)‖) (0, a) := (h3.sub h4).norm
    exact (h1.eventually_mem h2).and (h5.eventually_lt continuousAt_const (by simpa using hε))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨δ, hδ, fun a z hz => ?_⟩
  have := h (z - p a) (by rwa [mem_ball_zero_iff, ← dist_eq_norm]) a (mem_univ a)
  rwa [add_sub_cancel] at this

omit [NormedSpace ℝ Z] in
theorem isOpen_setOf_forall_mem {U : Set Z} (hU : IsOpen U) : IsOpen {p : C(α, Z) | ∀ a, p a ∈ U} := by
  have := ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := α)) hU
  simpa [MapsTo] using this

omit [NormedSpace ℝ Z] [NormedSpace ℝ W] in
theorem continuousOn_superpose {F : Z → W} {U : Set Z} (hU : IsOpen U) (hF : ContinuousOn F U) :
    ContinuousOn (superpose α F) {p | ∀ a, p a ∈ U} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := eventually_uniform hU hF hp (half_pos hε)
  refine ⟨δ, hδ, fun {q} hq => ?_⟩
  have hq' : ∀ a, q a ∈ ball (p a) δ := fun a => (ContinuousMap.dist_apply_le_dist a).trans_lt hq
  refine ((ContinuousMap.dist_le (half_pos hε).le).2 fun a => ?_).trans_lt (half_lt_self hε)
  rw [superpose_apply hF (fun a => (h a _ (hq' a)).1), superpose_apply hF hp, dist_eq_norm]
  exact (h a _ (hq' a)).2.le

/-- Linear maps acting at every point. -/
noncomputable def applyAt (α : Type*) [TopologicalSpace α] [CompactSpace α] (Z W : Type*) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] : C(α, Z →L[ℝ] W) →L[ℝ] C(α, Z) →L[ℝ] C(α, W) :=
  LinearMap.mkContinuous₂ (E := C(α, Z →L[ℝ] W)) (F := C(α, Z)) (G := C(α, W)) (σ₁₃ := .id ℝ) (σ₂₃ := .id ℝ)
    (LinearMap.mk₂ ℝ (fun (L : C(α, Z →L[ℝ] W)) (φ : C(α, Z)) => (⟨fun a => L a (φ a), by fun_prop⟩ : C(α, W)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)) 1 fun L φ => by
        rw [one_mul]
        refine (ContinuousMap.norm_le _ (by positivity)).2 fun a => ?_
        exact ((L a).le_opNorm _).trans (by gcongr <;> exact ContinuousMap.norm_coe_le_norm _ a)

@[simp]
theorem applyAt_apply (L : C(α, Z →L[ℝ] W)) (φ : C(α, Z)) (a : α) : applyAt α Z W L φ a = L a (φ a) := rfl

theorem hasFDerivAt_superpose {F : Z → W} {F' : Z → Z →L[ℝ] W} {U : Set Z} (hU : IsOpen U)
    (hF : ∀ z ∈ U, HasFDerivAt F (F' z) z) (hF' : ContinuousOn F' U) {p : C(α, Z)} (hp : ∀ a, p a ∈ U) :
    HasFDerivAt (superpose α F) (applyAt α Z W (superpose α F' p)) p := by
  have hFc : ContinuousOn F U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := eventually_uniform hU hF' hp hε
  filter_upwards [ball_mem_nhds (0 : C(α, Z)) hδ] with φ hφ
  have hφ' : ∀ a, p a + φ a ∈ ball (p a) δ := fun a => by
    rw [mem_ball, dist_self_add_left]
    exact (ContinuousMap.norm_coe_le_norm φ a).trans_lt (mem_ball_zero_iff.1 hφ)
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun a => ?_
  rw [sub_apply, sub_apply, applyAt_apply, superpose_apply hF' hp,
    superpose_apply hFc hp, superpose_apply hFc fun a => (h a _ (hφ' a)).1, add_apply]
  have h1 := (convex_ball (p a) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := F) (φ := F' (p a)) (C := ε)
    (fun z hz => (hF z (h a z hz).1).hasFDerivWithinAt) (fun z hz => (h a z hz).2.le) (mem_ball_self hδ) (hφ' a)
  rw [add_sub_cancel_left] at h1
  exact h1.trans (by gcongr; exact ContinuousMap.norm_coe_le_norm φ a)

theorem contDiffAt_superpose {Z W : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {n : ℕ} {F : Z → W} {U : Set Z} (hU : IsOpen U) (hF : ContDiffOn ℝ n F U) {p : C(α, Z)}
    (hp : ∀ a, p a ∈ U) : ContDiffAt ℝ n (superpose α F) p := by
  induction n generalizing W with
  | zero =>
    exact contDiffAt_zero.2 ⟨_, (isOpen_setOf_forall_mem hU).mem_nhds hp, continuousOn_superpose hU hF.continuousOn⟩
  | succ n ih =>
    push_cast at hF ⊢
    have h1 : ContDiffOn ℝ n (fderiv ℝ F) U := hF.fderiv_of_isOpen hU le_rfl
    have h2 : ∀ q ∈ {p : C(α, Z) | ∀ a, p a ∈ U}, HasFDerivAt (superpose α F)
        (applyAt α Z W (superpose α (fderiv ℝ F) q)) q := fun q hq =>
      hasFDerivAt_superpose hU (fun z hz =>
        ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt) h1.continuousOn hq
    have h3 : ContDiff ℝ n (applyAt α Z W) := ContinuousLinearMap.contDiff _
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨fun p => applyAt α Z W (superpose α (fderiv ℝ F) p),
      ⟨_, (isOpen_setOf_forall_mem hU).mem_nhds hp, h2⟩,
      ContDiffAt.comp (g := applyAt α Z W) (f := superpose α (fderiv ℝ F)) p h3.contDiffAt (ih h1)⟩

end PhysicalMemory
