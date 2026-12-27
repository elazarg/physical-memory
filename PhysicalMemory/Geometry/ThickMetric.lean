module

public import PhysicalMemory.Geometry.ConformalIsometry
public import PhysicalMemory.Geometry.Exception
public import PhysicalMemory.Geometry.ThickCurvature

/-!
# Metrics close to the round one

The second part of Theorem 1.3 of the geometry paper. The metric `(1 + a q ^ 4) ^ 2 h` on the sphere, where `h` is the
round metric, is real analytic and has the properties of `ThickSphere`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle Metric Filter
open scoped ContDiff Topology

section Induced

variable {d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The derivative of a map to a vector space. -/
noncomputable def derivTo {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] (ι : X → V)
    (x : X) : TangentSpace (𝓡 d) x →L[ℝ] V :=
  mfderiv (𝓡 d) 𝓘(ℝ, V) ι x

/-- An analytic immersion in a Euclidean space induces an analytic metric, and so does a multiple of it. -/
theorem exists_inducedMetric {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ω X] {ι : X → V} (hι : ContMDiff (𝓡 d) 𝓘(ℝ, V) ω ι)
    (hinj : ∀ x, Function.Injective (derivTo (d := d) ι x)) {c : X → ℝ} (hc : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ω c)
    (hpos : ∀ x, 0 < c x) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 d) ω (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x),
      ∀ x v w, g.inner x v w = c x * inner ℝ (derivTo (d := d) ι x v) (derivTo (d := d) ι x w) := by
  let F := EuclideanSpace ℝ (Fin d)
  let W (x : X) : Type := TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let D (x : X) : F →L[ℝ] V := derivTo (d := d) ι x
  let s' (x : X) : F →L[ℝ] F →L[ℝ] ℝ := c x • B.bilinearComp (D x) (D x)
  let s (x : X) : W x := s' x
  have hs : ∀ x (v w : F), s x v w = c x * inner ℝ (D x v) (D x w) := fun x v w => rfl
  have h0 : ∀ x (v : F), v ≠ 0 → 0 < s x v v := fun x v hv =>
    mul_pos (hpos x) (real_inner_self_pos.2 fun h => hv (hinj x (h.trans (map_zero _).symm)))
  refine ⟨⟨s, fun x v w => ?_, h0, fun x => isVonNBounded_of_pos (E := F) (s x) (h0 x), fun q => ?_⟩, fun x v w => rfl⟩
  · exact congrArg (c x * ·) (real_inner_comm (D x w) (D x v))
  let e := trivializationAt F (fun x : X => TangentSpace (𝓡 d) x) q
  have hbase : e.baseSet = (chartAt F q).source := by simp [e, F]
  have hq : ∀ᶠ y in 𝓝 q, y ∈ e.baseSet := by
    rw [hbase]; exact (chartAt F q).open_source.mem_nhds (mem_chart_source F q)
  -- the derivative in coordinates
  let A (y : X) : F →L[ℝ] V := (D y).comp (e.symmL ℝ y)
  have hA : ContMDiffAt (𝓡 d) 𝓘(ℝ, F →L[ℝ] V) ω A q := by
    refine ((hι q).mfderiv_const (m := ω) (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hq] with y hy
    ext v
    have h1 : ∀ w : V, (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (ι q)).continuousLinearMapAt ℝ (ι y) w = w :=
      fun w => congrArg (fun T : V →L[ℝ] V => T w) (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) _ _)
    exact (h1 _).symm
  refine (contMDiffAt_section_iff q).2 ?_
  have h1 : ContMDiffAt (𝓡 d) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ω (fun y => c y • B.bilinearComp (A y) (A y)) q := by
    refine (hc q).smul ?_
    have h2 : ContDiff ℝ ω fun T : F →L[ℝ] V => B.bilinearComp T T := by
      refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
      exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)
    exact h2.contMDiff.contMDiffAt.comp q hA
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hq] with y hy
  ext v w
  have h2 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := F) (F₂ := F) (F₃ := ℝ)
    (E₁ := fun x : X => TangentSpace (𝓡 d) x) (E₂ := fun x : X => TangentSpace (𝓡 d) x)
    (E₃ := Bundle.Trivial X ℝ) (x₀ := q) (x := y) (ϕ := s y) (v := v) (w := w) hy hy (mem_univ y)
  have h3 : ∀ z : ℝ, (trivializationAt ℝ (Bundle.Trivial X ℝ) q).linearMapAt ℝ y z = z := fun z => by simp
  refine h2.trans ((h3 _).trans ?_)
  change c y * B (D y (e.symm y v)) (D y (e.symm y w)) = c y * B (D y (e.symmL ℝ y v)) (D y (e.symmL ℝ y w))
  rw [e.symmL_apply (R := ℝ) hy, e.symmL_apply (R := ℝ) hy]

/-- Close to a point, the distances are those in the Euclidean space, up to the factor of the metric. -/
theorem near_of_metric {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (hX : IsClosedRiemannian d X) {ι : X → V} {x : X}
    (hι : MDifferentiableAt (𝓡 d) 𝓘(ℝ, V) ι x) (hinj : Function.Injective (derivTo (d := d) ι x)) {m : ℝ} (hm : 0 < m)
    (h : ∀ v : TangentSpace (𝓡 d) x, ‖v‖ = m * ‖derivTo (d := d) ι x v‖) {κ : ℝ} (hκ : 1 < κ) :
    ∀ᶠ y in 𝓝 x, m * ‖ι y - ι x‖ ≤ κ * dist x y ∧ dist x y ≤ κ * (m * ‖ι y - ι x‖) := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  let F := EuclideanSpace ℝ (Fin d)
  let D : F →L[ℝ] V := derivTo (d := d) ι x
  set φ := extChartAt (𝓡 d) x
  obtain ⟨κ₁, hκ₁, hκ₂⟩ : ∃ κ₁ : ℝ, 1 < κ₁ ∧ κ₁ * κ₁ ≤ κ := by
    refine ⟨√κ, ?_, (Real.mul_self_sqrt (by linarith)).le⟩
    rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hκ0 : 0 < κ₁ := by linarith
  obtain ⟨G, hG⟩ := exists_isForm (E := F) x
  obtain ⟨g', R, K, hR, -, H⟩ := hG.exists_localMetric
  have hK := H.one_le
  -- the derivative does not make vectors much smaller
  obtain ⟨L, hL, hL'⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hD : ∀ v, ‖v‖ ≤ L * ‖D v‖ := fun v => by simpa using hL'.le_mul_norm_sub v 0
  have hc : Tendsto φ (𝓝 x) (𝓝 (φ x)) := continuousAt_extChartAt (I := 𝓡 d) x
  have hv : Tendsto (fun y => φ y - φ x) (𝓝 x) (𝓝 0) := by simpa using hc.sub_const (φ x)
  have hsrc : ∀ᶠ y in 𝓝 x, y ∈ φ.source := extChartAt_source_mem_nhds (I := 𝓡 d) x
  have h1 : ∀ᶠ y in 𝓝 x, m * ‖D (φ y - φ x)‖ ≤ κ₁ * dist x y ∧ dist x y ≤ κ₁ * (m * ‖D (φ y - φ x)‖) := by
    refine eventually_near (n := fun y => ‖D (φ y - φ x)‖) (D := fun y => dist x y) (C := K * L ^ 3) ?_
      (fun _ => norm_nonneg _) (fun _ => dist_nonneg) hm ?_ hκ₁
    · simpa using ((D.continuous.tendsto 0).comp hv).norm
    · filter_upwards [hsrc, hc.eventually (ball_mem_nhds (φ x) hR)] with y h1 h2
      have h3 := H.near (φ x) (mem_ball_self hR) (φ y) h2
      rw [φ.left_inv h1, φ.left_inv (mem_extChartAt_source x), hG.center, speed, h] at h3
      refine h3.trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD _) 3) (by linarith)
  have h2 : ∀ᶠ y in 𝓝 x, ‖D (φ y - φ x)‖ ≤ κ₁ * ‖ι y - ι x‖ ∧ ‖ι y - ι x‖ ≤ κ₁ * ‖D (φ y - φ x)‖ := by
    have k1 : HasFDerivAt (ι ∘ φ.symm) D (φ x) := by
      have k := hι.hasMFDerivAt.2
      rw [modelWithCornersSelf_coe, range_id] at k
      exact hasFDerivWithinAt_univ.1 k
    have hδ : 0 < 1 - 1 / κ₁ := by rw [sub_pos, div_lt_one hκ0]; exact hκ₁
    have k2 := (k1.isLittleO.def (c := (1 - 1 / κ₁) / L) (by positivity))
    filter_upwards [hsrc, hc.eventually k2] with y h1 h2
    simp only [Function.comp, φ.left_inv h1, φ.left_inv (mem_extChartAt_source (I := 𝓡 d) x)] at h2
    have h3 : ‖ι y - ι x - D (φ y - φ x)‖ ≤ (1 - 1 / κ₁) * ‖D (φ y - φ x)‖ := by
      refine h2.trans ((mul_le_mul_of_nonneg_left (hD _) (by positivity)).trans_eq ?_)
      field_simp
    have h4 := norm_le_norm_add_norm_sub' (D (φ y - φ x)) (ι y - ι x)
    have h5 := norm_le_norm_add_norm_sub' (ι y - ι x) (D (φ y - φ x))
    rw [norm_sub_rev (D (φ y - φ x))] at h4
    have h6 := norm_nonneg (D (φ y - φ x))
    constructor
    · have : 1 / κ₁ * ‖D (φ y - φ x)‖ ≤ ‖ι y - ι x‖ := by linarith
      rwa [one_div, inv_mul_le_iff₀ hκ0] at this
    · have : 1 - 1 / κ₁ ≤ κ₁ - 1 := by
        rw [← sub_nonneg, show κ₁ - 1 - (1 - 1 / κ₁) = (κ₁ - 1) ^ 2 / κ₁ by field_simp]
        positivity
      linarith [mul_le_mul_of_nonneg_right this h6]
  filter_upwards [h1, h2] with y h1 h2
  constructor
  · calc m * ‖ι y - ι x‖ ≤ m * (κ₁ * ‖D (φ y - φ x)‖) := by gcongr; exact h2.2
      _ = κ₁ * (m * ‖D (φ y - φ x)‖) := by ring
      _ ≤ κ₁ * (κ₁ * dist x y) := mul_le_mul_of_nonneg_left h1.1 hκ0.le
      _ ≤ κ * dist x y := by rw [← mul_assoc]; gcongr
  · calc dist x y ≤ κ₁ * (m * ‖D (φ y - φ x)‖) := h1.2
      _ ≤ κ₁ * (m * (κ₁ * ‖ι y - ι x‖)) := by gcongr; exact h2.1
      _ = κ₁ * κ₁ * (m * ‖ι y - ι x‖) := by ring
      _ ≤ _ := by gcongr

end Induced

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The points of the sphere, with the angle as the distance. -/
def toUnitSphere : sphere (0 : V) 1 ≃ UnitSphere V where
  toFun x := ⟨x.1, by simp⟩
  invFun p := ⟨p.val, by simp [p.norm_eq]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The chord and the arc. -/
theorem UnitSphere.eventually_near {A : Type} {l : Filter A} {p : UnitSphere V} {f : A → UnitSphere V}
    (hf : Tendsto f l (𝓝 p)) {κ : ℝ} (hκ : 1 < κ) :
    ∀ᶠ a in l, dist p (f a) ≤ κ * ‖(f a).val - p.val‖ ∧ ‖(f a).val - p.val‖ ≤ κ * dist p (f a) := by
  have h0 : Tendsto (fun a => dist p (f a)) l (𝓝 0) := by
    have := tendsto_iff_dist_tendsto_zero.1 hf
    simpa only [dist_comm p] using this
  have := PhysicalMemory.eventually_near (n := fun a => dist p (f a)) (D := fun a => ‖(f a).val - p.val‖) (m := 1)
    (C := 1) h0 (fun _ => dist_nonneg) (fun _ => norm_nonneg _) one_pos ?_ hκ
  · simpa only [one_mul] using this
  filter_upwards [h0.eventually (gt_mem_nhds one_pos)] with a ha
  have h1 : 0 ≤ dist p (f a) := dist_nonneg
  have h2 := Real.cos_bound (x := dist p (f a)) (by rw [abs_of_nonneg h1]; exact ha.le)
  rw [UnitSphere.cos_dist, abs_of_nonneg h1] at h2
  have h3 : ‖(f a).val - p.val‖ ^ 2 = 2 - 2 * inner ℝ p.val (f a).val := by
    rw [norm_sub_sq_real, (f a).norm_eq, p.norm_eq, real_inner_comm]; ring
  have h4 : dist p (f a) ^ 4 ≤ dist p (f a) ^ 3 := pow_le_pow_of_le_one h1 ha.le (by norm_num)
  have h5 : 0 ≤ dist p (f a) ^ 3 := by positivity
  rw [h3, one_mul, one_mul]
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

theorem UnitSphere.continuous_iff {A : Type} [TopologicalSpace A] {f : A → UnitSphere V} :
    Continuous f ↔ Continuous fun a => (f a).val := by
  refine ⟨fun h => UnitSphere.continuous_val.comp h, fun h => continuous_iff_continuousAt.2 fun x =>
    tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h1 : ContinuousAt (fun y => InnerProductGeometry.angle (f y).val (f x).val) x :=
    (InnerProductGeometry.continuousAt_angle (x := ((f x).val, (f x).val)) (f x).ne_zero (f x).ne_zero).comp
      (f := fun y => ((f y).val, (f x).val)) (h.prodMk continuous_const).continuousAt
  have h2 := h1.tendsto
  rwa [InnerProductGeometry.angle_self (f x).ne_zero] at h2

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- Close to a point, the distances are those of the unit sphere, up to the factor of the metric. -/
theorem near_unitSphere (hX : IsClosedRiemannian d X) {Y : X → UnitSphere V}
    (hY : MDifferentiable (𝓡 d) 𝓘(ℝ, V) fun x => (Y x).val)
    (hinj : ∀ x, Function.Injective (derivTo (d := d) (fun x => (Y x).val) x)) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (h : ∀ x (v : TangentSpace (𝓡 d) x), ‖v‖ = m x * ‖derivTo (d := d) (fun x => (Y x).val) x v‖) (x : X) {κ : ℝ}
    (hκ : 1 < κ) :
    ∀ᶠ y in 𝓝 x, m x * dist (Y x) (Y y) ≤ κ * dist x y ∧ dist x y ≤ κ * (m x * dist (Y x) (Y y)) := by
  obtain ⟨κ₁, hκ₁, hκ₂⟩ : ∃ κ₁ : ℝ, 1 < κ₁ ∧ κ₁ * κ₁ = κ := by
    refine ⟨√κ, ?_, Real.mul_self_sqrt (by linarith)⟩
    rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hκ0 : 0 < κ₁ := by linarith
  have hm0 := hm x
  have hc : Continuous Y := UnitSphere.continuous_iff.2 hY.continuous
  filter_upwards [near_of_metric hX (hY x) (hinj x) hm0 (h x) hκ₁, UnitSphere.eventually_near (hc.tendsto x) hκ₁]
    with y h1 h2
  constructor
  · calc m x * dist (Y x) (Y y) ≤ m x * (κ₁ * ‖(Y y).val - (Y x).val‖) := mul_le_mul_of_nonneg_left h2.1 hm0.le
      _ = κ₁ * (m x * ‖(Y y).val - (Y x).val‖) := by ring
      _ ≤ κ₁ * (κ₁ * dist x y) := mul_le_mul_of_nonneg_left h1.1 hκ0.le
      _ = κ * dist x y := by rw [← hκ₂]; ring
  · calc dist x y ≤ κ₁ * (m x * ‖(Y y).val - (Y x).val‖) := h1.2
      _ ≤ κ₁ * (m x * (κ₁ * dist (Y x) (Y y))) := by gcongr; exact h2.2
      _ = κ * (m x * dist (Y x) (Y y)) := by rw [← hκ₂]; ring

theorem continuous_symm_of_closed (hX : IsClosedRiemannian d X) {Y : X ≃ UnitSphere V} (hY : Continuous Y) :
    Continuous Y.symm := by
  have := hX.compact
  exact (hY.homeoOfEquivCompactToT2).symm.continuous

/-- The angle is the distance of the metric that the sphere has as a submanifold. -/
theorem dist_eq_of_round [FiniteDimensional ℝ V] (hV : 2 ≤ Module.finrank ℝ V) (hX : IsClosedRiemannian d X)
    {Y : X ≃ UnitSphere V} (hY : MDifferentiable (𝓡 d) 𝓘(ℝ, V) fun x => (Y x).val)
    (hinj : ∀ x, Function.Injective (derivTo (d := d) (fun x => (Y x).val) x))
    (h : ∀ x (v : TangentSpace (𝓡 d) x), ‖v‖ = ‖derivTo (d := d) (fun x => (Y x).val) x v‖) (x y : X) :
    dist (Y x) (Y y) = dist x y := by
  have hc : Continuous Y := UnitSphere.continuous_iff.2 hY.continuous
  have hn := fun x (κ : ℝ) (hκ : 1 < κ) => near_unitSphere hX hY hinj (m := fun _ => 1) (fun _ => one_pos)
    (fun x v => by rw [one_mul]; exact h x v) x hκ
  simp only [one_mul] at hn
  refine le_antisymm (le_of_forall_factor fun κ hκ => ?_) (le_of_forall_factor fun κ hκ => ?_)
  · have h0 : 0 ≤ κ * dist x y := mul_nonneg (by linarith) dist_nonneg
    exact (dist_le_of_eventually hX.shortestPaths (fun x => (hn x κ hκ).mono fun y hy => hy.1) x y).trans
      (by rw [mul_assoc]; exact le_mul_of_one_le_left h0 hκ.le)
  · have h0 : 0 ≤ κ * dist (Y x) (Y y) := mul_nonneg (by linarith) dist_nonneg
    have h1 := dist_le_of_eventually (UnitSphere.shortestPaths fun v => UnitSphere.exists_orthogonal hV v) (f := Y.symm)
      (κ := κ) (fun p => ?_) (Y x) (Y y)
    · rw [Y.symm_apply_apply, Y.symm_apply_apply] at h1
      exact h1.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left h0 hκ.le)
    · filter_upwards [((continuous_symm_of_closed hX hc).tendsto p).eventually (hn (Y.symm p) κ hκ)] with q hq
      have := hq.2
      rwa [Y.apply_symm_apply, Y.apply_symm_apply] at this

theorem thickSphere_of_metric {J : ℂ →ₗᵢ[ℝ] V} {a : ℝ} (ha : 0 < a) (hX : IsClosedRiemannian d X)
    {Y : X ≃ UnitSphere V} (hY : MDifferentiable (𝓡 d) 𝓘(ℝ, V) fun x => (Y x).val)
    (hinj : ∀ x, Function.Injective (derivTo (d := d) (fun x => (Y x).val) x))
    (h : ∀ x (v : TangentSpace (𝓡 d) x),
      ‖v‖ = thickness J a (Y x).val * ‖derivTo (d := d) (fun x => (Y x).val) x v‖) : ThickSphere J a X Y := by
  have hc : Continuous Y := UnitSphere.continuous_iff.2 hY.continuous
  refine ⟨ha, hX.shortestPaths, hc, continuous_symm_of_closed hX hc, fun x κ hκ =>
    near_unitSphere hX hY hinj (m := fun x => thickness J a (Y x).val) (fun x => ?_) h x hκ⟩
  have := transverse_nonneg J (Y x).val
  unfold thickness; positivity

theorem ThickSphere.not_hasConstantCurvature {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 2))) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x)]
    (hX : IsClosedRiemannian (d + 2) X) {J : ℂ →ₗᵢ[ℝ] V} {a : ℝ} {Y : X ≃ UnitSphere V} (H : ThickSphere J a X Y)
    {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ (J z) N = 0) (k : ℝ) :
    ¬ HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2))) X k := fun hk => by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  obtain ⟨r, hr, hlaw⟩ := exists_lawOfCosines (EuclideanSpace ℝ (Fin (d + 2))) (X := X) (k := k) fun q => by
    obtain ⟨C, hC⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 2))) q
    exact ⟨C, hC, hk q (mem_univ q) C.g hC.eq_inner⟩
  obtain ⟨r', e, C⟩ := hlaw.exists_constantSpace (d := d + 1) (by omega) hX hr
  exact H.not_constantSpace (by omega) C hN h

theorem transverse_sq (J : ℂ →ₗᵢ[ℝ] V) (x : V) :
    transverse J x ^ 2 = ‖x‖ ^ 2 - inner ℝ (J 1) x ^ 2 - inner ℝ (J Complex.I) x ^ 2 := by
  have h1 := inner_plane J (planar J x) x
  rw [Complex.mul_conj, Complex.ofReal_re, real_inner_comm] at h1
  have h2 : Complex.normSq (planar J x) = inner ℝ (J 1) x ^ 2 + inner ℝ (J Complex.I) x ^ 2 := by
    rw [Complex.normSq_apply]; simp only [planar]; ring
  rw [transverse, norm_sub_sq_real, J.norm_map, h1, Complex.sq_norm, h2]; ring

theorem exists_normal (J : ℂ →ₗᵢ[ℝ] V) [FiniteDimensional ℝ V] (hV : 3 ≤ Module.finrank ℝ V) :
    ∃ N : V, ‖N‖ = 1 ∧ ∀ z, inner ℝ (J z) N = 0 := by
  let K := J.toLinearMap.range
  have h1 : K ≠ ⊤ := fun h => by
    have h2 := LinearMap.finrank_range_le J.toLinearMap
    rw [show J.toLinearMap.range = ⊤ from h, finrank_top,
      Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 fun h => h1 (Submodule.orthogonal_eq_bot_iff.1 h)
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], fun z => ?_⟩
  rw [real_inner_smul_right, (Submodule.mem_orthogonal K v).1 hv (J z) ⟨z, rfl⟩, mul_zero]

/-- An analytic metric as a smooth one. -/
def smoothOfAnalytic {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X]
    (g : ContMDiffRiemannianMetric (𝓡 d) ω (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)) :
    SmoothMetric d X :=
  { g with contMDiff := g.contMDiff.of_le le_top }

/-- The norm of a metric that is a multiple of the induced one. -/
theorem norm_eq_of_inner {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {ι : X → V} {x : X} {m : ℝ} (hm : 0 ≤ m)
    (v : TangentSpace (𝓡 d) x)
    (h : inner ℝ v v = m ^ 2 * inner ℝ (derivTo (d := d) ι x v) (derivTo (d := d) ι x v)) :
    ‖v‖ = m * ‖derivTo (d := d) ι x v‖ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- The unit sphere with the angles as distances is a Riemannian manifold: the angle is the distance of the metric that
the sphere has as a submanifold of the Euclidean space. -/
theorem exists_roundMetric {d : ℕ} :
    ∃ h : ContMDiffRiemannianMetric (𝓡 (d + 1)) ω (EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 => TangentSpace (𝓡 (d + 1)) x),
      (∀ x v w, h.inner x v w =
        inner ℝ (derivTo (d := d + 1) Subtype.val x v) (derivTo (d := d + 1) Subtype.val x w)) ∧
      haveI := connectedSpace_sphere (d := d + 1) (by omega)
      ∀ x y, dist (toUnitSphere x) (toUnitSphere y) = (metricSpaceOf (smoothOfAnalytic h)).dist x y := by
  let V := EuclideanSpace ℝ (Fin (d + 2))
  let S := sphere (0 : V) 1
  have : Fact (Module.finrank ℝ V = (d + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := connectedSpace_sphere (d := d + 1) (by omega)
  have hι : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, V) ω (Subtype.val : S → V) := contMDiff_coe_sphere
  have hinj : ∀ x : S, Function.Injective (derivTo (d := d + 1) (Subtype.val : S → V) x) :=
    injective_mvfderiv_subtypeVal_sphere
  obtain ⟨h, hh⟩ := exists_inducedMetric hι hinj (c := fun _ => 1) contMDiff_const fun _ => one_pos
  let h' := smoothOfAnalytic h
  refine ⟨h, fun x v w => (hh x v w).trans (one_mul _), ?_⟩
  exact @dist_eq_of_round V _ _ (d + 1) S (metricSpaceOf h') _ ⟨h'.toRiemannianMetric⟩ _
    (by rw [finrank_euclideanSpace_fin]; omega) (isClosedRiemannian_of_metric h') toUnitSphere
    (hι.mdifferentiable (by simp)) hinj fun x v => by
      let : RiemannianBundle (fun x : S => TangentSpace (𝓡 (d + 1)) x) := ⟨h'.toRiemannianMetric⟩
      have := norm_eq_of_inner (ι := (Subtype.val : S → V)) zero_le_one v (by rw [one_pow]; exact hh x v v)
      rwa [one_mul] at this

/-- The second part of Theorem 1.3 of the geometry paper. For small `a` the metrics `(1 + a f) ^ 2 h` are close to the
round metric `h`. They are real analytic, their curvature is not constant, and all finite orders over the round sphere
occur, and other ones. -/
theorem exists_analytic_ordersSubset {d : ℕ} :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 → ℝ,
      ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, ℝ) ω f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ a > 0,
      ∃ g : ContMDiffRiemannianMetric (𝓡 (d + 2)) ω (EuclideanSpace ℝ (Fin (d + 2)))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x),
        (∀ x v w, g.inner x v w = (1 + a * f x) ^ 2 *
          inner ℝ (derivTo (d := d + 2) Subtype.val x v) (derivTo (d := d + 2) Subtype.val x w)) ∧
        haveI := connectedSpace_sphere (d := d + 2) (by omega)
        letI : RiemannianBundle
            (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x) :=
          ⟨(smoothOfAnalytic g).toRiemannianMetric⟩
        letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) := metricSpaceOf (smoothOfAnalytic g)
        (¬ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2)))
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) k) ∧
        OrdersSubset (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) ∧
        ¬ OrdersSubset (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)
          (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) := by
  let V := EuclideanSpace ℝ (Fin (d + 3))
  let S := sphere (0 : V) 1
  have : Fact (Module.finrank ℝ V = (d + 2) + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := connectedSpace_sphere (d := d + 2) (by omega)
  obtain ⟨J⟩ := exists_plane (d := d + 1)
  obtain ⟨N, hN, hJN⟩ := exists_normal (V := V) J (by rw [finrank_euclideanSpace_fin]; omega)
  have hι : ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, V) ω (Subtype.val : S → V) := contMDiff_coe_sphere
  have hinj : ∀ x : S, Function.Injective (derivTo (d := d + 2) (Subtype.val : S → V) x) :=
    injective_mvfderiv_subtypeVal_sphere
  have hdiff : MDifferentiable (𝓡 (d + 2)) 𝓘(ℝ, V) (Subtype.val : S → V) := hι.mdifferentiable (by simp)
  let f (x : S) : ℝ := transverse J x.1 ^ 4
  have hf : ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, ℝ) ω f := by
    have h1 : ContDiff ℝ ω fun x : V => (‖x‖ ^ 2 - inner ℝ (J 1) x ^ 2 - inner ℝ (J Complex.I) x ^ 2) ^ 2 :=
      (((contDiff_norm_sq ℝ).sub ((contDiff_const.inner ℝ contDiff_id).pow 2)).sub
        ((contDiff_const.inner ℝ contDiff_id).pow 2)).pow 2
    refine (h1.contMDiff.comp hι).congr fun x => ?_
    simp only [f, Function.comp, ← transverse_sq]; ring
  have hf1 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    have h1 := transverse_sq J x.1
    rw [norm_eq_of_mem_sphere] at h1
    have h2 : transverse J x.1 ^ 2 ≤ 1 := by
      linarith [sq_nonneg (inner ℝ (J 1) x.1), sq_nonneg (inner ℝ (J Complex.I) x.1)]
    refine ⟨by positivity, ?_⟩
    calc f x = (transverse J x.1 ^ 2) ^ 2 := by simp only [f]; ring
      _ ≤ 1 := pow_le_one₀ (sq_nonneg _) h2
  obtain ⟨h, -, round⟩ := exists_roundMetric (d := d + 1)
  let h' := smoothOfAnalytic h
  have cl : @IsClosedRiemannian (d + 2) S (metricSpaceOf h') _ ⟨h'.toRiemannianMetric⟩ :=
    isClosedRiemannian_of_metric h'
  refine ⟨f, hf, hf1, fun a ha => ?_⟩
  have hpos : ∀ x, 0 < 1 + a * f x := fun x => by have := (hf1 x).1; positivity
  obtain ⟨g, hg⟩ := exists_inducedMetric hι hinj (c := fun x => (1 + a * f x) ^ 2)
    ((((contDiff_const.add (contDiff_const.mul contDiff_id)).pow 2 :
      ContDiff ℝ ω fun t : ℝ => (1 + a * t) ^ 2)).contMDiff.comp hf) fun x => pow_pos (hpos x) 2
  refine ⟨g, hg, ?_⟩
  let g' := smoothOfAnalytic g
  have cl' : @IsClosedRiemannian (d + 2) S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩ :=
    isClosedRiemannian_of_metric g'
  have H : @ThickSphere V _ _ J a S (metricSpaceOf g') toUnitSphere :=
    @thickSphere_of_metric V _ _ (d + 2) S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩ J a ha cl' toUnitSphere hdiff
      hinj fun x v => by
        let : RiemannianBundle (fun x : S => TangentSpace (𝓡 (d + 2)) x) := ⟨g'.toRiemannianMetric⟩
        exact norm_eq_of_inner (ι := (Subtype.val : S → V)) (hpos x).le v (hg x v v)
  have i := @ThickSphere.ordersSubset V _ _ J a S (metricSpaceOf g') toUnitSphere H
  refine ⟨fun ⟨k, hk⟩ => @ThickSphere.not_hasConstantCurvature V _ _ d S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩
    cl' J a toUnitSphere H N hN hJN k hk, i, fun i' => ?_⟩
  -- equal orders would make the space similar to the round sphere
  have r1 : @Similar S (UnitSphere V) (metricSpaceOf h') _ := ⟨1, one_pos, toUnitSphere, fun x y => by
    rw [one_mul]; exact round x y⟩
  have r2 : @Similar (UnitSphere V) S _ (metricSpaceOf h') := ⟨1, one_pos, toUnitSphere.symm, fun x y => by
    rw [one_mul, ← round, toUnitSphere.apply_symm_apply, toUnitSphere.apply_symm_apply]⟩
  obtain ⟨c, hc, φ, hφ⟩ := @IsClosedRiemannian.similar (d + 1) (d + 1) S S (metricSpaceOf g') (metricSpaceOf h') _ _
    ⟨g'.toRiemannianMetric⟩ ⟨h'.toRiemannianMetric⟩ cl' cl fun E _ r _ =>
      ⟨fun o => @Similar.ordersSubset (UnitSphere V) _ S (metricSpaceOf h') r2 E _ r _ (i' E r o),
        fun o => i E r (@Similar.ordersSubset S (metricSpaceOf h') (UnitSphere V) _ r1 E _ r _ o)⟩
  exact @ThickSphere.not_similar V _ _ J a S (metricSpaceOf g') toUnitSphere H N hN hJN
    ⟨c, hc, φ.trans toUnitSphere, fun x y => (round _ _).trans (hφ x y)⟩

end Sphere

end PhysicalMemory
