module

public import PhysicalMemory.Geometry.Minimum
public import PhysicalMemory.Geometry.Riemannian
public import PhysicalMemory.Topology.Domain

/-!
# Isomorphic orders on all events have similar spaces

Theorem 5.2 of the geometry paper. The limit field of `exists_limit_field` has no component in space. The isomorphisms
whose fields come close to it determine the distances up to one factor.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module Bundle ContDiff

section Linear

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A linear map that takes null vectors to null vectors preserves orthogonality to a timelike vector. -/
theorem apply_eq_zero_of_null {L : ℝ × E →L[ℝ] ℝ × E'} {h : E →L[ℝ] E →L[ℝ] ℝ} {h' : E' →L[ℝ] E' →L[ℝ] ℝ}
    (hsymm : ∀ v w, h v w = h w v) (hsymm' : ∀ v w, h' v w = h' w v) (hpos : ∀ v ≠ 0, 0 < h v v)
    (hnull : ∀ v, h v v = 1 → (L (1, v)).1 ^ 2 = h' (L (1, v)).2 (L (1, v)).2) {k : ℝ × E} (hk : L k = (1, 0)) {w : E}
    (hw : (L (0, w)).1 = 0) : h k.2 w = 0 := by
  let β (u u' : ℝ × E) : ℝ := (L u).1 * (L u').1 - h' (L u).2 (L u').2
  have hadd : ∀ u u' v, β (u + u') v = β u v + β u' v := fun u u' v => by
    simp only [β, map_add, Prod.fst_add, Prod.snd_add, add_apply]; ring
  have hsm : ∀ (c : ℝ) u v, β (c • u) v = c * β u v := fun c u v => by
    simp only [β, map_smul, Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul]; ring
  have hβ : ∀ u u', β u u' = β u' u := fun u u' => by simp only [β, hsymm' (L u).2]; ring
  have hadd' : ∀ u u' v, β v (u + u') = β v u + β v u' := fun u u' v => by rw [hβ, hadd, hβ u, hβ u']
  have hsm' : ∀ (c : ℝ) u v, β v (c • u) = c * β v u := fun c u v => by rw [hβ, hsm, hβ u]
  have e0 : ∀ (t : ℝ) (v : E), (t, v) = t • ((1 : ℝ), (0 : E)) + (0, v) := fun t v => by ext <;> simp
  set κ := β (1, 0) (1, 0)
  -- unit vectors
  have h1 : ∀ v, h v v = 1 → β (1, 0) (0, v) = 0 ∧ β (0, v) (0, v) = -κ := fun v hv => by
    have k1 : β (1, v) (1, v) = 0 := by simp only [β]; rw [← hnull v hv]; ring
    have k2 : β (1, -v) (1, -v) = 0 := by simp only [β]; rw [← hnull (-v) (by simp [hv])]; ring
    rw [e0 1 v, one_smul, hadd, hadd', hadd', hβ (0, v)] at k1
    rw [e0 1 (-v), one_smul, show ((0 : ℝ), -v) = (-1 : ℝ) • ((0 : ℝ), v) by simp, hadd, hadd', hadd', hsm, hsm',
      hsm, hsm', hβ (0, v)] at k2
    constructor <;> linarith
  have h2 : ∀ v, β (1, 0) (0, v) = 0 ∧ β (0, v) (0, v) = -κ * h v v := fun v => by
    by_cases hv : v = 0
    · rw [hv, show ((0 : ℝ), (0 : E)) = (0 : ℝ) • ((0 : ℝ), (0 : E)) by simp, hsm', hsm]; simp
    · obtain ⟨c, hc, hcv⟩ := exists_unit hpos hv
      obtain ⟨k1, k2⟩ := h1 _ hcv
      rw [show ((0 : ℝ), c • v) = c • ((0 : ℝ), v) by simp] at k1 k2
      rw [hsm'] at k1 k2
      rw [hsm] at k2
      simp only [map_smul, smul_apply, smul_eq_mul] at hcv
      refine ⟨(mul_eq_zero.1 k1).resolve_left hc, ?_⟩
      have : c * c * β (0, v) (0, v) = c * c * (-κ * h v v) := by linear_combination k2 + κ * hcv
      exact mul_left_cancel₀ (mul_ne_zero hc hc) this
  have h3 : ∀ v w, β (0, v) (0, w) = -κ * h v w := fun v w => by
    have k1 := (h2 (v + w)).2
    rw [show ((0 : ℝ), v + w) = (0, v) + (0, w) by simp, hadd, hadd', hadd', (h2 v).2, (h2 w).2, hβ (0, w)] at k1
    simp only [map_add, add_apply, hsymm w v] at k1
    linarith
  have hk' : k = k.1 • ((1 : ℝ), (0 : E)) + (0, k.2) := e0 k.1 k.2
  have h4 : β k k = 1 := by simp only [β, hk]; simp
  have h5 : β k (0, w) = 0 := by simp only [β, hk, hw]; simp
  have hκ : κ ≠ 0 := fun hκ => by
    rw [hk', hadd, hadd', hadd', hsm, hsm', hsm, hβ (0, k.2) (k.1 • _), hsm, (h2 k.2).1, h3] at h4
    change k.1 * (k.1 * κ) + k.1 * 0 + (k.1 * 0 + -κ * h k.2 k.2) = 1 at h4
    rw [hκ] at h4; norm_num at h4
  rw [hk', hadd, hsm, (h2 w).1, h3, mul_zero, zero_add] at h5
  exact (mul_eq_zero.1 h5).resolve_left (neg_ne_zero.2 hκ)

/-- A path of small speed does not go far. -/
theorem dist_le_of_speed {X : Type*} [MetricSpace X] {c : ℝ → X} {ε : ℝ} (hc : Continuous c)
    (h : ∀ u, ∀ δ > ε, ∀ᶠ v in 𝓝[>] u, dist (c u) (c v) ≤ δ * (v - u)) {s : ℝ} (hs : 0 ≤ s) :
    dist (c 0) (c s) ≤ ε * s := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := ε + η / (s + 1)
  have hδ : ε < δ := lt_add_of_pos_right _ (by positivity)
  have h1 : ∀ x ∈ Icc 0 s, dist (c 0) (c x) ≤ δ * x := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun x => dist (c 0) (c x)) (B' := fun _ => δ)
      (by fun_prop) (by simp) (by fun_prop) (fun x _ => ?_) (fun x hx r hr => ?_)
    · simpa using ((hasDerivAt_id x).const_mul δ).hasDerivWithinAt
    · refine (((h x δ hδ).and self_mem_nhdsWithin).mono fun v hv => ?_).frequently
      have hv' : 0 < v - x := sub_pos.2 hv.2
      rw [slope_def_field]
      refine lt_of_le_of_lt ?_ hr
      rw [div_le_iff₀ hv']
      linarith [dist_triangle (c 0) (c x) (c v), hv.1]
  refine (h1 s ⟨hs, le_rfl⟩).trans ?_
  have : η / (s + 1) * s ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [add_mul]; linarith

end Linear

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {X Y : Type} [MetricSpace X] [ChartedSpace E X] [MetricSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E) 2 X]
  [IsManifold 𝓘(ℝ, E') 2 Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E'] in
/-- The derivative of an isomorphism takes null vectors to null vectors. -/
theorem null_fderiv (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) (p : ℝ × X) (C : RayChart E p.2)
    (C' : RayChart E' (Φ p).2) {v : E} (hv : C.g (C.coord p.2) v v = 1) :
    (fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, C.coord p.2) (1, v)).1 ^ 2 =
      C'.g (C'.coord (Φ p).2) (fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, C.coord p.2) (1, v)).2
        (fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, C.coord p.2) (1, v)).2 := by
  obtain ⟨r, hr, hray⟩ := C.exists_ray
  obtain ⟨k1, k2, k3, k4, -⟩ := hray r hr le_rfl v hv
  set σ := C.ray r v
  have hs0 : (extChartAt 𝓘(ℝ, E) p.2).symm (C.coord p.2) = p.2 := C.symm_coord C.center_mem
  have hd : HasFDerivAt (inCharts E E' Φ p.2 (Φ p).2)
      (fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, C.coord p.2)) (p.1, C.coord p.2) := by
    refine ((contDiffAt_inCharts_of_contMDiff h (C.coord_target C.center_mem) ?_).differentiableAt
      two_ne_zero).hasFDerivAt
    simp only [hs0]; exact mem_extChartAt_source _
  set L := fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, C.coord p.2)
  have hc := C.hasDerivAt_ray k1 k2 (t := 0) ⟨by linarith, hr⟩
  rw [k4] at hc
  let J (s : ℝ) : ℝ × E' := inCharts E E' Φ p.2 (Φ p).2 (p.1 + s, C.coord (σ s))
  have hJ : HasDerivAt J (L (1, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := inCharts E E' Φ p.2 (Φ p).2)
      (f := fun s => (p.1 + s, C.coord (σ s))) (by simp only [add_zero, k3]; exact hd)
      (hasDerivAt_pair ((hasDerivAt_id (0 : ℝ)).const_add p.1) hc)
  have hin : ∀ s ∈ Icc (-r) r, J s = ((Φ (p.1 + s, σ s)).1, C'.coord (Φ (p.1 + s, σ s)).2) := fun s hs => by
    simp only [J, inCharts, C.symm_coord (k2 s hs)]; rfl
  have m0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hJ0 : J 0 = ((Φ p).1, C'.coord (Φ p).2) := by rw [hin 0 m0, k3, add_zero]
  have h1 := C'.tendsto_sq_dist C'.center_mem (congrArg Prod.snd hJ0) (hasDerivAt_snd' hJ)
  have h2 : Tendsto (fun s => (s⁻¹ * ((J s).1 - (Φ p).1)) ^ 2) (𝓝[≠] 0) (𝓝 ((L (1, v)).1 ^ 2)) := by
    have k := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_fst' hJ)).pow 2
    simpa only [zero_add, hJ0, smul_eq_mul] using k
  refine tendsto_nhds_unique h2 (h1.congr' ?_)
  have hcσ : ContinuousAt (fun s => (Φ (p.1 + s, σ s)).2) 0 :=
    (continuous_snd.comp Φ.continuous).continuousAt.comp (f := fun s => (p.1 + s, σ s))
      ((continuousAt_const.add continuousAt_id).prodMk
        (k1.continuousOn.continuousAt (Icc_mem_nhds (by linarith) hr)))
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), (Φ (p.1 + s, σ s)).2 ∈ ball (Φ p).2 C'.r :=
    hcσ.eventually_mem (isOpen_ball.mem_nhds (by simp only [add_zero, k3]; exact C'.center_mem))
  filter_upwards [(h3.and (Icc_mem_nhds (by linarith : -r < 0) hr)).filter_mono nhdsWithin_le_nhds] with s ⟨h4, h5⟩
  rw [hin s h5, C'.symm_coord h4, mul_pow, inv_pow, inv_mul_eq_div]
  congr 1
  -- the two events are on a light ray
  have h6 : dist p.2 (σ s) = |s| := by
    have := k1 0 m0 s h5
    rwa [k3, sub_zero] at this
  rcases le_total 0 s with hs | hs
  · have := (Φ.null p (p.1 + s, σ s)).2 (by unfold Null; simp only; rw [h6, abs_of_nonneg hs]; ring)
    unfold Null at this
    rw [this]
  · have := (Φ.null (p.1 + s, σ s) p).2 (by unfold Null; simp only; rw [dist_comm, h6, abs_of_nonpos hs]; ring)
    unfold Null at this
    rw [dist_comm, this]; ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The field of an isomorphism becomes the unit field of the time. -/
theorem fderiv_field_eq (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) (h' : ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm)
    (p : ℝ × X) : fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)
      (((Family.shift E' Y).conj Φ h h').velocity p) = (1, 0) := by
  set F := (Family.shift E' Y).conj Φ h h' with hF
  have hp : extChartAt 𝓘(ℝ, E) p.2 p.2 ∈ (extChartAt 𝓘(ℝ, E) p.2).target := mem_extChartAt_target p.2
  have hs0 : (extChartAt 𝓘(ℝ, E) p.2).symm (extChartAt 𝓘(ℝ, E) p.2 p.2) = p.2 := extChartAt_to_inv p.2
  have hd : HasFDerivAt (inCharts E E' Φ p.2 (Φ p).2)
      (fderiv ℝ (inCharts E E' Φ p.2 (Φ p).2) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2))
      (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) := by
    refine ((contDiffAt_inCharts_of_contMDiff h hp ?_).differentiableAt two_ne_zero).hasFDerivAt
    simp only [hs0]; exact mem_extChartAt_source _
  have h1 := F.hasDerivAt_field (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp
  have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s => F.local' p.2 (s, (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)))
    (by rw [F.local'_zero (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp]; exact hd) h1
  refine h2.unique ?_
  have h3 : HasDerivAt (fun s : ℝ => ((Φ p).1 + s, extChartAt 𝓘(ℝ, E') (Φ p).2 (Φ p).2)) (1, 0) 0 :=
    hasDerivAt_pair ((hasDerivAt_id (0 : ℝ)).const_add _) (hasDerivAt_const _ _)
  refine h3.congr_of_eventuallyEq ?_
  have h4 : Continuous fun s => (F.map s p).2 :=
    continuous_snd.comp (F.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), (F.map s p).2 ∈ (extChartAt 𝓘(ℝ, E) p.2).source :=
    h4.continuousAt.eventually_mem ((isOpen_extChartAt_source p.2).mem_nhds (by
      rw [F.zero]; exact mem_extChartAt_source p.2))
  filter_upwards [h5] with s hs
  have h6 : Φ (F.map s p) = OrderMap.shift Y s (Φ p) := Φ.apply_symm_apply _
  simp only [Function.comp_apply, Family.local', inCharts, hs0, (extChartAt 𝓘(ℝ, E) p.2).left_inv hs, h6,
    Prod.mk.eta, OrderMap.shift_apply]

omit [IsManifold 𝓘(ℝ, E) 2 X] [IsManifold 𝓘(ℝ, E') 2 Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The images of simultaneous events. -/
theorem OrderMap.abs_time_le (Φ : OrderMap X Y) (x y : X) :
    |(Φ (0, x)).1 - (Φ (0, y)).1| ≤ dist (Φ (0, x)).2 (Φ (0, y)).2 := by
  have key : ∀ x y, (Φ (0, x)).1 - (Φ (0, y)).1 ≤ dist (Φ (0, x)).2 (Φ (0, y)).2 := fun x y => by
    by_contra h
    have h1 : Before (Φ (0, y)) (Φ (0, x)) := by
      unfold Before; rw [dist_comm]; exact not_le.1 h
    have := ((Φ.before _ _).1 h1).lt
    exact lt_irrefl _ this
  refine abs_le.2 ⟨?_, key x y⟩
  have := key y x
  rw [dist_comm] at this
  linarith

variable (C : ∀ q : X, RayChart E q)

omit [FiniteDimensional ℝ E] in
theorem continuous_sizeAt [CompactSpace X] {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) :
    Continuous fun x => sizeAt C K (0, x) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have hq := (C q).center_mem
  have hc : ContinuousAt (fun x => (C q).coord x) q := continuousAt_extChartAt q
  have k1 : ContinuousAt (fun x => inChart q K (0, (C q).coord x)) q :=
    ContinuousAt.comp (g := inChart q K) (f := fun x => ((0 : ℝ), (C q).coord x))
      (contDiffAt_inChart hK (z := ((0 : ℝ), (C q).coord q)) ((C q).coord_target hq)).continuousAt
      (continuousAt_const.prodMk hc)
  have k2 : ContinuousAt (fun x => (C q).g ((C q).coord x)) q :=
    ContinuousAt.comp (g := (C q).g) ((C q).contDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds ((C q).near _ hq).2)) hc
  have k3 : ContinuousAt (fun x => size ((C q).g ((C q).coord x)) (inChart q K (0, (C q).coord x))) q :=
    k1.fst.abs.add ((k2.clm_apply k1.snd).clm_apply k1.snd).sqrt
  refine k3.congr ?_
  filter_upwards [ball_mem_nhds q (C q).r_pos] with x hx using (sizeAt_eq C hx K 0).symm

omit [FiniteDimensional ℝ E'] in
/-- The space component of the limit field is zero. -/
theorem limit_space_eq_zero [CompactSpace X] [CompactSpace Y] (C' : ∀ q : Y, RayChart E' q)
    (hsm : ∀ Φ : OrderMap X Y, ContMDiff (𝓔 E) (𝓔 E') 2 Φ)
    (hsm' : ∀ Φ : OrderMap X Y, ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm) {α : ℝ} {B : X → E}
    (hK : (fun p : ℝ × X => (α, B p.2)) ∈ fields E X) (hlim : ∀ ε > 0, ∃ Φ : OrderMap X Y, ∀ p,
      sizeAt C (((Family.shift E' Y).conj Φ (hsm Φ) (hsm' Φ)).velocity - fun p : ℝ × X => (α, B p.2)) p < ε) (x : X) :
    B x = 0 := by
  -- the length of the space component
  let n (x : X) : ℝ := √((C x).g ((C x).coord x) (B x) (B x))
  have hn : ∀ x, n x = sizeAt C (fun p : ℝ × X => (α, B p.2)) (0, x) - |α| := fun x => by
    simp only [n, sizeAt, size, add_sub_cancel_left]
  have hnc : Continuous n := by
    rw [funext hn]; exact (continuous_sizeAt C hK).sub continuous_const
  have hpos : ∀ x : X, ∀ v ≠ 0, 0 < (C x).g ((C x).coord x) v v := FieldSpace.form_pos C
  have hn0 : ∀ x, 0 ≤ n x := fun x => Real.sqrt_nonneg _
  by_contra hx
  have hnx : 0 < n x := Real.sqrt_pos.2 (hpos x _ hx)
  have : Nonempty X := ⟨x⟩
  -- a multiple of `n` that is large
  let D := diam (univ : Set Y)
  have hD : 0 ≤ D := diam_nonneg
  set l := (D + 1) / n x with hl
  have hl0 : 0 < l := by positivity
  obtain ⟨Φ, hΦ⟩ := hlim (1 / l) (by positivity)
  let τ (y : X) : ℝ := (Φ (0, y)).1
  have hτc : Continuous τ := continuous_fst.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hτc.add (hnc.const_mul l)).continuousOn
  have hy' : ∀ z, τ z + l * n z ≤ τ y + l * n y := fun z => hy (mem_univ z)
  have hny : 1 / l ≤ n y := by
    have h1 := hy' x
    have h2 : |τ x - τ y| ≤ D := (Φ.abs_time_le x y).trans
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
    have h3 : l * n x = D + 1 := by rw [hl]; field_simp
    have h4 := (abs_le.1 h2).1
    rw [div_le_iff₀ hl0, mul_comm]
    linarith
  have hny0 : 0 < n y := lt_of_lt_of_le (by positivity) hny
  set g := (C y).g ((C y).coord y)
  have hsymm : ∀ v w, g v w = g w v := (C y).symm_center
  have hsq : n y * n y = g (B y) (B y) := Real.mul_self_sqrt (by
    by_contra h
    have : n y = 0 := Real.sqrt_eq_zero_of_nonpos (not_le.1 h).le
    exact hny0.ne' this)
  -- the ray in the direction of the field
  set v := (n y)⁻¹ • B y with hvdef
  have hv : g v v = 1 := by
    simp only [hvdef, map_smul, smul_apply, smul_eq_mul, ← hsq]; field_simp
  have hvB : g v (B y) = n y := by
    simp only [hvdef, map_smul, smul_apply, smul_eq_mul, ← hsq]; field_simp
  obtain ⟨r, hr, hray⟩ := (C y).exists_ray
  obtain ⟨k1, k2, k3, k4, -⟩ := hray r hr le_rfl v hv
  set σ := (C y).ray r v
  have h00 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hgrow : ∀ s ∈ Ioo (-r) r, n y ≤ n (σ s) := fun s hs => by
    have h1 := (C y).pairing_eq hK k1 k2 h00 hs 0
    have hsm := k2 s (Ioo_subset_Icc_self hs)
    have h2 : inChart y (fun p : ℝ × X => (α, B p.2)) (0 + 0, (C y).coord y) = (α, B y) := by
      rw [add_zero]; exact inChart_center hK (0, y)
    simp only [RayChart.pairing, k3, k4] at h1
    rw [h2] at h1
    change α - g v (B y) = _ at h1
    rw [hvB] at h1
    set w := inChart y (fun p : ℝ × X => (α, B p.2)) (0 + s, (C y).coord (σ s)) with hw
    have h3 : w.1 = α := rfl
    have h4 := sizeAt_eq C hsm (fun p : ℝ × X => (α, B p.2)) (0 + s)
    rw [← hw, size, h3] at h4
    have h5 : n (σ s) = √((C y).g ((C y).coord (σ s)) w.2 w.2) := by
      have : sizeAt C (fun p : ℝ × X => (α, B p.2)) (0 + s, σ s) =
          sizeAt C (fun p : ℝ × X => (α, B p.2)) (0, σ s) := rfl
      rw [hn, ← this, h4, add_sub_cancel_left]
    rw [h5]
    rw [h3] at h1
    have h6 := sq_apply_le ((C y).metric.symm _ ((C y).near _ hsm).2)
      (fun v hv => (C y).form_pos ((C y).near _ hsm).2 hv) ((C y).speed_ray k1 k2 hs) w.2
    rw [show n y = (C y).g ((C y).coord (σ s)) ((C y).velocity σ s) w.2 by linarith]
    exact Real.le_sqrt_of_sq_le h6
  -- the time of the image has a maximum along the ray
  have hmax : IsLocalMax (fun s => τ (σ s)) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h00] with s hs
    have h1 := hy' (σ s)
    have h2 := mul_le_mul_of_nonneg_left (hgrow s hs) hl0.le
    rw [k3]; linarith
  have hs0 : (extChartAt 𝓘(ℝ, E) y).symm ((C y).coord y) = y := (C y).symm_coord (C y).center_mem
  have hd : HasFDerivAt (inCharts E E' Φ y (Φ (0, y)).2)
      (fderiv ℝ (inCharts E E' Φ y (Φ (0, y)).2) (0, (C y).coord y)) (0, (C y).coord y) := by
    refine ((contDiffAt_inCharts_of_contMDiff (hsm Φ) (z := ((0 : ℝ), (C y).coord y))
      ((C y).coord_target (C y).center_mem) ?_).differentiableAt two_ne_zero).hasFDerivAt
    simp only [hs0]; exact mem_extChartAt_source _
  set L := fderiv ℝ (inCharts E E' Φ y (Φ (0, y)).2) (0, (C y).coord y)
  have hc := (C y).hasDerivAt_ray k1 k2 h00
  rw [k4] at hc
  have hJ : HasDerivAt (fun s => inCharts E E' Φ y (Φ (0, y)).2 (0, (C y).coord (σ s))) (L (0, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := inCharts E E' Φ y (Φ (0, y)).2)
      (f := fun s => ((0 : ℝ), (C y).coord (σ s))) (by rw [k3]; exact hd)
      (hasDerivAt_pair (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hc)
  have hLv : (L (0, v)).1 = 0 := by
    refine hmax.hasDerivAt_eq_zero ((hasDerivAt_fst' hJ).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds h00] with s hs
    simp only [inCharts, (C y).symm_coord (k2 s (Ioo_subset_Icc_self hs))]; rfl
  set K := ((Family.shift E' Y).conj Φ (hsm Φ) (hsm' Φ)).velocity
  have h1 : g (K (0, y)).2 v = 0 :=
    apply_eq_zero_of_null hsymm (C' _).symm_center (hpos y)
      (fun v hv => null_fderiv Φ (hsm Φ) (0, y) (C y) (C' _) hv) (fderiv_field_eq Φ (hsm Φ) (hsm' Φ) (0, y)) hLv
  -- but the field is close to the limit
  have h2 := hΦ (0, y)
  have h3 := abs_sub_le_size hsymm (hpos y) hv (0, (K (0, y)).2 - B y)
  rw [map_sub, hsymm v, h1, hvB, zero_sub, zero_sub, neg_neg, abs_of_pos hny0] at h3
  have h4 : size g (0, (K (0, y)).2 - B y) ≤ sizeAt C (K - fun p : ℝ × X => (α, B p.2)) (0, y) := by
    unfold sizeAt size
    simp only [abs_zero, zero_add]
    exact le_add_of_nonneg_left (abs_nonneg _)
  linarith

omit [IsManifold 𝓘(ℝ, E') 2 Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The distances, if the field of an isomorphism is close to a constant multiple of the unit field of the time. -/
theorem abs_dist_sub_le (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) (h' : ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm)
    {α ε : ℝ} (hε : ∀ p, sizeAt C (((Family.shift E' Y).conj Φ h h').velocity - fun _ => (α, 0)) p ≤ ε) (x y : X) :
    |dist x y - α * dist (Φ (0, x)).2 (Φ (0, y)).2| ≤ 2 * ε * dist (Φ (0, x)).2 (Φ (0, y)).2 := by
  set F := (Family.shift E' Y).conj Φ h h' with hF
  have hgroup : ∀ u v p, F.map (u + v) p = F.map v (F.map u p) := fun u v p => by
    change Φ.symm (OrderMap.shift Y (u + v) (Φ p)) =
      Φ.symm (OrderMap.shift Y v (Φ (Φ.symm (OrderMap.shift Y u (Φ p)))))
    rw [Φ.apply_symm_apply]
    simp only [OrderMap.shift_apply, add_assoc]
  have key : ∀ x y, |dist x y - α * (dist (Φ (0, x)).2 (Φ (0, y)).2 + (Φ (0, y)).1 - (Φ (0, x)).1)| ≤
      2 * ε * (dist (Φ (0, x)).2 (Φ (0, y)).2 + (Φ (0, y)).1 - (Φ (0, x)).1) := by
    intro x y
    set s := dist (Φ (0, x)).2 (Φ (0, y)).2 + (Φ (0, y)).1 - (Φ (0, x)).1 with hs
    have hs0 : 0 ≤ s := by linarith [(abs_le.1 (Φ.abs_time_le x y)).2]
    let c (u : ℝ) : ℝ × X := F.map u (0, x)
    have hcc : Continuous c := F.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hc0 : c 0 = (0, x) := F.zero _
    -- the velocity of the orbit
    have hv : ∀ u, HasDerivAt (fun v => (c v).1) (F.velocity (c u)).1 u ∧
        ∀ δ > ε, ∀ᶠ v in 𝓝[>] u, dist (c u).2 (c v).2 ≤ δ * (v - u) := by
      intro u
      have hp : extChartAt 𝓘(ℝ, E) (c u).2 (c u).2 ∈ (extChartAt 𝓘(ℝ, E) (c u).2).target := mem_extChartAt_target _
      have h1 := F.hasDerivAt_field (z := ((c u).1, extChartAt 𝓘(ℝ, E) (c u).2 (c u).2)) hp
      have h0 := F.local'_zero (z := ((c u).1, extChartAt 𝓘(ℝ, E) (c u).2 (c u).2)) hp
      have h2 := (C (c u).2).eventually_local' F (C (c u).2).center_mem (c u).1
      have hsh : Tendsto (fun v => v - u) (𝓝 u) (𝓝 0) := by
        have : Tendsto (fun v => v - u) (𝓝 u) (𝓝 (u - u)) := (continuous_sub_right u).tendsto u
        rwa [sub_self] at this
      have hcu : ∀ v, F.map (v - u) (c u) = c v := fun v => by
        simp only [c]; rw [← hgroup, add_sub_cancel]
      have hsize := hε (c u)
      have hw1 : |(F.velocity (c u)).1 - α| + √((C (c u).2).g ((C (c u).2).coord (c u).2) (F.velocity (c u)).2
          (F.velocity (c u)).2) ≤ ε := by
        simpa only [sizeAt, size, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, sub_zero] using hsize
      constructor
      · have k1 : HasDerivAt (fun w => (F.map w (c u)).1) (F.velocity (c u)).1 (u - u) := by
          rw [sub_self]
          exact (hasDerivAt_fst' h1).congr_of_eventuallyEq (h2.mono fun w hw => hw.2.symm)
        exact (HasDerivAt.comp_sub_const u u k1).congr_of_eventuallyEq (.of_forall fun v => by
          beta_reduce; rw [hcu])
      · intro δ hδ
        have hεδ : √((C (c u).2).g ((C (c u).2).coord (c u).2) (F.velocity (c u)).2 (F.velocity (c u)).2) < δ := by
          linarith [abs_nonneg ((F.velocity (c u)).1 - α)]
        have hδ0 : 0 < δ := (Real.sqrt_nonneg _).trans_lt hεδ
        have k1 := (C (c u).2).tendsto_sq_dist (C (c u).2).center_mem (congrArg Prod.snd h0) (hasDerivAt_snd' h1)
        have k2 := k1.eventually_lt_const ((Real.sqrt_lt' hδ0).1 hεδ)
        have k3 : ∀ᶠ w in 𝓝[>] (0 : ℝ), dist (c u).2 (F.map w (c u)).2 ≤ δ * w := by
          have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun s hs => ne_of_gt hs
          filter_upwards [k2.filter_mono (nhdsWithin_mono (0 : ℝ) hsub),
            h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w e1 e2 e3
          have e3' : 0 < w := e3
          have e4 : dist (c u).2 (F.map w (c u)).2 ^ 2 / w ^ 2 < δ ^ 2 := by
            have := congrArg (fun z => dist (c u).2 z ^ 2 / w ^ 2) e2.1
            exact lt_of_eq_of_lt this.symm e1
          rw [div_lt_iff₀ (by positivity), ← mul_pow] at e4
          exact (pow_lt_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 e4 |>.le
        have k4 : Tendsto (fun v => v - u) (𝓝[>] u) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨hsh.mono_left nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with v hv using sub_pos.2 hv⟩
        filter_upwards [k4.eventually k3] with v hv
        rwa [hcu] at hv
    have h1 : dist (c 0).2 (c s).2 ≤ ε * s := dist_le_of_speed (continuous_snd.comp hcc) (fun u => (hv u).2) hs0
    have h2 : |(c s).1 - α * s| ≤ ε * s := by
      have k := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (c u).1 - α * u)
        (f' := fun u => (F.velocity (c u)).1 - α) (C := ε)
        (fun u _ => by
          have := (hv u).1.sub ((hasDerivAt_id u).const_mul α)
          rw [mul_one] at this
          exact this.hasDerivWithinAt)
        (fun u _ => by
          have := hε (c u)
          simp only [sizeAt, size, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, sub_zero] at this
          rw [Real.norm_eq_abs]
          exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans this)
        (left_mem_Icc.2 hs0) (right_mem_Icc.2 hs0)
      simpa only [hc0, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs0] using k
    -- the end of the orbit is on a light ray from the other event
    have h3 : dist y (c s).2 = (c s).1 := by
      have k : Null (0, y) (c s) := (Φ.null _ _).1 (by
        have : Φ (c s) = ((Φ (0, x)).1 + s, (Φ (0, x)).2) := Φ.apply_symm_apply _
        rw [this]
        unfold Null
        rw [dist_comm]; simp only [hs]; ring)
      unfold Null at k
      simpa using k
    rw [hc0] at h1
    have h4 : |dist x y - dist y (c s).2| ≤ dist x (c s).2 := by
      have := _root_.abs_dist_sub_le x (c s).2 y
      rwa [dist_comm (c s).2 y] at this
    rw [h3] at h4
    calc |dist x y - α * s| = |(dist x y - (c s).1) + ((c s).1 - α * s)| := by congr 1; ring
      _ ≤ |dist x y - (c s).1| + |(c s).1 - α * s| := abs_add_le _ _
      _ ≤ ε * s + ε * s := add_le_add (h4.trans h1) h2
      _ = 2 * ε * s := by ring
  have h1 := abs_le.1 (key x y)
  have h2 := abs_le.1 (key y x)
  rw [dist_comm y x, dist_comm (Φ (0, y)).2] at h2
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- An isomorphism of the orders gives a map that multiplies all distances by one factor. -/
theorem exists_scaling [CompactSpace X] [CompactSpace Y] [PreconnectedSpace X] [Nontrivial X] [Nontrivial E]
    (C : ∀ q : X, RayChart E q) (C' : ∀ q : Y, RayChart E' q) (h2 : 2 ≤ finrank ℝ E)
    (hdim : finrank ℝ E' = finrank ℝ E) (Φ₀ : OrderMap X Y) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : X → Y, ∀ x y, dist (f x) (f y) = c * dist x y := by
  have : Fact (2 ≤ finrank ℝ E) := ⟨h2⟩
  have hsm : ∀ Φ : OrderMap X Y, ContMDiff (𝓔 E) (𝓔 E') 2 Φ := OrderMap.contMDiff C C' h2 hdim
  have hsm' : ∀ Φ : OrderMap X Y, ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm := fun Φ =>
    OrderMap.contMDiff C' C (by rwa [hdim]) hdim.symm Φ.symm
  obtain ⟨α, B, hK, hlim⟩ := FieldSpace.exists_limit_field C hsm hsm' Φ₀
  have hB : B = 0 := funext (limit_space_eq_zero C C' hsm hsm' hK hlim)
  subst hB
  -- isomorphisms whose fields converge
  have h1 : ∀ n : ℕ, ∃ f : X → Y, ∀ x y,
      |dist x y - α * dist (f x) (f y)| ≤ 2 * (1 / ((n : ℝ) + 1)) * diam (univ : Set Y) := fun n => by
    obtain ⟨Φ, hΦ⟩ := hlim (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨fun x => (Φ (0, x)).2, fun x y => (abs_dist_sub_le C Φ (hsm Φ) (hsm' Φ) (fun p => (hΦ p).le) x y).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
      (by positivity)
  choose f hf using h1
  -- the limit along an ultrafilter
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h3 : ∀ x, ∃ y, Tendsto (fun n => f n x) 𝒰 (𝓝 y) := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun n => f n x) (by simp)
    exact ⟨y, hy⟩
  choose F hF using h3
  have h4 : ∀ x y, dist x y = α * dist (F x) (F y) := fun x y => by
    have k1 : Tendsto (fun n => dist x y - α * dist (f n x) (f n y)) 𝒰 (𝓝 (dist x y - α * dist (F x) (F y))) :=
      (((hF x).dist (hF y)).const_mul α).const_sub _
    have k2 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)) * diam (univ : Set Y)) 𝒰 (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).mul_const (diam (univ : Set Y))
      rw [mul_zero, zero_mul] at this
      exact this.mono_left (Ultrafilter.of_le _)
    exact sub_eq_zero.1 (tendsto_nhds_unique k1 (squeeze_zero_norm (fun n => hf n x y) k2))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hα : 0 < α := by
    have k := dist_pos.2 hxy
    rw [h4] at k
    exact pos_of_mul_pos_left k dist_nonneg
  exact ⟨α⁻¹, inv_pos.2 hα, F, fun x y => by rw [h4 x y, inv_mul_cancel_left₀ hα.ne']⟩

/-- Closed Riemannian manifolds with isomorphic orders on all events are similar. -/
theorem similar_of_order {d : ℕ} (h2 : 2 ≤ d) {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [RiemannianBundle (fun y : Y => TangentSpace (𝓡 d) y)]
    (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian d Y)
    (h : ∃ Φ : ℝ × X ≃ ℝ × Y, ∀ p q, Before p q ↔ Before (Φ p) (Φ q)) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, dist (f x) (f y) = c * dist x y := by
  have := hX.connected
  have := hY.connected
  have := hX.compact
  have := hY.compact
  have := hX.manifold
  have := hY.manifold
  have := hX.distance
  have := hY.distance
  have := hX.smooth
  have := hY.smooth
  have : IsManifold (𝓡 d) 2 X := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have : IsManifold (𝓡 d) 2 Y := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have : Nontrivial X := nontrivial_of_chartedSpace (d := d) (by omega)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨c, hc, f, hf⟩ := exists_scaling (E := EuclideanSpace ℝ (Fin d)) (E' := EuclideanSpace ℝ (Fin d))
    (fun q : X => (exists_rayChart q).choose) (fun q : Y => (exists_rayChart q).choose) (by omega) rfl
    { toEquiv := Φ, before := fun p q => (hΦ p q).symm }
  have hinj : Function.Injective f := fun x y hxy => by
    have k := hf x y
    rw [hxy, dist_self] at k
    exact dist_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left hc.ne')
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨c, hc.le⟩) fun x y => (hf x y).le).continuous
  exact ⟨c, hc, Equiv.ofBijective f ⟨hinj, surjective_of_injective d hcont hinj⟩, hf⟩

end PhysicalMemory
