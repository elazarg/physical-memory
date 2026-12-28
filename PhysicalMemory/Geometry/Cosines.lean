module

public import PhysicalMemory.Geometry.CurvatureOfWaves
public import PhysicalMemory.Geometry.Radial
public import PhysicalMemory.Geometry.Ray
public import PhysicalMemory.Geometry.Trig

/-!
# The law of cosines in small balls

In a closed space of constant curvature `k` the function `vs k (dist w ·)` satisfies `h'' = 1 - k h` along the rays in
a small ball around `w`. This is statement (L) in Section 5 of `notes/CUTPOINTS.md`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module ContDiff Bundle

/-! ### The equation -/

/-- `h` satisfies `h'' = 1 - k h`, in terms of the solutions. -/
def Lawful (k : ℝ) (h : ℝ → ℝ) (s : Set ℝ) : Prop := ∃ α β : ℝ, ∀ t ∈ s, h t = α * cs k t + β * sn k t + vs k t

variable {k : ℝ}

theorem Lawful.mono {h : ℝ → ℝ} {s s' : Set ℝ} (H : Lawful k h s) (hs : s' ⊆ s) : Lawful k h s' := by
  obtain ⟨α, β, h1⟩ := H
  exact ⟨α, β, fun t ht => h1 t (hs ht)⟩

theorem Lawful.congr {h h' : ℝ → ℝ} {s : Set ℝ} (H : Lawful k h s) (hs : EqOn h' h s) : Lawful k h' s := by
  obtain ⟨α, β, h1⟩ := H
  exact ⟨α, β, fun t ht => (hs ht).trans (h1 t ht)⟩

/-- The square of the distance on a line, in the curvature `k`. -/
theorem lawful_vs (t₀ : ℝ) (s : Set ℝ) : Lawful k (fun t => vs k (t - t₀)) s := by
  refine ⟨vs k t₀, -sn k t₀, fun t _ => ?_⟩
  change vs k (t - t₀) = _
  rw [vs_sub, cs_eq]; ring

theorem lawful_of_hasDerivAt {h h' : ℝ → ℝ} {a b : ℝ} (h1 : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t)
    (h2 : ∀ t ∈ Ioo a b, HasDerivAt h' (1 - k * h t) t) : Lawful k h (Ioo a b) := by
  rcases (Ioo a b).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · exact ⟨0, 0, by simp [he]⟩
  -- two quantities that do not change
  set u := fun t => h t - vs k t with hu
  set u' := fun t => h' t - sn k t with hu'
  have k1 : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t := fun t ht => (h1 t ht).sub (hasDerivAt_vs t)
  have k2 : ∀ t ∈ Ioo a b, HasDerivAt u' (-k * u t) t := fun t ht =>
    ((h2 t ht).sub (hasDerivAt_sn t)).congr_deriv (by rw [cs_eq]; simp only [hu]; ring)
  have const : ∀ F : ℝ → ℝ, (∀ t ∈ Ioo a b, HasDerivAt F 0 t) → ∀ t ∈ Ioo a b, F t = F c := fun F hF t ht =>
    (convex_Ioo a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hs]
        exact (hF s hs).hasFDerivAt.fderiv.trans (by ext; simp)) ht hc
  have e1 := const (fun t => u t * cs k t - u' t * sn k t) fun t ht =>
    (((k1 t ht).mul (hasDerivAt_cs t)).sub ((k2 t ht).mul (hasDerivAt_sn t))).congr_deriv (by ring)
  have e2 := const (fun t => u' t * cs k t + k * (u t * sn k t)) fun t ht =>
    (((k2 t ht).mul (hasDerivAt_cs t)).add (((k1 t ht).mul (hasDerivAt_sn t)).const_mul k)).congr_deriv (by ring)
  refine ⟨u c * cs k c - u' c * sn k c, u' c * cs k c + k * (u c * sn k c), fun t ht => ?_⟩
  have a1 := e1 t ht
  have a2 := e2 t ht
  have a3 : cs k t ^ 2 + k * sn k t ^ 2 = 1 := by rw [cs_eq, sq_sn]; ring
  have a4 : h t = u t + vs k t := by simp [hu]
  rw [a4, ← a1, ← a2]
  linear_combination (-u t) * a3

theorem Lawful.closure {h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn h (Icc a b))
    (H : Lawful k h (Ioo a b)) : Lawful k h (Icc a b) := by
  obtain ⟨α, β, h1⟩ := H
  refine ⟨α, β, ?_⟩
  have h2 : Continuous fun t => α * cs k t + β * sn k t + vs k t :=
    ((continuous_const.mul contDiff_cs.continuous).add (continuous_const.mul contDiff_sn.continuous)).add
      contDiff_vs.continuous
  have h3 : EqOn h (fun t => α * cs k t + β * sn k t + vs k t) (Ioo a b) := h1
  exact h3.of_subset_closure hc h2.continuousOn Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

/-! ### Rays as geodesics -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem LocalMetric.hasDerivAt_velocity {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {o : E} {R K : ℝ} {γ p : ℝ → E} {ℓ : ℝ} (H : LocalMetric D g g' o R K)
    (hg : ContDiffOn ℝ 2 g (ball o R)) (hγ : IsShortest D o R γ ℓ) (hp : Continuous p)
    (hd : ∀ t, HasDerivAt γ (p t) t) {t : ℝ} (ht : t ∈ Ioo 0 ℓ) :
    HasDerivAt p (-christoffel g (γ t) (p t) (p t)) t := by
  have hm := hγ.mem t (Ioo_subset_Icc_self ht)
  have hpos : ∀ v, v ≠ 0 → 0 < g (γ t) v v := fun v hv => by
    have h1 := H.lower _ hm v
    have h2 : 0 < ‖v‖ ^ 2 := by positivity
    exact pos_of_mul_pos_right (h2.trans_le h1) (zero_le_one.trans H.one_le)
  have h1 : HasDerivAt p (deriv p t) t := by
    have k1 := (((H.contDiffOn_path hg hγ hp hd).fderiv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).contDiffAt
      (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero
    have k2 : p = fun s => fderiv ℝ γ s 1 := funext fun s => by
      rw [(hd s).hasFDerivAt.fderiv]; simp
    have k3 : DifferentiableAt ℝ p t := by
      rw [k2]; exact k1.clm_apply (differentiableAt_const _)
    exact k3.hasDerivAt
  have hfd : fderiv ℝ g (γ t) = g' (γ t) := (H.hasFDerivAt _ hm).fderiv
  have key : ∀ v, g (γ t) (deriv p t) v = -g (γ t) (christoffel g (γ t) (p t) (p t)) v := fun v => by
    have a1 : HasDerivAt (fun s => 2 * g (γ s) (p s) v)
        (2 * (g' (γ t) (p t) (p t) v + g (γ t) (deriv p t) v)) t := by
      have k1 := ((H.hasFDerivAt _ hm).comp_hasDerivAt t (hd t)).clm_apply h1
      refine ((k1.clm_apply (hasDerivAt_const t v)).const_mul 2).congr_deriv ?_
      simp
    have a2 : HasDerivAt (fun s => 2 * g (γ s) (p s) v) (g' (γ t) v (p t) (p t)) t :=
      H.hasDerivAt_momentum hγ hp hd v ht
    have a3 := a1.unique a2
    rw [apply_christoffel hpos, hfd]
    linarith
  have h2 : deriv p t = -christoffel g (γ t) (p t) (p t) := by
    by_contra hne
    refine (hpos _ (sub_ne_zero.2 hne)).ne' ?_
    have k1 := key (deriv p t - -christoffel g (γ t) (p t) (p t))
    rw [map_sub (g (γ t)), sub_apply, k1, map_neg (g (γ t)), neg_apply, sub_self]
  rwa [h2] at h1

namespace RayChart

variable {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q)

/-- A ray satisfies the equation of geodesics. -/
theorem hasDerivAt_velocity {σ : ℝ → X} {a b t : ℝ} (hσ : IsRay σ a b) (hm : ∀ s ∈ Icc a b, σ s ∈ ball q C.r)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (C.velocity σ) (-christoffel C.g (C.coord (σ t)) (C.velocity σ t) (C.velocity σ t)) t := by
  have hab := ht.1.trans ht.2
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := C.exists_path hσ hab hm
  have hv : ∀ s ∈ Ioo a b, C.velocity σ s = p (s - a) := fun s hs =>
    C.velocity_eq hab h3 h4 (Ioo_subset_Icc_self hs) (C.hasDerivAt_ray hσ hm hs)
  have k1 := (C.metric.hasDerivAt_velocity C.contDiffOn h1 h2 h3 (t := t - a)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_sub_const t a
  rw [hv t ht, h4 t (Ioo_subset_Icc_self ht)]
  refine k1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hv s hs

/-- The position `x` times the final velocity of the shortest path from `a` to `x`, half the gradient of the square of
the distance. -/
noncomputable def pull (a x : E) : E := (2 : ℝ) • C.S (C.e.symm (a, x)) last

/-- The distance in the chart. -/
noncomputable def chartDist (_ : RayChart E q) (a x : E) : ℝ :=
  dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm x)

/-- The points at which the distance from `a` is smooth. -/
def domain (a : E) : Set E := {x | (a, x) ∈ C.e.target ∧ x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R ∧ x ≠ a}

/-- The gradient of `vs k (dist a ·)`. -/
noncomputable def field (k : ℝ) (a x : E) : E := (sn k (C.chartDist a x) / C.chartDist a x) • C.pull a x

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_pull {a x : E} (h : (a, x) ∈ C.e.target) : ContDiffAt ℝ 5 (C.pull a) x := by
  have k1 : ContDiffAt ℝ 5 (fun y => C.e.symm (a, y)) x :=
    ((C.segments_high.contDiffOn_symm.contDiffAt (C.e.open_target.mem_nhds h))).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  have k2 : ContDiffAt ℝ 5 (fun y => C.S (C.e.symm (a, y))) x :=
    ContDiffAt.comp (g := C.S) (f := fun y => C.e.symm (a, y)) x
      (C.segments_high.contDiffOn_velocity.contDiffAt (C.e.open_source.mem_nhds (C.e.map_target h))) k1
  exact ((ContinuousMap.evalCLM (M := E) ℝ last).contDiff.contDiffAt.comp x k2).const_smul (2 : ℝ)

omit [FiniteDimensional ℝ E] in
theorem chartDist_pos {a x : E} (ha : a ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) (hx : x ∈ C.domain a) :
    0 < C.chartDist a x :=
  dist_pos.2 fun h => hx.2.2 ((extChartAt 𝓘(ℝ, E) q).symm.injOn (C.subset ha) (C.subset hx.2.1) h).symm

omit [FiniteDimensional ℝ E] in
/-- The gradient of the distance. -/
theorem hasFDerivAt_chartDist {a x : E} (ha : a ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) (hx : x ∈ C.domain a) :
    HasFDerivAt (C.chartDist a) ((C.chartDist a x)⁻¹ • C.g x (C.pull a x)) x := by
  have h0 := C.chartDist_pos ha hx
  have k1 := C.segments.hasFDerivAt_sq_dist C.metric C.contDiffOn hx.1 ha
  have k2 : HasFDerivAt (fun y => C.chartDist a y ^ 2) ((2 : ℝ) • C.g x (C.pull a x)) x := by
    refine (k1.comp x ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))).congr_fderiv ?_
    ext v
    simp [Segments.sqDeriv, pull]
    ring
  have k3 := k2.sqrt (by positivity)
  refine (k3.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
  · exact (Real.sqrt_sq dist_nonneg).symm
  · rw [Real.sqrt_sq h0.le, smul_smul]; congr 1; field_simp

omit [FiniteDimensional ℝ E] in
theorem pull_sq {a x : E} (hx : x ∈ C.domain a) : C.g x (C.pull a x) (C.pull a x) = C.chartDist a x ^ 2 := by
  have hv := C.e.map_target hx.1
  have he := C.e.right_inv hx.1
  have k1 := C.segments.speed C.metric hv (by rw [he]; exact hx.2.2.symm) (t := 1) (by norm_num)
  have k2 : position C.S (C.e.symm (a, x)) 1 = x := by
    have := congrArg Prod.snd ((C.segments.apply _ hv).symm.trans he)
    exact this
  rw [he, k2, show extend (C.S (C.e.symm (a, x))) 1 = C.S (C.e.symm (a, x)) last from extend_coe _ last] at k1
  simp only [pull, map_smul, smul_apply, smul_eq_mul]
  exact Eq.trans (by ring) k1

omit [FiniteDimensional ℝ E] in
theorem isOpen_domain (a : E) : IsOpen (C.domain a) :=
  (C.e.open_target.preimage (by fun_prop : Continuous fun x => (a, x))).inter
    (isOpen_ball.inter isOpen_compl_singleton)

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The distance from a point gives a radial field for every choice of model curvature `k`. -/
theorem radialField (hg : IsForm q C.g) {a : E} (ha : a ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R)
    {U : Set E} (hU : IsOpen U) :
    RadialField C.g (christoffel C.g) k (fun x => vs k (C.chartDist a x)) (C.field k a) (C.domain a ∩ U) := by
  have hL := C.leviCivita hg
  have hb : ∀ x ∈ C.domain a ∩ U, x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := fun x hx => hx.1.2.1
  refine ⟨(C.isOpen_domain a).inter hU, ⟨fun x hx => hL.symm x (hb x hx), fun x hx => hL.pos x (hb x hx),
    fun x hx => hL.torsion x (hb x hx), fun x hx => hL.metric x (hb x hx), fun x hx => hL.compatible x (hb x hx)⟩,
    fun x hx => C.differentiableAt_christoffel hg (hb x hx), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h0 := C.chartDist_pos ha hx.1
    have k1 : ContDiffAt ℝ 2 (fun y => C.chartDist a y ^ 2) x :=
      ((C.segments.contDiffOn_sq_dist C.metric C.contDiffOn).contDiffAt
        ((C.e.open_target.inter (isOpen_ball.prod isOpen_ball)).mem_nhds ⟨hx.1.1, ha, hx.1.2.1⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    have k2 : ContDiffAt ℝ 2 (C.chartDist a) x := by
      refine (k1.sqrt (by positivity)).congr_of_eventuallyEq (.of_forall fun y => ?_)
      exact (Real.sqrt_sq dist_nonneg).symm
    exact ((((contDiff_sn.of_le le_top).contDiffAt.comp x k2).div k2 h0.ne').smul
      ((C.contDiffAt_pull hx.1.1).of_le (by norm_num))).contDiffWithinAt
  · have h0 := C.chartDist_pos ha hx.1
    refine ((hasDerivAt_vs _).comp_hasFDerivAt x (C.hasFDerivAt_chartDist ha hx.1)).congr_fderiv ?_
    rw [field, map_smul, smul_smul]; rfl
  · have h0 := C.chartDist_pos ha hx.1
    simp only [field, map_smul, smul_apply, smul_eq_mul]
    rw [C.pull_sq hx.1, ← sq_sn]
    field_simp

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
/-- On a ray from `σ 0` the field `pull` is the velocity times the length. -/
theorem pull_ray {σ : ℝ → X} {b₀ b t : ℝ} (hσ : IsRay σ b₀ b) (hm : ∀ s ∈ Icc b₀ b, σ s ∈ ball q C.r) (h0 : b₀ < 0)
    (ht : 0 < t) (htb : t < b) : C.pull (C.coord (σ 0)) (C.coord (σ t)) = t • C.velocity σ t := by
  have m0 : (0 : ℝ) ∈ Ioo b₀ b := ⟨h0, ht.trans htb⟩
  have m1 : t ∈ Ioo b₀ b := ⟨h0.trans ht, htb⟩
  rw [← (C.velocity_ends hσ hm m0 m1 ht).2, Segments.lastVelocity, C.symm_coord (hm _ (Ioo_subset_Icc_self m0)),
    C.symm_coord (hm _ (Ioo_subset_Icc_self m1)), hσ 0 (Ioo_subset_Icc_self m0) t (Ioo_subset_Icc_self m1), sub_zero,
    abs_of_pos ht, smul_smul, pull]
  congr 1; field_simp

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
/-- The derivative of `pull` at the centre is the identity. -/
theorem exists_fderiv_pull : ∃ r₀ > 0, ∀ w ∈ ball q r₀,
    fderiv ℝ (C.pull (C.coord w)) (C.coord w) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨r₀, h0, hray⟩ := C.exists_rayFrom
  refine ⟨min r₀ C.r, lt_min h0 C.r_pos, fun w hw => ?_⟩
  have hw0 := ball_subset_ball (min_le_left _ _) hw
  have hw1 := ball_subset_ball (min_le_right _ _) hw
  have hd := ((C.contDiffAt_pull (C.near₂ w hw1 w hw1)).differentiableAt (by norm_num)).hasFDerivAt
  have hP : C.pull (C.coord w) (C.coord w) = 0 := by
    have k1 := C.e.map_target (C.near₂ w hw1 w hw1)
    have k2 := C.e.right_inv (C.near₂ w hw1 w hw1)
    have k3 := (C.segments.rest _ k1 (by rw [k2])).2
    change (2 : ℝ) • C.S (C.e.symm (C.coord w, C.coord w)) last = 0
    have k4 : C.S (C.e.symm (C.coord w, C.coord w)) = 0 := k3
    rw [k4]; simp
  have key : ∀ v, C.g (C.coord w) v v = 1 → fderiv ℝ (C.pull (C.coord w)) (C.coord w) v = v := fun v hv => by
    obtain ⟨a1, a2, a3, a4, -⟩ := hray w hw0 r₀ h0 le_rfl v hv
    set σ := C.rayFrom w r₀ v
    have m0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, h0⟩
    have b1 := C.hasDerivAt_ray a1 a2 m0
    rw [a4] at b1
    have b2 : HasDerivAt (fun t => C.pull (C.coord w) (C.coord (σ t)))
        (fderiv ℝ (C.pull (C.coord w)) (C.coord w) v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := C.pull (C.coord w)) 0 (by rw [a3]; exact hd) b1
    have b3 := b2.tendsto_slope_zero_right
    have b4 : Tendsto (C.velocity σ) (𝓝[>] 0) (𝓝 v) := by
      have := (C.hasDerivAt_velocity a1 a2 m0).continuousAt.tendsto
      rw [a4] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (b3.congr' ?_) b4
    filter_upwards [Ioo_mem_nhdsGT h0] with t ht
    have := C.pull_ray a1 a2 (by linarith) ht.1 ht.2
    rw [a3] at this
    rw [zero_add, a3, hP, sub_zero, this, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  have hp : 0 < C.g (C.coord w) v v := C.form_pos (C.near w hw1).2 hv
  have hs := Real.sqrt_pos.2 hp
  have k := key ((√(C.g (C.coord w) v v))⁻¹ • v) (by
    simp only [map_smul, smul_apply, smul_eq_mul]
    have := Real.sq_sqrt hp.le
    field_simp
    exact this.symm)
  rw [map_smul] at k
  exact smul_right_injective E (inv_pos.2 hs).ne' k

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [FiniteDimensional ℝ E] in
/-- The defect of the law of cosines at a point `x`, where `pull` is `t` times the unit vector `u`. -/
theorem defect_eq {a x u : E} {t : ℝ} (ha : a ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) (hx : x ∈ C.domain a)
    (ht : C.chartDist a x = t) (hu : C.pull a x = t • u) :
    RadialField.defect (christoffel C.g) k (fun x => vs k (C.chartDist a x)) (C.field k a) x =
      (sn k t / t) • (fderiv ℝ (C.pull a) x - .id ℝ E) + t • (sn k t / t) • (christoffel C.g x).flip u +
        (sn k t / t - cs k t) • (.id ℝ E - (C.g x u).smulRight u) := by
  have h0 := C.chartDist_pos ha hx
  rw [ht] at h0
  have k0 := C.hasFDerivAt_chartDist ha hx
  have k1 := ((hasDerivAt_sn (k := k) _).comp_hasFDerivAt x k0).mul
    ((hasDerivAt_inv (by rw [ht]; exact h0.ne')).comp_hasFDerivAt x k0)
  have k2 := ((C.contDiffAt_pull hx.1).differentiableAt (by norm_num)).hasFDerivAt
  have k3 : HasFDerivAt (C.field k a) _ x := k1.smul k2
  ext v
  simp only [RadialField.defect, RadialField.cov, k3.fderiv, ht, hu, field, ← cs_eq]
  simp [ht]
  have h1 := h0.ne'
  match_scalars <;> field_simp <;> ring

omit [FiniteDimensional ℝ E] in
theorem isBigO_sn : (fun t => sn k t / t - 1) =O[𝓝[>] (0 : ℝ)] fun t => t := by
  obtain ⟨M, hM, h⟩ := exists_taylor_bound (f := sn k) (b := 0) (contDiff_sn.of_le le_top).contDiffAt
  have h1 : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
  refine .of_bound M ?_
  filter_upwards [h1.eventually h, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have e : fderiv ℝ (sn k) 0 t = t := by
    rw [(hasDerivAt_sn (k := k) 0).hasFDerivAt.fderiv]; simp
  simp only [sn_zero, sub_zero, e, Real.norm_eq_abs, abs_of_pos ht0] at ht ⊢
  have e2 : sn k t / t - 1 = (sn k t - t) / t := by field_simp
  rw [e2, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  linarith

/-- Close to the centre of the distance the defect is small. -/
theorem eventually_defect_le {w : X} (hw : w ∈ ball q C.r)
    (hw' : fderiv ℝ (C.pull (C.coord w)) (C.coord w) = .id ℝ E) (hg : IsForm q C.g) {σ : ℝ → X} {b₀ b : ℝ}
    (hσ : IsRay σ b₀ b) (hm : ∀ s ∈ Icc b₀ b, σ s ∈ ball q C.r) (h0 : b₀ < 0) (hb : 0 < b) (hσ0 : σ 0 = w) :
    ∃ M, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖RadialField.defect (christoffel C.g) k (fun x => vs k (C.chartDist (C.coord w) x))
      (C.field k (C.coord w)) (C.coord (σ t))‖ ≤ M * |sn k t| ∧
        ‖christoffel C.g (C.coord (σ t)) (C.velocity σ t)‖ ≤ M := by
  have m0 : (0 : ℝ) ∈ Ioo b₀ b := ⟨h0, hb⟩
  have hx0 : C.coord w ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := (C.near w hw).2
  -- the continuity of the terms
  have c1 := C.hasDerivAt_ray hσ hm m0
  have c2 := (C.hasDerivAt_velocity hσ hm m0).continuousAt
  have c3 : ContinuousAt (fun t => christoffel C.g (C.coord (σ t))) 0 :=
    ContinuousAt.comp (g := christoffel C.g) (f := fun t => C.coord (σ t))
      (by rw [hσ0]; exact (C.differentiableAt_christoffel hg hx0).continuousAt) c1.continuousAt
  have c4 : ContinuousAt (fun t => C.g (C.coord (σ t))) 0 :=
    ContinuousAt.comp (g := C.g) (f := fun t => C.coord (σ t))
      (by rw [hσ0]; exact (C.metric.hasFDerivAt _ hx0).continuousAt) c1.continuousAt
  have c5 : HasDerivAt (fun t => fderiv ℝ (C.pull (C.coord w)) (C.coord (σ t)))
      (fderiv ℝ (fderiv ℝ (C.pull (C.coord w))) (C.coord w) (C.velocity σ 0)) 0 := by
    have k1 : DifferentiableAt ℝ (fderiv ℝ (C.pull (C.coord w))) (C.coord w) :=
      ((C.contDiffAt_pull (C.near₂ w hw w hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (C.pull (C.coord w))) 0
      (by rw [hσ0]; exact k1.hasFDerivAt) c1
  have bdd : ∀ {G : Type} [NormedAddCommGroup G] {f : ℝ → G}, ContinuousAt f 0 →
      f =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := fun hf => (hf.isBigO_one ℝ).mono nhdsWithin_le_nhds
  -- the terms of the defect
  have d1 : (fun t => sn k t / t) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
    have k1 : (fun t : ℝ => t) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := bdd continuousAt_id
    have k2 := ((isBigO_sn (k := k)).trans k1).add (Asymptotics.isBigO_refl (fun _ : ℝ => (1 : ℝ)) _)
    exact k2.congr_left fun t => by ring
  have d2 : (fun t => sn k t / t - cs k t) =O[𝓝[>] (0 : ℝ)] fun t => t := by
    have k1 : (fun t => cs k t - 1) =O[𝓝[>] (0 : ℝ)] fun t => t := by
      have := (hasDerivAt_cs (k := k) 0).isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact (isBigO_sn.sub k1).congr_left fun t => by ring
  have d3 : (fun t => fderiv ℝ (C.pull (C.coord w)) (C.coord (σ t)) - .id ℝ E) =O[𝓝[>] (0 : ℝ)] fun t => t := by
    have := c5.isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hσ0, hw'] using this
  have d4 : (fun t => (christoffel C.g (C.coord (σ t))).flip (C.velocity σ t)) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
    refine bdd (ContinuousAt.clm_apply ?_ c2)
    exact ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.continuousAt).comp c3
  have d5 : (fun t => .id ℝ E - (C.g (C.coord (σ t)) (C.velocity σ t)).smulRight (C.velocity σ t)) =O[𝓝[>] (0 : ℝ)]
      fun _ => (1 : ℝ) := by
    refine (bdd continuousAt_const).sub (Asymptotics.isBigO_norm_left.1 ?_)
    simp only [ContinuousLinearMap.norm_smulRight_apply]
    exact ((bdd (c4.clm_apply c2)).norm_left.mul (bdd c2).norm_left).congr_right fun _ => one_mul 1
  have d6 : (fun t => christoffel C.g (C.coord (σ t)) (C.velocity σ t)) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) :=
    bdd (c3.clm_apply c2)
  have id' : (fun t : ℝ => t) =O[𝓝[>] (0 : ℝ)] fun t => t := Asymptotics.isBigO_refl _ _
  have e1 := (((d1.smul d3).congr_right (g₂ := fun t => t) fun t => by simp).add
    ((id'.smul (d1.smul d4)).congr_right (g₂ := fun t => t) fun t => by simp)).add
    ((d2.smul d5).congr_right (g₂ := fun t => t) fun t => by simp)
  -- the length is comparable to the sine
  have d7 : (fun t : ℝ => t) =O[𝓝[>] (0 : ℝ)] sn k := by
    refine .of_bound 2 ?_
    have k1 : Tendsto (fun t => sn k t / t - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      isBigO_sn.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [k1.eventually (Ioi_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)), self_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have ht : -(1 / 2) < sn k t / t - 1 := ht
    have k2 : t / 2 < sn k t := by
      have : 1 / 2 < sn k t / t := by linarith
      rw [lt_div_iff₀ ht0] at this; linarith
    rw [Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (by linarith)]; linarith
  obtain ⟨M₁, h1⟩ := (e1.trans d7).bound
  obtain ⟨M₂, h2⟩ := d6.bound
  refine ⟨max M₁ M₂, ?_⟩
  filter_upwards [h1, h2, Ioo_mem_nhdsGT hb] with t k1 k2 ht
  have m1 : t ∈ Ioo b₀ b := ⟨h0.trans ht.1, ht.2⟩
  have hd : dist w (σ t) = t := by
    rw [← hσ0, hσ 0 (Ioo_subset_Icc_self m0) t (Ioo_subset_Icc_self m1), sub_zero, abs_of_pos ht.1]
  have hx : C.coord (σ t) ∈ C.domain (C.coord w) := by
    have hmt := hm t (Ioo_subset_Icc_self m1)
    refine ⟨C.near₂ w hw _ hmt, (C.near _ hmt).2, fun e => ?_⟩
    rw [C.coord_inj hmt hw e, dist_self] at hd
    exact ht.1.ne hd
  have hu := C.pull_ray hσ hm h0 ht.1 ht.2
  rw [hσ0] at hu
  constructor
  · rw [C.defect_eq hx0 hx (t := t) (by
      rw [chartDist, C.symm_coord hw, C.symm_coord (hm t (Ioo_subset_Icc_self m1)), hd]) hu]
    exact k1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [norm_one, mul_one] at k2
    exact k2.trans (le_max_right _ _)

/-- Transfer a radial estimate to all distinct pairs of points in a small ball.
The bounds near the start of each ray come from smoothness of the pull map. -/
theorem exists_defect_of_radial (hg : IsForm q C.g) {U : Set E} (hU : IsOpen U) (hqU : C.coord q ∈ U)
    (P : E → (E →L[ℝ] E) → Prop)
    (estimate : ∀ {f : E → ℝ} {V : E → E} {W : Set E}, RadialField C.g (christoffel C.g) k f V W →
      W ⊆ U → ∀ {c c' : ℝ → E} {ℓ M : ℝ},
        (∀ t ∈ Ioc 0 ℓ, HasDerivAt c (c' t) t) →
        (∀ t ∈ Ioc 0 ℓ, c t ∈ W) → (∀ t ∈ Ioc 0 ℓ, V (c t) = sn k t • c' t) →
        (∀ t ∈ Ioc 0 ℓ, HasDerivAt (sn k) (1 - k * f (c t)) t) → Tendsto (sn k) (𝓝[>] 0) (𝓝 0) →
        (∀ t ∈ Ioc 0 ℓ, 0 < sn k t ∧ 1/2 ≤ cs k t) → ContinuousOn c' (Ioc 0 ℓ) →
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ‖RadialField.defect (christoffel C.g) k f V (c t)‖ ≤ M * |sn k t| ∧
          ‖christoffel C.g (c t) (c' t)‖ ≤ M) → ∀ {t : ℝ}, t ∈ Ioc 0 ℓ →
        P (c t) (RadialField.defect (christoffel C.g) k f V (c t))) :
    ∃ r > 0, r ≤ C.r ∧ ∀ w ∈ ball q r, ∀ x ∈ ball q r, w ≠ x → C.coord x ∈ C.domain (C.coord w) ∩ U ∧
      P (C.coord x) (RadialField.defect (christoffel C.g) k (fun x => vs k (C.chartDist (C.coord w) x))
        (C.field k (C.coord w)) (C.coord x)) := by
  obtain ⟨r₁, h1, h1', hthrough⟩ := C.exists_through
  obtain ⟨r₂, h2, hpull⟩ := C.exists_fderiv_pull
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < sn k t ∧ 1/2 ≤ cs k t := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hπ := (ht.const_mul (√k)).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
    have hcs := (((contDiff_cs (k := k)).continuous.tendsto 0).comp ht).eventually
      (lt_mem_nhds (show 1/2 < cs k 0 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hπ, hcs] with t ht ha hb
    exact ⟨sn_pos ⟨ht, fun _ => ha⟩, le_of_lt hb⟩
  obtain ⟨δ, hδ, hshort⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  have hcq : ContinuousAt C.coord q := continuousAt_extChartAt q
  obtain ⟨r₃, h4, h5⟩ := Metric.mem_nhds_iff.1 (hcq.preimage_mem_nhds (hU.mem_nhds hqU))
  refine ⟨min (min r₁ (r₃ / 3)) (min r₂ (δ / 2)),
    lt_min (lt_min h1 (by positivity)) (lt_min h2 (half_pos hδ)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans h1',
    fun w hw x hx hne => ?_⟩
  have hw1 := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw
  have hw2 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw
  have hw3 : dist w q < _ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw
  have hw4 : dist w q < _ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
  have hx1 := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hx3 : dist x q < _ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
  have hx4 : dist x q < _ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hwr := ball_subset_ball h1' hw1
  obtain ⟨σ, a1, a2, a3, a4, a5⟩ := hthrough w hw1 x hx1 hne
  set d := dist w x with hd
  have hd0 : 0 < d := dist_pos.2 hne
  have mem : ∀ t ∈ Ioc 0 d, t ∈ Ioo (-(2 * r₁)) (d + 2 * r₁) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m0 : (0 : ℝ) ∈ Icc (-(2 * r₁)) (d + 2 * r₁) := ⟨by linarith, by linarith⟩
  have hdist : ∀ t ∈ Ioc 0 d, dist w (σ t) = t := fun t ht => by
    rw [← a3, a1 0 m0 t (Ioo_subset_Icc_self (mem t ht)), sub_zero, abs_of_pos ht.1]
  have hx0 : C.coord w ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := (C.near w hwr).2
  have hdom : ∀ t ∈ Ioc 0 d, C.coord (σ t) ∈ C.domain (C.coord w) ∩ U := fun t ht => by
    have hmt := a2 t (Ioo_subset_Icc_self (mem t ht))
    have := hdist t ht
    refine ⟨⟨C.near₂ w hwr _ hmt, (C.near _ hmt).2, fun e => ?_⟩, h5 ?_⟩
    · rw [C.coord_inj hmt hwr e, dist_self] at this
      exact ht.1.ne this
    · have k1 := dist_triangle (σ t) w q
      rw [dist_comm (σ t) w, this] at k1
      rw [mem_ball]; linarith [ht.2, dist_triangle_right w x q]
  have hcd : ∀ t ∈ Ioc 0 d, C.chartDist (C.coord w) (C.coord (σ t)) = t := fun t ht => by
    rw [chartDist, C.symm_coord hwr, C.symm_coord (a2 t (Ioo_subset_Icc_self (mem t ht))), hdist t ht]
  have hF := C.radialField (k := k) hg hx0 hU
  obtain ⟨M, hM⟩ := C.eventually_defect_le (k := k) hwr (hpull w hw2) hg a1 a2 (by linarith) (by linarith) a3
  have md : d ∈ Ioc 0 d := ⟨hd0, le_rfl⟩
  have key := estimate hF (fun _ hx => hx.2) (c := fun t => C.coord (σ t)) (c' := C.velocity σ) (ℓ := d)
    (M := M) (fun t ht => C.hasDerivAt_ray a1 a2 (mem t ht)) hdom (fun t ht => by
      have := C.pull_ray a1 a2 (by linarith) ht.1 (mem t ht).2
      rw [a3] at this
      have ht0 := ht.1.ne'
      rw [field, hcd t ht, this, smul_smul]; congr 1; field_simp)
    (fun t ht => by simp only [hcd t ht, ← cs_eq]; exact hasDerivAt_sn t)
    (by
      have := (contDiff_sn (k := k)).continuous.tendsto 0
      rw [sn_zero] at this
      exact this.mono_left nhdsWithin_le_nhds)
    (fun t ht => hshort ⟨ht.1, by linarith [ht.2, dist_triangle_right w x q]⟩)
    (fun t ht => (C.hasDerivAt_velocity a1 a2 (mem t ht)).continuousAt.continuousWithinAt) hM md
  have hdd := hdom d md
  simp only [a4] at key hdd
  exact ⟨hdd, key⟩

/-- The law of cosines close to a point. -/
theorem exists_defect_zero (hg : IsForm q C.g) {U : Set E} (hU : IsOpen U) (hqU : C.coord q ∈ U)
    (hk : ∀ x ∈ U, CurvatureAt C.g x k) :
    ∃ r > 0, r ≤ C.r ∧ ∀ w ∈ ball q r, ∀ x ∈ ball q r, w ≠ x → C.coord x ∈ C.domain (C.coord w) ∩ U ∧
      RadialField.defect (christoffel C.g) k (fun x => vs k (C.chartDist (C.coord w) x)) (C.field k (C.coord w))
        (C.coord x) = 0 := by
  refine C.exists_defect_of_radial (k := k) hg hU hqU (fun _ N => N = 0) ?_
  intro f V W hF hsub c c' ℓ M hc hm hV hS hS0 hshort hc' hM t ht
  exact hF.defect_eq_zero_of_eventually (fun x hx => hk x (hsub hx)) hc hm hV hS hS0
    (fun s hs => (hshort s hs).1.ne') hc' hM ht

/-- Statement (L) of the notes, close to `q`. -/
theorem exists_lawful (hg : IsForm q C.g) (hk : ∀ᶠ x in 𝓝 (C.coord q), CurvatureAt C.g x k) :
    ∃ r > 0, ∀ w ∈ ball q r, ∀ (γ : ℝ → X) (a b : ℝ), IsRay γ a b → (∀ t ∈ Icc a b, γ t ∈ ball q r) →
      Lawful k (fun t => vs k (dist w (γ t))) (Icc a b) := by
  obtain ⟨U, hkU, hU, hqU⟩ := _root_.mem_nhds_iff.1 hk
  obtain ⟨r, h0, h1, key⟩ := C.exists_defect_zero hg hU hqU hkU
  refine ⟨r, h0, fun w hw γ a b hγ hm => ?_⟩
  rcases lt_trichotomy b a with hab | rfl | hab
  · exact ⟨0, 0, by simp [Icc_eq_empty hab.not_ge]⟩
  · set u := vs k (dist w (γ b)) - vs k b
    refine ⟨u * cs k b, k * (u * sn k b), fun t ht => ?_⟩
    obtain rfl : t = b := le_antisymm ht.2 ht.1
    have a3 : cs k t ^ 2 + k * sn k t ^ 2 = 1 := by rw [cs_eq, sq_sn]; ring
    have : vs k (dist w (γ t)) = u + vs k t := by simp [u]
    simp only [this]
    linear_combination (-u) * a3
  by_cases hin : ∃ t₀ ∈ Icc a b, γ t₀ = w
  · obtain ⟨t₀, ht₀, rfl⟩ := hin
    refine (lawful_vs t₀ _).congr fun t ht => ?_
    simp only [hγ t₀ ht₀ t ht, vs_abs]
  push Not at hin
  have hwr := ball_subset_ball h1 hw
  have hmr : ∀ t ∈ Icc a b, γ t ∈ ball q C.r := fun t ht => ball_subset_ball h1 (hm t ht)
  have hF := C.radialField (k := k) hg (a := C.coord w) (C.near w hwr).2 hU
  have hcont : ContinuousOn (fun t => vs k (dist w (γ t))) (Icc a b) :=
    (contDiff_vs.continuous.comp (continuous_const.dist continuous_id)).comp_continuousOn hγ.continuousOn
  refine Lawful.closure hab hcont ?_
  have k0 : ∀ t ∈ Ioo a b, _ := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨b1, b2⟩ := key w hw _ (hm t ht') (hin t ht').symm
    exact hF.hasDerivAt_geodesic (γ := fun t => C.coord (γ t)) (γ' := C.velocity γ) b1 b2 (C.hasDerivAt_ray hγ hmr ht)
      (C.hasDerivAt_velocity hγ hmr ht)
  have k1 := lawful_of_hasDerivAt (k := k) (fun t ht => (k0 t ht).1) fun t ht => by
    have := (k0 t ht).2
    rwa [C.speed_ray hγ hmr ht, mul_one] at this
  refine k1.congr fun t ht => ?_
  simp only [chartDist, C.symm_coord hwr, C.symm_coord (hmr t (Ioo_subset_Icc_self ht))]

end RayChart

/-- The law of cosines for the curvature `k` in all balls of radius `r`. -/
def LawOfCosines (X : Type) [MetricSpace X] (k r : ℝ) : Prop :=
  ∀ q w : X, w ∈ ball q r → ∀ (γ : ℝ → X) (a b : ℝ), IsRay γ a b → (∀ t ∈ Icc a b, γ t ∈ ball q r) →
    Lawful k (fun t => vs k (dist w (γ t))) (Icc a b)

theorem LawOfCosines.mono {X : Type} [MetricSpace X] {r r' : ℝ} (h : LawOfCosines X k r) (hr : r' ≤ r) :
    LawOfCosines X k r' := fun q w hw γ a b hγ hm =>
  h q w (ball_subset_ball hr hw) γ a b hγ fun t ht => ball_subset_ball hr (hm t ht)

/-- Statement (L) of the notes: in a closed space of constant curvature the law of cosines holds in small balls. -/
theorem exists_lawOfCosines (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
    [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (hk : ∀ q : X, ∃ C : RayChart E q, IsForm q C.g ∧ ∀ᶠ x in 𝓝 (C.coord q), CurvatureAt C.g x k) :
    ∃ r > 0, LawOfCosines X k r := by
  choose C hg hC using hk
  choose r h0 hr using fun q => (C q).exists_lawful (hg q) (hC q)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := univ) (c := fun q => ball q (r q)) isCompact_univ
    (fun q => isOpen_ball) fun q _ => mem_iUnion.2 ⟨q, mem_ball_self (h0 q)⟩
  refine ⟨δ, hδ, fun q w hw γ a b hγ hm => ?_⟩
  obtain ⟨q', hq'⟩ := h q (mem_univ q)
  exact hr q' w (hq' hw) γ a b hγ fun t ht => hq' (hm t ht)

/-- If all finite orders over `X` occur over `Y`, the spaces are similar or `X` satisfies a law of cosines. -/
theorem similar_or_lawOfCosines {d : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y ∨ ∃ k, ∃ r > 0, LawOfCosines X k r := by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  refine (similar_or_waveRegion hd hX hY hXY).imp_right fun h => ?_
  obtain ⟨k, hk⟩ := exists_curvature_charts hd hX hY h
  exact ⟨k, exists_lawOfCosines (EuclideanSpace ℝ (Fin (d + 1))) hk⟩

end PhysicalMemory
