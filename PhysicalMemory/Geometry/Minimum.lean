module

public import PhysicalMemory.Geometry.Pullback
public import PhysicalMemory.Geometry.Recurrence

/-!
# A field that does not depend on the time

Every isomorphism `Φ` between the orders on the events over `X` and over `Y` gives a velocity field on the events over
`X`: the field that becomes the unit field of the time under `Φ`. We show that a limit of such fields does not depend
on the time. It minimizes the mean of the time component.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

theorem Family.ext' {F G : Family E X} (h : ∀ s p, F.map s p = G.map s p) : F = G := by
  obtain ⟨F, _, _, _⟩ := F
  obtain ⟨G, _, _, _⟩ := G
  obtain rfl : F = G := funext fun s => OrderMap.ext (h s)
  rfl

variable [IsManifold 𝓘(ℝ, E) 2 X]

/-- The vector of a field at an event determines it in every chart. -/
noncomputable def chartMap (q x : X) : ℝ × E →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod ((transition x q).comp (.snd ℝ ℝ E))

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem inChart_eq (q : X) (K : ℝ × X → ℝ × E) (z : ℝ × E) :
    inChart q K z = chartMap q ((extChartAt 𝓘(ℝ, E) q).symm z.2) (K (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)) := rfl

theorem inChart_center {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) (p : ℝ × X) :
    inChart p.2 K (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) = K p := by
  obtain ⟨F, rfl⟩ := hK
  exact (F.field_eq (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) (mem_extChartAt_target p.2)).symm

/-- The translation of a field in time. -/
def translate (T : ℝ) (K : ℝ × X → ℝ × E) (p : ℝ × X) : ℝ × E := K (p.1 + T, p.2)

theorem translate_mem (T : ℝ) {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) : translate T K ∈ fields E X := by
  obtain ⟨F, rfl⟩ := hK
  have h : ContMDiff (𝓔 E) (𝓔 E) 2 (OrderMap.shift X T) := contMDiff_shift T
  have h' : ContMDiff (𝓔 E) (𝓔 E) 2 (OrderMap.shift X T).symm :=
    (contMDiff_shift (E := E) (X := X) (-T)).congr fun p => by simp [sub_eq_add_neg]
  refine ⟨F.conj (OrderMap.shift X T) h h', funext fun p => ?_⟩
  have hp : extChartAt 𝓘(ℝ, E) p.2 p.2 ∈ (extChartAt 𝓘(ℝ, E) p.2).target := mem_extChartAt_target p.2
  have h1 := F.hasDerivAt_field (z := (p.1 + T, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp
  refine ((F.conj (OrderMap.shift X T) h h').hasDerivAt_field (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp).unique ?_
  have h2 : ∀ s, (F.conj (OrderMap.shift X T) h h').local' p.2 (s, (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) =
      F.local' p.2 (s, (p.1 + T, extChartAt 𝓘(ℝ, E) p.2 p.2)) - (T, 0) := fun s => by
    simp only [Family.local', inCharts, Family.conj, OrderMap.trans_apply, OrderMap.shift_apply,
      OrderMap.shift_symm_apply]
    refine Prod.ext rfl ?_
    simp
  rw [funext h2]
  exact h1.sub_const (T, (0 : E))

/-- The derivative of a field in time. -/
noncomputable def timeDeriv (K : ℝ × X → ℝ × E) (p : ℝ × X) : ℝ × E :=
  fderiv ℝ (inChart p.2 K) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) (1, 0)

theorem hasDerivAt_time {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) (p : ℝ × X) :
    HasDerivAt (fun t => K (t, p.2)) (timeDeriv K p) p.1 := by
  have hp : extChartAt 𝓘(ℝ, E) p.2 p.2 ∈ (extChartAt 𝓘(ℝ, E) p.2).target := mem_extChartAt_target p.2
  have h1 := ((contDiffAt_inChart hK (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp).differentiableAt
    one_ne_zero).hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt p.1 (f := fun t => (t, extChartAt 𝓘(ℝ, E) p.2 p.2)) h1
    (hasDerivAt_pair (hasDerivAt_id p.1) (hasDerivAt_const p.1 _))
  exact h2.congr_of_eventuallyEq (.of_forall fun t => (inChart_center hK (t, p.2)).symm)

/-- The derivative in time in any chart. -/
theorem inChart_timeDeriv {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) {q : X} {z : ℝ × E}
    (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) : inChart q (timeDeriv K) z = fderiv ℝ (inChart q K) z (1, 0) := by
  have h1 := HasFDerivAt.comp_hasDerivAt z.1 (f := fun t => (t, z.2)) (l := inChart q K)
    ((contDiffAt_inChart hK hz).differentiableAt one_ne_zero).hasFDerivAt
    (hasDerivAt_pair (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
  have h2 := HasFDerivAt.comp_hasDerivAt z.1 (chartMap q ((extChartAt 𝓘(ℝ, E) q).symm z.2)).hasFDerivAt
    (hasDerivAt_time hK (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2))
  exact h2.unique h1

/-- The velocity fields, with the largest size as the norm. -/
def FieldSpace (_ : ∀ q : X, RayChart E q) : Type := fields E X

namespace FieldSpace

variable (C : ∀ q : X, RayChart E q)

noncomputable instance : AddCommGroup (FieldSpace C) := inferInstanceAs (AddCommGroup (fields E X))
noncomputable instance : Module ℝ (FieldSpace C) := inferInstanceAs (Module ℝ (fields E X))

/-- The values of a field. -/
noncomputable def eval : FieldSpace C →ₗ[ℝ] (ℝ × X → ℝ × E) := (fields E X).subtype

/-- A field as an element of the space. -/
def mk (K : ℝ × X → ℝ × E) (hK : K ∈ fields E X) : FieldSpace C := ⟨K, hK⟩

@[simp] theorem eval_mk (K : ℝ × X → ℝ × E) (hK : K ∈ fields E X) : eval C (mk C K hK) = K := rfl

theorem eval_injective : Function.Injective (eval C) := Subtype.val_injective

theorem eval_mem (K : FieldSpace C) : eval C K ∈ fields E X := K.2

/-- The hypotheses are those of `exists_sizeAt_le`, by which the supremum is finite. -/
noncomputable instance [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace X] : Norm (FieldSpace C) :=
  ⟨fun K => ⨆ p, sizeAt C (eval C K) p⟩

variable [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace X] [Nonempty X]

omit [Nonempty X] in
theorem le_norm (K : FieldSpace C) (p : ℝ × X) : sizeAt C (eval C K) p ≤ ‖K‖ := by
  obtain ⟨B, hB⟩ := exists_sizeAt_le C (eval_mem C K)
  exact le_ciSup (f := fun p => sizeAt C (eval C K) p) ⟨B, by rintro _ ⟨p, rfl⟩; exact hB p⟩ p

omit [IsManifold 𝓘(ℝ, E) 2 X] [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace X] [Nonempty X] in
theorem sizeAt_nonneg (K : ℝ × X → ℝ × E) (p : ℝ × X) : 0 ≤ sizeAt C K p :=
  add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

omit [IsManifold 𝓘(ℝ, E) 2 X] [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace X] [Nonempty X] in
theorem form_pos (x : X) : ∀ v ≠ 0, 0 < (C x).g ((C x).coord x) v v := fun _ hv =>
  (C x).form_pos ((C x).near x (C x).center_mem).2 hv

theorem core : NormedSpace.Core ℝ (FieldSpace C) where
  norm_nonneg K := (sizeAt_nonneg C _ (0, Classical.arbitrary X)).trans (le_norm C K _)
  norm_smul c K := by
    have h : ∀ (c : ℝ) (K : FieldSpace C), ‖c • K‖ ≤ ‖c‖ * ‖K‖ := fun c K => ciSup_le fun p => by
      rw [map_smul]
      exact (size_smul _ c _).le.trans (mul_le_mul_of_nonneg_left (le_norm C K p) (abs_nonneg c))
    refine le_antisymm (h c K) ?_
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]
      exact (sizeAt_nonneg C _ (0, Classical.arbitrary X)).trans (le_norm C _ _)
    · have h1 := h c⁻¹ (c • K)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h1
      rwa [← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 hc), mul_comm] at h1
  norm_triangle K L := ciSup_le fun p => by
    rw [map_add]
    exact (size_add (C p.2).symm_center (form_pos C p.2) _ _).trans (add_le_add (le_norm C K p) (le_norm C L p))
  norm_eq_zero_iff K := by
    constructor
    · intro h
      refine eval_injective C (funext fun p => ?_)
      rw [map_zero]
      exact size_eq_zero (form_pos C p.2) (le_antisymm (h ▸ le_norm C K p) (sizeAt_nonneg C _ p))
    · rintro rfl
      refine le_antisymm (ciSup_le fun p => ?_) ((sizeAt_nonneg C _ (0, Classical.arbitrary X)).trans (le_norm C _ _))
      rw [map_zero]
      simp [sizeAt, size]

noncomputable instance : NormedAddCommGroup (FieldSpace C) := NormedAddCommGroup.ofCore (core C)
noncomputable instance : NormedSpace ℝ (FieldSpace C) := NormedSpace.ofCore (core C)

variable [h2 : Fact (2 ≤ finrank ℝ E)]

instance : FiniteDimensional ℝ (FieldSpace C) := finiteDimensional_fields C h2.out

theorem continuous_eval (p : ℝ × X) : Continuous fun K => eval C K p :=
  LinearMap.continuous_of_finiteDimensional ((LinearMap.proj p).comp (eval C))

theorem exists_gen (K : FieldSpace C) : ∃ w : FieldSpace C, eval C w = timeDeriv (eval C K) ∧
    HasDerivAt (fun t => mk C (translate t (eval C K)) (translate_mem t (eval_mem C K))) w 0 := by
  refine exists_hasDerivAt_of_eval (eval C) (eval_injective C) fun p => ?_
  have h1 := hasDerivAt_time (eval_mem C K) p
  have h2 : HasDerivAt (fun t => eval C K (p.1 + t, p.2)) (timeDeriv (eval C K) p) 0 :=
    HasDerivAt.comp_const_add (f := fun t => eval C K (t, p.2)) p.1 0 (by rwa [add_zero])
  exact h2

/-- The flow of the translations in time. -/
noncomputable def flow : IsometricFlow (FieldSpace C) where
  map t :=
    { toFun := fun K => mk C (translate t (eval C K)) (translate_mem t (eval_mem C K))
      map_add' := fun K L => rfl
      map_smul' := fun c K => rfl }
  zero K := eval_injective C (funext fun p => by
    change eval C K (p.1 + 0, p.2) = _
    rw [add_zero])
  add s t K := eval_injective C (funext fun p => by
    change eval C K (p.1 + (s + t), p.2) = eval C K (p.1 + s + t, p.2)
    rw [add_assoc])
  norm t K := by
    refine le_antisymm (ciSup_le fun p => le_norm C K (p.1 + t, p.2)) (ciSup_le fun p => ?_)
    have h := le_norm C (mk C (translate t (eval C K)) (translate_mem t (eval_mem C K))) (p.1 - t, p.2)
    have h1 : sizeAt C (translate t (eval C K)) (p.1 - t, p.2) = sizeAt C (eval C K) p := by
      simp only [sizeAt, translate, sub_add_cancel]
    exact h1 ▸ h
  gen :=
    { toFun := fun K => (exists_gen C K).choose
      map_add' := fun K L => by
        refine HasDerivAt.unique (exists_gen C (K + L)).choose_spec.2 ?_
        exact (exists_gen C K).choose_spec.2.add (exists_gen C L).choose_spec.2
      map_smul' := fun c K => by
        refine HasDerivAt.unique (exists_gen C (c • K)).choose_spec.2 ?_
        exact (exists_gen C K).choose_spec.2.const_smul c }
  deriv_zero K := (exists_gen C K).choose_spec.2

@[simp] theorem eval_map (t : ℝ) (K : FieldSpace C) (p : ℝ × X) :
    eval C ((flow C).map t K) p = eval C K (p.1 + t, p.2) := rfl

theorem eval_gen (K : FieldSpace C) : eval C ((flow C).gen K) = timeDeriv (eval C K) :=
  (exists_gen C K).choose_spec.1

/-- The derivative of the time component in space, at an event. -/
theorem fderiv_fst (K : FieldSpace C) (p : ℝ × X) (v : E) :
    (fderiv ℝ (inChart p.2 (eval C K)) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) (0, v)).1 =
      (C p.2).g ((C p.2).coord p.2) v (eval C ((flow C).gen K) p).2 := by
  obtain ⟨r₀, h0, h⟩ := (C p.2).exists_fderiv_fst
  rw [eval_gen]
  exact (h p.2 (mem_ball_self h0)).2 _ (eval_mem C K) p.1 v

variable [PreconnectedSpace X]

/-- The time component of a field that does not depend on the time is constant. -/
theorem fst_eq_of_gen (K : FieldSpace C) (hK : (flow C).gen K = 0) (x y : X) :
    (eval C K (0, x)).1 = (eval C K (0, y)).1 := by
  have h1 : IsLocallyConstant fun x => (eval C K (0, x)).1 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_
    obtain ⟨r₀, h0, h⟩ := (C q).exists_fderiv_fst
    have hT := (C q).coord_target (C q).center_mem
    have hcs : ContinuousAt (extChartAt 𝓘(ℝ, E) q).symm ((C q).coord q) := continuousAt_extChartAt_symm q
    -- a small ball in the chart
    have h3 : ∀ᶠ e in 𝓝 ((C q).coord q), e ∈ (extChartAt 𝓘(ℝ, E) q).target ∧
        (extChartAt 𝓘(ℝ, E) q).symm e ∈ ball q r₀ :=
      ((isOpen_extChartAt_target q).eventually_mem hT).and (hcs.eventually_mem (isOpen_ball.mem_nhds (by
        rw [(C q).symm_coord (C q).center_mem]; exact mem_ball_self h0)))
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    let f (e : E) : ℝ := (inChart q (eval C K) (0, e)).1
    have h5 : ∀ e ∈ ball ((C q).coord q) ε, HasFDerivAt f (0 : E →L[ℝ] ℝ) e := fun e he => by
      obtain ⟨k1, k2⟩ := h4 e he
      have k3 := ((contDiffAt_inChart (eval_mem C K) (z := ((0 : ℝ), e)) k1).differentiableAt one_ne_zero).hasFDerivAt
      have k4 := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp e (k3.comp e (hasFDerivAt_prodMk_right (0 : ℝ) e))
      refine k4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      have k5 := (h _ k2).2 _ (eval_mem C K) 0 v
      have k6 : (C q).coord ((extChartAt 𝓘(ℝ, E) q).symm e) = e := (extChartAt 𝓘(ℝ, E) q).right_inv k1
      rw [k6, ← inChart_timeDeriv (eval_mem C K) (z := ((0 : ℝ), e)) k1, ← eval_gen, hK, map_zero] at k5
      refine k5.trans ?_
      simp [inChart]
    have h6 : ∀ e ∈ ball ((C q).coord q) ε, f e = f ((C q).coord q) := fun e he =>
      (convex_ball _ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun e he => (h5 e he).differentiableAt.differentiableWithinAt)
        (fun e he => (h5 e he).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt he)) he (mem_ball_self hε)
    filter_upwards [(continuousAt_extChartAt (I := 𝓘(ℝ, E)) q).eventually_mem (ball_mem_nhds _ hε),
      ball_mem_nhds q (C q).r_pos] with x hx hx'
    have h7 := h6 _ hx
    have k : ∀ x ∈ ball q (C q).r, f ((C q).coord x) = (eval C K (0, x)).1 := fun x hx => by
      simp only [f, inChart, (C q).symm_coord hx]
    rw [← k x hx', ← k q (C q).center_mem]; exact h7
  exact h1.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

/-- The field of an isomorphism. -/
noncomputable def ofMap {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MetricSpace Y] [ChartedSpace E' Y]
    (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) (h' : ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm) : FieldSpace C :=
  mk C ((Family.shift E' Y).conj Φ h h').velocity ⟨_, rfl⟩

/-- The fields that point to the future. -/
def cone : Set (FieldSpace C) :=
  {K | ∀ p, √((C p.2).g ((C p.2).coord p.2) (eval C K p).2 (eval C K p).2) ≤ (eval C K p).1}

omit [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace X] [Nonempty X] h2 [PreconnectedSpace X] in
theorem ofMap_mem_cone {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MetricSpace Y] [ChartedSpace E' Y]
    (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) (h' : ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm) :
    ofMap C Φ h h' ∈ cone C := by
  intro p
  set F := (Family.shift E' Y).conj Φ h h'
  have hp : extChartAt 𝓘(ℝ, E) p.2 p.2 ∈ (extChartAt 𝓘(ℝ, E) p.2).target := mem_extChartAt_target p.2
  have h1 := F.hasDerivAt_field (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp
  have h0 := F.local'_zero (z := (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)) hp
  change √((C p.2).g ((C p.2).coord p.2) (F.velocity p).2 (F.velocity p).2) ≤ (F.velocity p).1
  -- the family moves events to their future
  have h3 : ∀ s : ℝ, 0 < s → Before p (F.map s p) := fun s hs => by
    rw [← Φ.before]
    change Before (Φ p) (Φ (Φ.symm (OrderMap.shift Y s (Φ p))))
    rw [Φ.apply_symm_apply]
    simpa [Before] using hs
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist p.2 ((extChartAt 𝓘(ℝ, E) p.2).symm
      (F.local' p.2 (s, (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2))).2) <
        (F.local' p.2 (s, (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2))).1 - p.1 := by
    filter_upwards [((C p.2).eventually_local' F (C p.2).center_mem p.1).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s k1 k2
    have k3 := h3 s k2
    exact (congrArg₂ (fun a b => dist p.2 a < b - p.1) k1.1 k1.2).mpr k3
  have h5 := ((C p.2).tendsto_sq_dist (C p.2).center_mem (congrArg Prod.snd h0) (hasDerivAt_snd' h1)).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun s hs => ne_of_gt hs : Ioi (0 : ℝ) ⊆ {0}ᶜ))
  have h6 : Tendsto (fun s => s⁻¹ * ((F.local' p.2 (s, (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2))).1 - p.1)) (𝓝[>] 0)
      (𝓝 (F.velocity p).1) := by
    have k1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_fst' h1)).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun s hs => ne_of_gt hs : Ioi (0 : ℝ) ⊆ {0}ᶜ))
    simp only [zero_add, h0, smul_eq_mul] at k1
    exact k1
  have h7 : 0 ≤ (F.velocity p).1 := by
    refine ge_of_tendsto h6 ?_
    filter_upwards [h4, self_mem_nhdsWithin] with s k1 k2
    exact mul_nonneg (inv_nonneg.2 (le_of_lt k2)) (dist_nonneg.trans k1.le)
  refine Real.sqrt_le_iff.2 ⟨h7, le_of_tendsto_of_tendsto h5 (h6.pow 2) ?_⟩
  filter_upwards [h4, self_mem_nhdsWithin] with s k1 k2
  have k2' : 0 < s := k2
  rw [mul_pow, inv_pow, inv_mul_eq_div]
  gcongr

omit [PreconnectedSpace X] in
theorem gen_eq_zero_of_min (m : FieldSpace C →ₗ[ℝ] ℝ)
    (hm : ∀ v, ∃ j, ∀ (x : X) t, HasDerivAt (fun t => (eval C ((flow C).map t j) (0, x)).1)
      ((eval C ((flow C).map t v) (0, x)).1 - m v) t) {O : Set (FieldSpace C)}
    (hO : ∀ (F : Family E X) (s : ℝ) (K : FieldSpace C), K ∈ O → ∃ K' ∈ O, eval C K' = pullback (F.map s) (eval C K))
    {K : FieldSpace C} (hK : K ∈ closure O) (hmin : ∀ K' ∈ closure O, m K ≤ m K') : (flow C).gen K = 0 := by
  obtain ⟨F, hF⟩ := eval_mem C ((flow C).gen K)
  obtain ⟨G, hG⟩ := eval_mem C K
  have hsmooth := F.contMDiff_map
  have hsmooth' := F.contMDiff_map_symm
  -- the pullback on the space of fields
  have hmem : ∀ s (L : FieldSpace C), pullback (F.map s) (eval C L) ∈ fields E X := fun s L => by
    obtain ⟨G', hG'⟩ := eval_mem C L
    rw [← hG']; exact ⟨_, (pullback_velocity G' (F.map s) (hsmooth s) (hsmooth' s)).symm⟩
  let P (s : ℝ) : FieldSpace C →ₗ[ℝ] FieldSpace C :=
    { toFun := fun L => mk C (pullback (F.map s) (eval C L)) (hmem s L)
      map_add' := fun L L' => eval_injective C (map_add (pullback (F.map s)) (eval C L) (eval C L'))
      map_smul' := fun c L => eval_injective C (map_smul (pullback (F.map s)) c (eval C L)) }
  have hP : ∀ s, P s K ∈ closure O := fun s =>
    map_mem_closure (LinearMap.continuous_of_finiteDimensional (P s)) hK fun L hL => by
      obtain ⟨K', h1, h3⟩ := hO F s L hL
      rwa [show P s L = K' from eval_injective C h3.symm]
  have hP0 : P 0 K = K := eval_injective C (by
    change pullback (F.map 0) (eval C K) = _
    rw [← hG, pullback_velocity G (F.map 0) (hsmooth 0) (hsmooth' 0)]
    congr 1
    refine Family.ext' fun s p => ?_
    change (F.map 0).symm (G.map s (F.map 0 p)) = _
    rw [F.zero]
    exact F.symm.zero _)
  obtain ⟨B, hB, hB'⟩ := exists_hasDerivAt_of_eval (eval C) (eval_injective C) (c := fun s => P s K) (t := 0)
    (f' := fun p => fderiv ℝ (inChart p.2 G.velocity) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) (F.velocity p) -
        fderiv ℝ (inChart p.2 F.velocity) (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2) (G.velocity p)) fun p => by
      have := hasDerivAt_pullback F G p
      rw [hG] at this ⊢
      exact this
  have hmB : m B = 0 := by
    have h1 : HasDerivAt (fun s => m.toContinuousLinearMap (P s K)) (m B) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) m.toContinuousLinearMap.hasFDerivAt hB'
    refine IsLocalMin.hasDerivAt_eq_zero (.of_forall fun s => ?_) h1
    change m (P 0 K) ≤ m (P s K)
    rw [hP0]; exact hmin _ (hP s)
  obtain ⟨j, hj⟩ := hm B
  set H := (flow C).gen K with hH
  -- the function that increases
  have key : ∀ x t, (eval C H (t, x)).1 = 0 ∧ (C x).g ((C x).coord x) (eval C H (t, x)).2 (eval C H (t, x)).2 = 0 := by
    intro x
    set g := (C x).g ((C x).coord x)
    have hsymm : ∀ v w, g v w = g w v := (C x).symm_center
    have hnn : ∀ v, 0 ≤ g v v := fun v => by
      by_cases hv : v = 0
      · rw [hv]; simp
      · exact (form_pos C x v hv).le
    let f (t : ℝ) : ℝ := (eval C K (t, x)).1 * (eval C H (t, x)).1 + g (eval C K (t, x)).2 (eval C H (t, x)).2 +
      (eval C ((flow C).map t j) (0, x)).1
    have hf : ∀ t, HasDerivAt f (2 * ((eval C H (t, x)).1 ^ 2 + g (eval C H (t, x)).2 (eval C H (t, x)).2)) t := by
      intro t
      have e1 := hasDerivAt_time (eval_mem C K) (t, x)
      have e2 := hasDerivAt_time (eval_mem C H) (t, x)
      rw [← eval_gen, ← hH] at e1
      rw [← eval_gen] at e2
      have e3 := hj x t
      rw [hmB, sub_zero, eval_map, zero_add, hB] at e3
      have e4 := ((hasDerivAt_fst' e1).mul (hasDerivAt_fst' e2)).add
        ((g.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_snd' e1)).clm_apply (hasDerivAt_snd' e2)) |>.add e3
      refine e4.congr_deriv ?_
      have split : ∀ (T : ℝ × E →L[ℝ] ℝ × E) (w : ℝ × E), (T w).1 = w.1 * (T (1, 0)).1 + (T (0, w.2)).1 := fun T w => by
        conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : E)) + (0, w.2) by ext <;> simp]
        rw [map_add, map_smul]; rfl
      rw [hF, hG]
      have e5 := fderiv_fst C K (t, x) (eval C H (t, x)).2
      have e6 := fderiv_fst C H (t, x) (eval C K (t, x)).2
      have e7 : (fderiv ℝ (inChart x (eval C K)) (t, extChartAt 𝓘(ℝ, E) x x) (1, 0)) = eval C H (t, x) := by
        rw [hH, eval_gen]; rfl
      have e8 : (fderiv ℝ (inChart x (eval C H)) (t, extChartAt 𝓘(ℝ, E) x x) (1, 0)) =
          eval C ((flow C).gen H) (t, x) := by rw [eval_gen C H]; rfl
      rw [Prod.fst_sub, split _ (eval C H (t, x)), split _ (eval C K (t, x)), e7, e8]
      simp only at e5 e6
      rw [e5, e6, ← hH]
      simp only [Function.comp_apply]
      ring
    have hmono : Monotone f := monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt) fun t => by
      rw [(hf t).deriv]
      have := hnn (eval C H (t, x)).2
      positivity
    have hconst := (flow C).eq_of_monotone hmono fun t s hs => by
      have c1 : ∀ L : FieldSpace C, Tendsto (fun l => eval C L (t + s l, x)) atTop (𝓝 (eval C L (t, x))) := fun L => by
        have k1 := ((continuous_eval C (0, x)).tendsto _).comp ((flow C).tendsto_map_add hs t L)
        simpa only [Function.comp_def, eval_map, zero_add] using k1
      have c2 : ∀ {u : ℕ → ℝ × E} {w : ℝ × E}, Tendsto u atTop (𝓝 w) →
          Tendsto (fun l => (u l).1) atTop (𝓝 w.1) ∧ Tendsto (fun l => (u l).2) atTop (𝓝 w.2) := fun h =>
        ⟨(continuous_fst.tendsto _).comp h, (continuous_snd.tendsto _).comp h⟩
      have c3 := c2 (c1 K)
      have c4 := c2 (c1 H)
      have c5 := (c2 (c1 j)).1
      have c6 : Tendsto (fun l => g (eval C K (t + s l, x)).2 (eval C H (t + s l, x)).2) atTop
          (𝓝 (g (eval C K (t, x)).2 (eval C H (t, x)).2)) :=
        ((by fun_prop : Continuous fun w : E × E => g w.1 w.2).tendsto _).comp (c3.2.prodMk_nhds c4.2)
      have c7 := ((c3.1.mul c4.1).add c6).add c5
      simpa only [f, eval_map, zero_add] using c7
    intro t
    have h0 : 2 * ((eval C H (t, x)).1 ^ 2 + g (eval C H (t, x)).2 (eval C H (t, x)).2) = 0 :=
      (hf t).unique ((hasDerivAt_const t (f 0)).congr_of_eventuallyEq (.of_forall fun s => hconst s 0))
    have h3 := hnn (eval C H (t, x)).2
    have h4 := sq_nonneg (eval C H (t, x)).1
    exact ⟨by rw [← sq_eq_zero_iff]; linarith, by linarith⟩
  refine eval_injective C (funext fun p => ?_)
  rw [map_zero]
  obtain ⟨k1, k3⟩ := key p.2 p.1
  refine Prod.ext k1 ?_
  by_contra hne
  exact (form_pos C p.2 _ hne).ne' k3

/-- A limit of the fields of isomorphisms that does not depend on the time. -/
theorem exists_limit_field {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MetricSpace Y]
    [ChartedSpace E' Y] (hsm : ∀ Φ : OrderMap X Y, ContMDiff (𝓔 E) (𝓔 E') 2 Φ)
    (hsm' : ∀ Φ : OrderMap X Y, ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm) (Φ₀ : OrderMap X Y) :
    ∃ (α : ℝ) (B : X → E), (fun p : ℝ × X => (α, B p.2)) ∈ fields E X ∧ ∀ ε > 0, ∃ Φ : OrderMap X Y, ∀ p,
      sizeAt C (((Family.shift E' Y).conj Φ (hsm Φ) (hsm' Φ)).velocity - fun p : ℝ × X => (α, B p.2)) p < ε := by
  let a (x : X) : FieldSpace C →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ E).comp ((LinearMap.proj ((0 : ℝ), x)).comp (eval C))
  obtain ⟨m, hm, hmin⟩ := (flow C).exists_mean a fun v hv x y => fst_eq_of_gen C v hv x y
  let O : Set (FieldSpace C) := range fun Φ : OrderMap X Y => ofMap C Φ (hsm Φ) (hsm' Φ)
  have hclosed : IsClosed (cone C) := by
    have : cone C = ⋂ p, {K | √((C p.2).g ((C p.2).coord p.2) (eval C K p).2 (eval C K p).2) ≤ (eval C K p).1} := by
      ext K; simp [cone]
    rw [this]
    refine isClosed_iInter fun p => isClosed_le ?_ (continuous_fst.comp (continuous_eval C p))
    have k := continuous_snd.comp (continuous_eval C p)
    exact (((by fun_prop : Continuous fun v => (C p.2).g ((C p.2).coord p.2) v v)).comp k).sqrt
  obtain ⟨K, hK, hK'⟩ := hmin (cone C) hclosed
    (fun c hc K hK p => by
      rw [map_smul]
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]
      exact mul_le_mul_of_nonneg_left (hK p) hc.le)
    (fun t K hK p => hK (p.1 + t, p.2))
    (fun K hK x => (Real.sqrt_nonneg _).trans (hK (0, x)))
    (fun K hK h => by
      refine eval_injective C (funext fun p => ?_)
      rw [map_zero]
      have h1 : (eval C K p).1 = 0 := by
        have := h p.2 p.1
        change (eval C ((flow C).map p.1 K) (0, p.2)).1 = 0 at this
        rwa [eval_map, zero_add] at this
      refine Prod.ext h1 ?_
      by_contra hne
      have h3 := hK p
      rw [h1] at h3
      exact absurd (Real.sqrt_pos.2 (form_pos C p.2 _ hne)) (not_lt.2 h3))
    O ⟨_, Φ₀, rfl⟩ (by rintro _ ⟨Φ, rfl⟩; exact ofMap_mem_cone C Φ _ _)
  have hgen := gen_eq_zero_of_min C m hm (O := O) (fun F s K hK => by
    obtain ⟨Φ, rfl⟩ := hK
    refine ⟨ofMap C ((F.map s).trans Φ) (hsm _) (hsm' _), ⟨_, rfl⟩, ?_⟩
    change _ = pullback (F.map s) ((Family.shift E' Y).conj Φ (hsm Φ) (hsm' Φ)).velocity
    rw [pullback_velocity _ _ (F.contMDiff_map s) (F.contMDiff_map_symm s)]
    change Family.velocity _ = _
    congr 1) hK hK'
  -- the limit does not depend on the time
  have hconst : ∀ p : ℝ × X, eval C K p = eval C K (0, p.2) := fun p => by
    have k : ∀ t, HasDerivAt (fun t => eval C K (t, p.2)) 0 t := fun t => by
      have := hasDerivAt_time (eval_mem C K) (t, p.2)
      rwa [← eval_gen, hgen, map_zero] at this
    exact is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) p.1 0
  let x₀ := Classical.arbitrary X
  have hform : eval C K = fun p : ℝ × X => ((eval C K (0, x₀)).1, (eval C K (0, p.2)).2) := funext fun p => by
    rw [hconst p]
    exact Prod.ext (fst_eq_of_gen C K hgen p.2 x₀) rfl
  refine ⟨(eval C K (0, x₀)).1, fun x => (eval C K (0, x)).2, by rw [← hform]; exact eval_mem C K, fun ε hε => ?_⟩
  obtain ⟨_, ⟨Φ, rfl⟩, h1⟩ := Metric.mem_closure_iff.1 hK ε hε
  refine ⟨Φ, fun p => ?_⟩
  rw [← hform]
  rw [dist_comm, dist_eq_norm] at h1
  exact (le_norm C _ p).trans_lt h1

end FieldSpace

end PhysicalMemory
