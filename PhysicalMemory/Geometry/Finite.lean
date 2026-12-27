module

public import PhysicalMemory.Geometry.Size
public import PhysicalMemory.Geometry.Tangent
public import PhysicalMemory.Geometry.WebZero

/-!
# The velocity fields form a space of finite dimension

Finitely many linear conditions on a velocity field force it to vanish close to a given event. Since the space is
compact, finitely many conditions force it to vanish at one time, and then everywhere.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) 2 X] [FiniteDimensional ℝ E] {q : X}

/-- A clock `U` on a light ray `L`. If a field vanishes at two events of the ray, it changes the clock at a rate that
depends only on the value of the clock. -/
theorem exists_clock_field (C : RayChart E q) {σ : ℝ → X} {r : ℝ} (h : Through C σ r) :
    ∃ (U : ℝ × E → ℝ) (κ : ℝ) (L : ℝ → X) (α β : ℝ), κ ≠ 0 ∧ ContDiffAt ℝ 2 U (0, C.coord q) ∧
      fderiv ℝ U (0, C.coord q) = κ • covector (C.g (C.coord q)) (C.velocity σ 0) ∧ U (0, C.coord q) ∈ Ioo α β ∧
      (∀ s ∈ Icc α β, L s ∈ ball q C.r) ∧ (∀ s ∈ Ioo α β, DifferentiableAt ℝ (fun s => C.coord (L s)) s) ∧
      ∃ O ∈ 𝓝 (0, C.coord q), ∀ K ∈ fields E X, K (α, L α) = 0 → K (β, L β) = 0 →
        ∀ z ∈ O, fderiv ℝ U z (inChart q K z) = (K (U z, L (U z))).1 := by
  have hr := h.pos
  have hdq : ∀ s ∈ Icc (-r) r, dist (σ s) q = |s| := fun s hs => by
    have k := h.ray s hs 0 ⟨by linarith, hr.le⟩
    rwa [h.zero, zero_sub, abs_neg] at k
  set ρ := r / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hmρ : -ρ ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  let L (s : ℝ) : X := σ (-(2 * ρ) - s)
  have hLm : ∀ s ∈ Icc (-(5 * ρ)) ρ, -(2 * ρ) - s ∈ Icc (-r) r := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hL : IsRay L (-(5 * ρ)) ρ := fun s hs t ht => by
    rw [h.ray _ (hLm s hs) _ (hLm t ht), abs_sub_comm]; congr 1; ring
  have hLb : ∀ s ∈ Icc (-(5 * ρ)) ρ, L s ∈ ball q C.r := fun s hs => h.mem _ (hLm s hs)
  have hLρ : L (-ρ) = σ (-ρ) := by simp only [L]; congr 1; ring
  have hsub : ∀ s ∈ Icc (-(2 * ρ)) 0, s ∈ Ioo (-(5 * ρ)) ρ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hi : -ρ ∈ Ioo (-(2 * ρ)) 0 := ⟨by linarith, by linarith⟩
  have hi' := hsub _ (Ioo_subset_Icc_self hi)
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
  obtain ⟨U, u1, u2, u3, u4⟩ := C.segments.exists_clock (x := C.coord q) C.metric C.contDiffOn
    (fun _ _ => dist_nonneg) (C.contDiffAt_ray hL hLb hi') (C.hasDerivAt_ray hL hLb hi') (congrArg C.coord hLρ)
    (C.near₂ _ hσρ _ C.center_mem) (C.near _ hσρ).2 (C.near _ C.center_mem).2 hne (t := 0)
    (by rw [C.symm_coord hσρ, C.symm_coord C.center_mem, hdq _ hmρ, abs_neg, abs_of_pos hρ0]; ring)
    (by rw [V0, hLv, map_neg, hsp]; norm_num)
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ w : ℝ × E, fderiv ℝ U (0, C.coord q) w =
      κ * (w.1 - C.g (C.coord q) (C.velocity σ 0) w.2) := by
    refine ⟨_, ?_, fun w => (u4 w).trans (by rw [V1])⟩
    rw [V0, hLv, map_neg, hsp]; norm_num
  refine ⟨U, κ, L, -(2 * ρ), 0, hκ, u1, ContinuousLinearMap.ext hκ', by rw [u2]; exact hi,
    fun s hs => hLb s (Ioo_subset_Icc_self (hsub s hs)),
    fun s hs => (C.hasDerivAt_ray hL hLb (hsub s (Ioo_subset_Icc_self hs))).differentiableAt, ?_⟩
  -- the relation between the clock and the event
  have hU : Tendsto U (𝓝 (0, C.coord q)) (𝓝 (-ρ)) := by have := u1.continuousAt.tendsto; rwa [u2] at this
  have c1 : ∀ᶠ z in 𝓝 (0, C.coord q), z.1 - U z =
      dist ((extChartAt 𝓘(ℝ, E) q).symm (C.coord (L (U z)))) ((extChartAt 𝓘(ℝ, E) q).symm z.2) :=
    ((tendsto_id.prodMk_nhds hU).eventually u3).mono fun z hz => hz.2 rfl
  have c2 : ∀ᶠ z : ℝ × E in 𝓝 (0, C.coord q), z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target ∧
      (extChartAt 𝓘(ℝ, E) q).symm z.2 ∈ ball q C.r := by
    refine (continuousAt_snd.eventually_mem
      ((isOpen_extChartAt_target q).mem_nhds (C.coord_target C.center_mem))).and ?_
    refine (continuousAt_symm C).snd.eventually_mem (isOpen_ball.mem_nhds ?_)
    simp only [C.symm_coord C.center_mem]; exact C.center_mem
  have c3 : ∀ᶠ z : ℝ × E in 𝓝 (0, C.coord q), 0 < z.1 - U z := by
    have k1 : ContinuousAt (fun z : ℝ × E => z.1 - U z) (0, C.coord q) := continuousAt_fst.sub u1.continuousAt
    exact continuousAt_const.eventually_lt k1 (by simp only [u2]; linarith)
  refine ⟨_, c1.eventually_nhds.and (c2.and (c3.and ((u1.eventually (by simp)).and
    (hU.eventually_mem (isOpen_Ioo.mem_nhds hi))))), fun K hK hα hβ z hz => ?_⟩
  obtain ⟨z1, ⟨z2, z3⟩, z4, z5, z6⟩ := hz
  set x := (extChartAt 𝓘(ℝ, E) q).symm z.2 with hx
  have hxz : C.coord x = z.2 := (extChartAt 𝓘(ℝ, E) q).right_inv z2
  set τ := U z with hτ
  have hτ' := hsub τ (Ioo_subset_Icc_self z6)
  have hy := hLb τ (Ioo_subset_Icc_self hτ')
  have hd : z.1 - τ = dist (L τ) x := by
    have := z1.self_of_nhds
    rwa [← hτ, C.symm_coord hy] at this
  have hxy : L τ ≠ x := fun k => by rw [k, dist_self] at hd; linarith
  have hc := C.hasDerivAt_ray hL hLb hτ'
  -- the derivative of the relation
  have e1 := C.segments.hasFDerivAt_dist C.metric C.contDiffOn (fun _ _ => dist_nonneg)
    (q := (C.coord (L τ), C.coord x)) (C.near₂ _ hy _ z3) (C.near _ hy).2
    (fun k => hxy (C.coord_inj hy z3 k))
  have e2 : HasFDerivAt U (fderiv ℝ U z) z := (z5.differentiableAt two_ne_zero).hasFDerivAt
  have e3 : HasFDerivAt (fun z : ℝ × E => (C.coord (L (U z)), z.2))
      (((ContinuousLinearMap.toSpanSingleton ℝ (C.velocity L τ)).comp (fderiv ℝ U z)).prod (.snd ℝ ℝ E)) z :=
    (HasFDerivAt.comp z (g := fun s => C.coord (L s)) hc.hasFDerivAt e2).prodMk hasFDerivAt_snd
  have e4 := HasFDerivAt.comp z (g := fun w : E × E =>
    dist ((extChartAt 𝓘(ℝ, E) q).symm w.1) ((extChartAt 𝓘(ℝ, E) q).symm w.2))
    (f := fun z : ℝ × E => (C.coord (L (U z)), z.2)) (by simp only [← hxz, ← hτ]; exact e1) e3
  have e5 : HasFDerivAt (fun z : ℝ × E => z.1 - U z) (.fst ℝ ℝ E - fderiv ℝ U z) z := hasFDerivAt_fst.sub e2
  have e6 := e5.unique (e4.congr_of_eventuallyEq z1)
  set A := C.g (C.coord x) (Segments.lastVelocity
    (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
      (C.coord (L τ), C.coord x))
  set B := C.g (C.coord (L τ)) (Segments.firstVelocity
    (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) C.S C.e
      (C.coord (L τ), C.coord x))
  have e7 : ∀ w : ℝ × E, w.1 - fderiv ℝ U z w = A w.2 - fderiv ℝ U z w * B (C.velocity L τ) := fun w => by
    have k : w.1 - fderiv ℝ U z w = A w.2 - B (fderiv ℝ U z w • C.velocity L τ) := congrArg (fun T => T w) e6
    rwa [map_smul, smul_eq_mul] at k
  -- the field
  have f1 := C.null_pairing hK hy z3 hxy τ
  rw [← hd, add_sub_cancel, show (z.1, C.coord x) = (z.1, z.2) by rw [hxz]] at f1
  have zero : ∀ s ∈ Icc (-(2 * ρ)) 0, K (s, L s) = 0 → inChart q K (0 + s, C.coord (L s)) = 0 := fun s hs k => by
    rw [zero_add, inChart]
    simp only [C.symm_coord (hLb s (Ioo_subset_Icc_self (hsub s hs))), k, Prod.fst_zero, Prod.snd_zero, map_zero]
    rfl
  have m1 : -(2 * ρ) ∈ Icc (-(2 * ρ)) 0 := ⟨le_rfl, by linarith⟩
  have m2 : (0 : ℝ) ∈ Icc (-(2 * ρ)) 0 := ⟨by linarith, le_rfl⟩
  have f2 := C.tangent hK hL hLb (T := 0) (hsub _ m1) (hsub _ m2) z6 (zero _ m1 hα) (zero _ m2 hβ)
  rw [zero_add] at f2
  have f3 : (inChart q K (τ, C.coord (L τ))).1 = (K (τ, L τ)).1 := by simp only [inChart, C.symm_coord hy]
  rw [← f3]
  have f4 : (inChart q K (τ, C.coord (L τ))).1 - (inChart q K (τ, C.coord (L τ))).1 * B (C.velocity L τ) =
      (inChart q K (z.1, z.2)).1 - A (inChart q K (z.1, z.2)).2 := by
    rw [← smul_eq_mul, ← map_smul, ← f2]; exact f1
  have f5 := e7 (1, 0)
  have f6 := e7 (inChart q K z)
  rw [map_zero] at f5
  have f7 : 1 - B (C.velocity L τ) ≠ 0 := fun k => by
    have : fderiv ℝ U z (1, 0) * (1 - B (C.velocity L τ)) = 1 := by linarith
    rw [k, mul_zero] at this
    exact zero_ne_one this
  refine mul_right_cancel₀ f7 ?_
  have f8 : inChart q K (z.1, z.2) = inChart q K z := rfl
  rw [f8] at f4
  linarith

/-- Finitely many linear conditions force a field to vanish close to an event. -/
theorem exists_conditions (C : RayChart E q) (C' : ∀ x : X, RayChart E x) (h2 : 2 ≤ finrank ℝ E) :
    ∃ (m : ℕ) (Λ : fields E X →ₗ[ℝ] (Fin m → (ℝ × E) × (ℝ × E) × ℝ × ℝ)),
      ∀ᶠ x in 𝓝 q, ∀ K, Λ K = 0 → K.1 (0, x) = 0 := by
  obtain ⟨r, hr, hray⟩ := C.exists_ray
  have hpos : ∀ v ≠ 0, 0 < C.g (C.coord q) v v := fun v hv => C.form_pos (C.near q C.center_mem).2 hv
  have g1 := generic_covector C.symm_center hpos h2
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : Nonempty (UnitVector (C.g (C.coord q))) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨c, -, hc⟩ := exists_unit hpos hv
    exact ⟨⟨_, hc⟩⟩
  have hfin : finrank ℝ (ℝ × E →L[ℝ] ℝ) = finrank ℝ E + 1 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × E) (F' := ℝ)).finrank_eq]
    refine (Subspace.dual_finrank_eq (K := ℝ) (V := ℝ × E)).trans ?_
    rw [Module.finrank_prod, Module.finrank_self, add_comm]
  obtain ⟨v, hv⟩ := exists_general_position g1 g1 hfin hfin (finrank ℝ E + 1 + 1)
  have hth : ∀ i, Through C (C.ray r (v i).1) r := fun i =>
    ⟨hr, (hray r hr le_rfl _ (v i).2).1, (hray r hr le_rfl _ (v i).2).2.1, (hray r hr le_rfl _ (v i).2).2.2.1⟩
  choose U κ L α β k0 k1 k3 k4 k5 k6 O hO k7 using fun i => exists_clock_field C (hth i)
  have hvel : ∀ i, C.velocity (C.ray r (v i).1) 0 = (v i).1 := fun i => (hray r hr le_rfl _ (v i).2).2.2.2.1
  -- the time component on the rays
  let k (K : ℝ × X → ℝ × E) (i : Fin (finrank ℝ E + 1 + 1)) (u : ℝ) : ℝ := (K (u, L i u)).1
  have hk : ∀ K ∈ fields E X, ∀ i, ∀ u ∈ Ioo (α i) (β i), DifferentiableAt ℝ (k K i) u := fun K hK i u hu => by
    have hu' := k5 i u (Ioo_subset_Icc_self hu)
    have d1 : DifferentiableAt ℝ (fun u => inChart q K (u, C.coord (L i u))) u :=
      DifferentiableAt.comp (g := inChart q K) (f := fun u => (u, C.coord (L i u))) u
        ((contDiffAt_inChart hK (z := (u, C.coord (L i u))) (C.coord_target hu')).differentiableAt one_ne_zero)
        (differentiableAt_id.prodMk (k6 i u hu))
    refine d1.fst.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    simp only [k, inChart, C.symm_coord (k5 i s (Ioo_subset_Icc_self hs))]
  let z₀ : ℝ × E := (0, C.coord q)
  let Λ : fields E X →ₗ[ℝ] (Fin (finrank ℝ E + 1 + 1) → (ℝ × E) × (ℝ × E) × ℝ × ℝ) :=
    { toFun := fun K i => (K.1 (α i, L i (α i)), K.1 (β i, L i (β i)), k K.1 i (U i z₀), deriv (k K.1 i) (U i z₀))
      map_add' := fun K K' => funext fun i => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        exact deriv_fun_add (hk K.1 K.2 i _ (k4 i)) (hk K'.1 K'.2 i _ (k4 i))
      map_smul' := fun c K => funext fun i => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        exact deriv_const_mul c (hk K.1 K.2 i _ (k4 i)) }
  obtain ⟨O', hO', h3⟩ := web_zero (W := ℝ × E) (n := finrank ℝ E + 1) (by omega) (by simp [add_comm]) k1
    (fun s hs => by
      simp only [k3, hvel]
      exact LinearIndependent.units_smul (hv s hs).1 fun i => Units.mk0 _ (k0 i))
    (iInter_mem.2 hO) (fun i => isOpen_Ioo.mem_nhds (k4 i))
  refine ⟨_, Λ, ?_⟩
  have hc : Tendsto (fun x => ((0 : ℝ), C.coord x)) (𝓝 q) (𝓝 z₀) :=
    (continuousAt_const.prodMk (continuousAt_extChartAt (I := 𝓘(ℝ, E)) q)).tendsto
  filter_upwards [hc.eventually_mem hO', ball_mem_nhds q C.r_pos] with x hx hxr K hK
  have hK' : ∀ i, K.1 (α i, L i (α i)) = 0 ∧ K.1 (β i, L i (β i)) = 0 ∧ k K.1 i (U i z₀) = 0 ∧
      deriv (k K.1 i) (U i z₀) = 0 := fun i => by
    have := congrFun hK i
    exact ⟨congrArg (·.1) this, congrArg (·.2.1) this, congrArg (·.2.2.1) this, congrArg (·.2.2.2) this⟩
  have h4 := h3 (inChart q K.1) (k K.1) (hk K.1 K.2) (fun i => (hK' i).2.2.1) (fun i => (hK' i).2.2.2)
    (fun i z hz => k7 i K.1 K.2 (hK' i).1 (hK' i).2.1 z (mem_iInter.1 hz i)) _ hx
  simp only [inChart, C.symm_coord hxr] at h4
  refine Prod.ext (Prod.ext_iff.1 h4).1 ?_
  have h5 : transition x q (K.1 (0, x)).2 = 0 := (Prod.ext_iff.1 h4).2
  by_contra hne
  -- the change of coordinates is injective
  have h6 := C.apply_transition hxr (C' x) (K.1 (0, x)).2
  rw [h5, map_zero] at h6
  exact ((C' x).form_pos ((C' x).near _ (C' x).center_mem).2 hne).ne h6

/-- The velocity fields form a space of finite dimension. -/
theorem finiteDimensional_fields [CompactSpace X] (C : ∀ q : X, RayChart E q) (h2 : 2 ≤ finrank ℝ E) :
    FiniteDimensional ℝ (fields E X) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  choose m Λ h using fun q => exists_conditions (C q) C h2
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun q _ => h q
  let Λ' : fields E X →ₗ[ℝ] ((q : t) → Fin (m q) → (ℝ × E) × (ℝ × E) × ℝ × ℝ) := LinearMap.pi fun q => Λ q
  refine Module.Finite.of_injective Λ' ((injective_iff_map_eq_zero _).2 fun K hK => Subtype.ext ?_)
  refine eq_zero_of_time C K.2 (T := 0) fun x => ?_
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact hx K (congrFun hK ⟨q, hq⟩)

end PhysicalMemory
