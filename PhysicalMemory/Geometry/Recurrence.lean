module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Isometric flows on a space of finite dimension

The flow of a one-parameter group of linear isometries returns close to the identity at arbitrarily late times. So a
monotone function of the time that is a continuous function of the flow is constant. We use this to split a vector
into its mean and the derivative of another vector, and to minimize the mean on a set of vectors in a cone.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

/-- A curve in a space of finite dimension has a derivative if all its evaluations do. -/
theorem exists_hasDerivAt_of_eval {V F P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ev : V →ₗ[ℝ] (P → F)) (hev : Function.Injective ev) {c : ℝ → V} {t : ℝ}
    {f' : P → F} (h : ∀ p, HasDerivAt (fun s => ev (c s) p) (f' p) t) : ∃ w, ev w = f' ∧ HasDerivAt c w t := by
  have hemb := LinearMap.isClosedEmbedding_of_injective (f := ev) (LinearMap.ker_eq_bot.2 hev)
  have h1 : Tendsto (fun s => ev (s⁻¹ • (c (t + s) - c t))) (𝓝[≠] 0) (𝓝 f') := by
    refine tendsto_pi_nhds.2 fun p => ?_
    simpa only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply] using hasDerivAt_iff_tendsto_slope_zero.1 (h p)
  obtain ⟨w, hw⟩ : f' ∈ range ev := hemb.isClosed_range.mem_of_tendsto h1 (.of_forall fun s => ⟨_, rfl⟩)
  refine ⟨w, hw, hasDerivAt_iff_tendsto_slope_zero.2 (hemb.isInducing.tendsto_nhds_iff.2 ?_)⟩
  rw [hw]; exact h1

/-- A differentiable group of linear isometries. -/
structure IsometricFlow (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  map : ℝ → V →ₗ[ℝ] V
  zero : ∀ v, map 0 v = v
  add : ∀ s t v, map (s + t) v = map s (map t v)
  norm : ∀ t v, ‖map t v‖ = ‖v‖
  gen : V →ₗ[ℝ] V
  deriv_zero : ∀ v, HasDerivAt (fun t => map t v) (gen v) 0

namespace IsometricFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (S : IsometricFlow V)

omit [FiniteDimensional ℝ V] in
theorem hasDerivAt' (t : ℝ) (v : V) : HasDerivAt (fun t => S.map t v) (S.gen (S.map t v)) t := by
  have h1 := S.deriv_zero (S.map t v)
  have h2 : HasDerivAt (fun s => S.map (s - t) (S.map t v)) (S.gen (S.map t v)) t := by
    refine HasDerivAt.comp_sub_const (f := fun s => S.map s (S.map t v)) t t ?_
    rw [sub_self]; exact h1
  refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  beta_reduce
  rw [← S.add, sub_add_cancel]

theorem gen_map (t : ℝ) (v : V) : S.gen (S.map t v) = S.map t (S.gen v) := by
  have h1 : HasDerivAt (fun s => (S.map t).toContinuousLinearMap (S.map s v)) (S.map t (S.gen v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (S.map t).toContinuousLinearMap.hasFDerivAt (S.deriv_zero v)
  refine (S.deriv_zero (S.map t v)).unique (h1.congr_of_eventuallyEq (.of_forall fun s => ?_))
  change S.map s (S.map t v) = S.map t (S.map s v)
  rw [← S.add, ← S.add, add_comm]

theorem hasDerivAt (t : ℝ) (v : V) : HasDerivAt (fun t => S.map t v) (S.map t (S.gen v)) t := by
  rw [← S.gen_map]; exact S.hasDerivAt' t v

/-- The flow returns. -/
theorem exists_return : ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ ∀ v, Tendsto (fun l => S.map (s l) v) atTop (𝓝 v) := by
  let T (n : ℕ) : V →L[ℝ] V := (S.map n).toContinuousLinearMap
  have hT : ∀ n, T n ∈ Metric.closedBall (0 : V →L[ℝ] V) 1 := fun n => by
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact (S.norm n v).le
  obtain ⟨A, -, φ, hφ, hA⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hT
  have h2 : Tendsto (fun l : ℕ => 2 * l) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  refine ⟨fun l => (φ (2 * l) : ℝ) - φ l, ?_, fun v => ?_⟩
  · refine tendsto_atTop_mono (fun l => ?_) tendsto_natCast_atTop_atTop
    have h3 : φ l + l ≤ φ (2 * l) := by
      have := hφ.add_le_nat l l
      rwa [← two_mul, add_comm] at this
    have h4 : (φ l : ℝ) + l ≤ φ (2 * l) := by exact_mod_cast h3
    linarith
  · have h3 : Tendsto (fun l => T (φ (2 * l)) v - T (φ l) v) atTop (𝓝 0) := by
      have k1 : Tendsto (fun l => T (φ l) v) atTop (𝓝 (A v)) :=
        ((ContinuousLinearMap.apply ℝ V v).continuous.tendsto A).comp hA
      simpa using (k1.comp h2).sub k1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine h3.norm.congr' (.of_forall fun l => ?_) |>.trans (by rw [norm_zero])
    change ‖S.map (φ (2 * l)) v - S.map (φ l) v‖ = _
    rw [← S.norm (φ l) (S.map _ v - v), map_sub, ← S.add, add_sub_cancel]

/-- A monotone function of the time that returns with the flow is constant. -/
theorem eq_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    (h : ∀ (t : ℝ) (s : ℕ → ℝ), (∀ v, Tendsto (fun l => S.map (s l) v) atTop (𝓝 v)) →
      Tendsto (fun l => f (t + s l)) atTop (𝓝 (f t))) (t t' : ℝ) : f t = f t' := by
  obtain ⟨s, hs, hs'⟩ := S.exists_return
  have key : ∀ {t t'}, t ≤ t' → f t = f t' := fun {t t'} htt => by
    refine le_antisymm (hf htt) (ge_of_tendsto (h t s hs') ?_)
    filter_upwards [hs.eventually_ge_atTop (t' - t)] with l hl using hf (by linarith)
  rcases le_total t t' with h | h
  · exact key h
  · exact (key h).symm

omit [FiniteDimensional ℝ V] in
theorem tendsto_map_add {s : ℕ → ℝ} (hs : ∀ v, Tendsto (fun l => S.map (s l) v) atTop (𝓝 v)) (t : ℝ) (v : V) :
    Tendsto (fun l => S.map (t + s l) v) atTop (𝓝 (S.map t v)) := by
  refine (hs (S.map t v)).congr fun l => ?_
  rw [← S.add, add_comm]

/-- A nonnegative derivative along the flow is zero. -/
theorem eq_zero_of_nonneg (A : V →ₗ[ℝ] ℝ) {j : V} {f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt (fun t => A (S.map t j)) (f' t) t)
    (h0 : ∀ t, 0 ≤ f' t) (t : ℝ) : f' t = 0 := by
  have h1 := S.eq_of_monotone (f := fun t => A (S.map t j))
    (monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt) fun t => by rw [(hf t).deriv]; exact h0 t)
    fun t s hs => ((LinearMap.continuous_of_finiteDimensional A).tendsto _).comp (S.tendsto_map_add hs t j)
  exact (hf t).unique ((hasDerivAt_const t (A (S.map 0 j))).congr_of_eventuallyEq (.of_forall fun s => h1 s 0))

theorem isCompl : IsCompl (LinearMap.ker S.gen) (LinearMap.range S.gen) := by
  refine (Submodule.isCompl_iff_disjoint _ _ (by rw [add_comm, S.gen.finrank_range_add_finrank_ker])).2 ?_
  rw [Submodule.disjoint_def]
  rintro v hv ⟨j, rfl⟩
  -- the vector `S t j` is bounded, and its derivative is constant
  have h0 : ∀ t, S.map t (S.gen j) = S.gen j := fun t => by
    have k : ∀ t, HasDerivAt (fun t => S.map t (S.gen j)) 0 t := fun t => by
      have := S.hasDerivAt t (S.gen j)
      rwa [LinearMap.mem_ker.1 hv, map_zero] at this
    have := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) t 0
    rwa [S.zero] at this
  have h1 : ∀ t : ℝ, S.map t j = j + t • S.gen j := fun t => by
    have k : ∀ t, HasDerivAt (fun t : ℝ => S.map t j - t • S.gen j) 0 t := fun t => by
      have := (S.hasDerivAt t j).sub ((hasDerivAt_id t).smul_const (S.gen j))
      rwa [h0, one_smul, sub_self] at this
    have := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) t 0
    simp only [S.zero, zero_smul, sub_zero] at this
    exact sub_eq_iff_eq_add.1 this
  by_contra hne
  have hn := norm_pos_iff.2 hne
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * ‖j‖ / ‖S.gen j‖)
  rw [div_lt_iff₀ hn] at hn'
  have h2 : (n : ℝ) • S.gen j = S.map n j - j := by rw [h1, add_sub_cancel_left]
  have h3 := norm_sub_le (S.map n j) j
  rw [← h2, S.norm, norm_smul, Real.norm_natCast] at h3
  linarith

/-- The mean of the values along the flow, and the minimum of the mean on a set in a cone. -/
theorem exists_mean {ι : Type*} [Nonempty ι] (a : ι → V →ₗ[ℝ] ℝ) (ha : ∀ v, S.gen v = 0 → ∀ i j, a i v = a j v) :
    ∃ m : V →ₗ[ℝ] ℝ, (∀ v, ∃ j, ∀ i t, HasDerivAt (fun t => a i (S.map t j)) (a i (S.map t v) - m v) t) ∧
      ∀ P : Set V, IsClosed P → (∀ c : ℝ, 0 < c → ∀ v ∈ P, c • v ∈ P) → (∀ t, ∀ v ∈ P, S.map t v ∈ P) →
        (∀ v ∈ P, ∀ i, 0 ≤ a i v) → (∀ v ∈ P, (∀ i t, a i (S.map t v) = 0) → v = 0) →
        ∀ O : Set V, O.Nonempty → O ⊆ P → ∃ K ∈ closure O, ∀ K' ∈ closure O, m K ≤ m K' := by
  let i₀ : ι := Classical.arbitrary ι
  let π := (LinearMap.ker S.gen).projection _ S.isCompl
  have hπ : ∀ v, S.gen (π v) = 0 := fun v => Submodule.projection_apply_mem S.isCompl v
  have hπ' : ∀ v, ∃ j, v = π v + S.gen j := fun v => by
    have h1 : v - π v ∈ LinearMap.range S.gen := Submodule.sub_projection_mem S.isCompl v
    obtain ⟨j, hj⟩ := h1
    exact ⟨j, by rw [hj, add_sub_cancel]⟩
  have hfix : ∀ v, S.gen v = 0 → ∀ t, S.map t v = v := fun v hv t => by
    have k : ∀ t, HasDerivAt (fun t => S.map t v) 0 t := fun t => by
      have := S.hasDerivAt t v
      rwa [hv, map_zero] at this
    have := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) t 0
    rwa [S.zero] at this
  have hsplit : ∀ v, ∃ j, ∀ i t, HasDerivAt (fun t => a i (S.map t j)) (a i (S.map t v) - (a i₀ ∘ₗ π) v) t := by
    intro v
    obtain ⟨j, hj⟩ := hπ' v
    refine ⟨j, fun i t => ?_⟩
    have h1 : HasDerivAt (fun t => (a i).toContinuousLinearMap (S.map t j)) (a i (S.map t (S.gen j))) t :=
      HasFDerivAt.comp_hasDerivAt t (a i).toContinuousLinearMap.hasFDerivAt (S.hasDerivAt t j)
    refine h1.congr_deriv ?_
    have h2 : S.map t v = π v + S.map t (S.gen j) := by
      conv_lhs => rw [hj]
      rw [map_add, hfix _ (hπ v)]
    rw [h2, map_add, ha _ (hπ v) i i₀, LinearMap.comp_apply, add_sub_cancel_left]
  refine ⟨a i₀ ∘ₗ π, hsplit, fun P hP hsmul hmap hnonneg hzero O hO hOP => ?_⟩
  set m := a i₀ ∘ₗ π
  have hm : Continuous m := LinearMap.continuous_of_finiteDimensional m
  -- the mean is positive on the cone
  have hpos : ∀ v ∈ P, v ≠ 0 → 0 < m v := fun v hv hne => by
    by_contra hle
    obtain ⟨j, hj⟩ := hsplit v
    refine hne (hzero v hv fun i t => ?_)
    have h1 : ∀ t, 0 ≤ a i (S.map t v) := fun t => hnonneg _ (hmap t v hv) i
    have h2 := S.eq_zero_of_nonneg (a i) (hj i) (fun t => by linarith [h1 t]) t
    linarith [h1 t]
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, ∀ v ∈ P, c * ‖v‖ ≤ m v := by
    have hcomp : IsCompact (Metric.sphere (0 : V) 1 ∩ P) := (isCompact_sphere 0 1).inter_right hP
    have hnorm : ∀ v ∈ P, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 ∩ P := fun v hv hne =>
      ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)],
        hsmul _ (inv_pos.2 (norm_pos_iff.2 hne)) v hv⟩
    rcases (Metric.sphere (0 : V) 1 ∩ P).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun v hv => ?_⟩
      by_cases h : v = 0
      · simp [h]
      · have := hnorm v hv h
        rw [he] at this; exact this.elim
    · obtain ⟨u, hu, hu'⟩ := hcomp.exists_isMinOn hne hm.continuousOn
      have hu0 : u ≠ 0 := fun h => by
        have := mem_sphere_zero_iff_norm.1 hu.1
        rw [h, norm_zero] at this; exact zero_ne_one this
      refine ⟨m u, hpos u hu.2 hu0, fun v hv => ?_⟩
      by_cases h : v = 0
      · simp [h]
      · have h1 : m u ≤ m (‖v‖⁻¹ • v) := hu' (hnorm v hv h)
        rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 h)] at h1
        exact h1
  have hcl : closure O ⊆ P := closure_minimal hOP hP
  obtain ⟨K₀, hK₀⟩ := hO
  have hK₀' := subset_closure hK₀
  have hcompact : IsCompact (closure O ∩ {v | m v ≤ m K₀}) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_closure.inter (isClosed_le hm continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : V)) (r := m K₀ / c)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc, mul_comm]
    exact (hc' v (hcl hv.1)).trans hv.2
  obtain ⟨K, hK, hK'⟩ := hcompact.exists_isMinOn ⟨K₀, hK₀', le_refl (m K₀)⟩ hm.continuousOn
  refine ⟨K, hK.1, fun K' h' => ?_⟩
  by_cases h : m K' ≤ m K₀
  · exact hK' ⟨h', h⟩
  · exact hK.2.trans (not_le.1 h).le

end IsometricFlow

end PhysicalMemory
