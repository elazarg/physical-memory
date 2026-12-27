module

public import PhysicalMemory.Geometry.Average

/-!
# Enough conformal fields

Conformal fields close to one event whose accelerations at this event are independent, one fewer than the dimension.
They force the curvature to be constant on a neighborhood of the place.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ}
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {a b ε : ℝ} {B : Set E} {K : ℝ × E → ℝ × E}

/-- If the curvature is that of a space of constant curvature, all conformal fields satisfy a linear equation. -/
theorem IsChain.snd_eq {J : Set ℝ} {K : ℕ → ℝ × E → ℝ × E} (hK : IsChain g (J ×ˢ B) K) (hg : LeviCivita g Γ B)
    (h2 : Planar E) (hJ : IsOpen J) (hB : IsOpen B) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ B)
    (hΓ : DifferentiableAt ℝ Γ x) {k : ℝ}
    (hk : ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)) : (K 3 (t, x)).2 = -k • (K 1 (t, x)).2 := by
  have h1 := fun ζ ξ η => hg.ricci hx hΓ (f' := fun y => g y (K 1 (t, y)).2) (l := fun y => (K 2 (t, y)).1) (by
      filter_upwards [hB.mem_nhds hx] with y hy using hK.hessian hg hJ hB (j := 0) (by omega) ht hy)
      (hK.hasFDerivAt_fst hg hJ hB (j := 2) (by omega) ht hx) ζ ξ η
  have h3 : Gradient (g x) (curv Γ x) 0 (g x (K 3 (t, x)).2 + k • g x (K 1 (t, x)).2) := fun ζ ξ η => by
    have := h1 ζ ξ η
    simp only [hk, map_smul, map_sub, smul_eq_mul] at this
    simp only [map_zero, zero_apply, add_apply, smul_apply, smul_eq_mul]
    linarith
  have h4 := h3.eq_zero (hg.symm x hx) (hg.pos x hx) h2
  refine sub_eq_zero.1 (eq_zero_of_forall (hg.pos x hx) fun w => ?_)
  have h5 := congrArg (fun T : E →L[ℝ] ℝ => T w) h4
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h5
  rw [map_sub, map_smul, smul_eq_mul, hg.symm x hx w, hg.symm x hx w]
  linarith

theorem planar_of_finrank [FiniteDimensional ℝ E] (h : 2 ≤ finrank ℝ E) : Planar E := fun v => by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ {v} := by
    by_contra k
    push Not at k
    have h1 := finrank_span_le_card (R := ℝ) ({v} : Set E)
    rw [(Submodule.eq_top_iff').2 k, finrank_top] at h1
    simp at h1
    omega
  refine ⟨w, fun a b hv h => ?_⟩
  have hb : b = 0 := by
    by_contra hb
    refine hw (Submodule.mem_span_singleton.2 ⟨-(b⁻¹ * a), ?_⟩)
    have h1 := congrArg (fun u => b⁻¹ • u) h
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at h1
    rw [neg_smul]; exact neg_eq_of_add_eq_zero_right h1
  rw [hb, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right hv, hb⟩

/-- The vectors orthogonal to `d - 1` independent vectors are multiples of one vector. -/
theorem exists_smul_of_orthogonal [FiniteDimensional ℝ E] {β : E →L[ℝ] E →L[ℝ] ℝ} (hp : ∀ v, v ≠ 0 → 0 < β v v) {m : ℕ}
    (hm : finrank ℝ E = m + 1) {e : Fin m → E} (he : LinearIndependent ℝ e) {w w' : E} (hw : ∀ i, β (e i) w = 0)
    (hw' : ∀ i, β (e i) w' = 0) (h0 : w ≠ 0) : ∃ c : ℝ, w' = c • w := by
  let V := Submodule.span ℝ (range e)
  let N : Submodule ℝ E :=
    { carrier := {w | ∀ v ∈ V, β v w = 0}
      add_mem' := fun ha hb v hv => by rw [map_add, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => map_zero _
      smul_mem' := fun c x hx v hv => by rw [map_smul, hx v hv, smul_zero] }
  have hN : ∀ {w}, (∀ i, β (e i) w = 0) → w ∈ N := fun {w} hw v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hw i
    | zero => rw [map_zero, zero_apply]
    | add x y _ _ hx hy => rw [map_add, add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, smul_apply, hx, smul_zero]
  have h1 : Disjoint V N := Submodule.disjoint_def.2 fun x hx hx' => by
    by_contra k
    exact (hp x k).ne' (hx' x hx)
  have h2 := Submodule.finrank_add_finrank_le_of_disjoint h1
  rw [hm, finrank_span_eq_card he, Fintype.card_fin] at h2
  have h3 : finrank ℝ N ≤ 1 := by omega
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 h3
  obtain ⟨c, hc⟩ := hu ⟨w, hN hw⟩
  obtain ⟨c', hc'⟩ := hu ⟨w', hN hw'⟩
  have hc := congrArg Subtype.val hc
  have hc' := congrArg Subtype.val hc'
  simp only [Submodule.coe_smul] at hc hc'
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [← hc, zero_smul])
  exact ⟨c' * c⁻¹, by rw [← hc, ← hc', smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩

/-- The derivative in time of an average is close to that of the field. -/
theorem norm_fderiv_average [CompleteSpace E] (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B))
    {c : ℝ × E} {η : ℝ} (h : ∀ z ∈ Ioo a b ×ˢ B, ‖fderiv ℝ K z (1, 0) - c‖ ≤ η) :
    ∀ z ∈ Ioo a (b - ε) ×ˢ B, ‖fderiv ℝ (average ε K) z (1, 0) - c‖ ≤ η := fun z hz => by
  have h1 := (continuousOn_fderiv_translates hε hB hK hz).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have h2 := ((continuousOn_fderiv_translates hε hB hK hz).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : E))))).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [(hasFDerivAt_average hε hB hK hz).fderiv, ContinuousLinearMap.intervalIntegral_apply h1]
  have h3 : (∫ r in (0 : ℝ)..1, fderiv ℝ K (z.1 + ε * r, z.2) (1, 0)) - c =
      ∫ r in (0 : ℝ)..1, (fderiv ℝ K (z.1 + ε * r, z.2) (1, 0) - c) := by
    rw [intervalIntegral.integral_sub h2 (by simp)]; simp
  rw [h3]
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun r => fderiv ℝ K (z.1 + ε * r, z.2) (1, 0) - c) (C := η) fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      exact h _ (mem_translate hε hz (Ioc_subset_Icc_self hr))
  simpa using h4

theorem norm_averages_one [CompleteSpace E] (hε : 0 < ε) (hB : IsOpen B) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B))
    {c : ℝ × E} {η : ℝ} (h : ∀ z ∈ Ioo a b ×ˢ B, ‖fderiv ℝ K z (1, 0) - c‖ ≤ η) :
    ∀ z ∈ Ioo a (b - 4 * ε) ×ˢ B, ‖averages ε K 1 z - c‖ ≤ η := by
  have key : ∀ n : ℕ, ContDiffOn ℝ 1 ((average ε)^[n] K) (Ioo a (b - n * ε) ×ˢ B) ∧
      ∀ z ∈ Ioo a (b - n * ε) ×ˢ B, ‖fderiv ℝ ((average ε)^[n] K) z (1, 0) - c‖ ≤ η := fun n => by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact ⟨hK, h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', show b - ((n + 1 : ℕ) : ℝ) * ε = b - n * ε - ε by push_cast; ring]
      exact ⟨contDiffOn_average hε hB ih.1, norm_fderiv_average hε hB ih.1 ih.2⟩
  intro z hz
  have e : averages ε K 1 z = fderiv ℝ ((average ε)^[4] K) z (1, 0) := by
    rw [Function.iterate_succ_apply', fderiv_average_time hε hB (key 3).1 (by
      rw [show b - ((3 : ℕ) : ℝ) * ε - ε = b - 4 * ε by push_cast; ring]; exact hz)]
    rfl
  rw [e]
  exact (key 4).2 z (by push_cast; exact hz)

/-- Conformal fields close to an event with independent accelerations, one fewer than the dimension. -/
theorem exists_ball_curvature [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (hg : LeviCivita g Γ U)
    (hgd : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ g) x) (hΓ : ∀ x ∈ U, DifferentiableAt ℝ Γ x) {m : ℕ} (hm : 1 ≤ m)
    (hdim : finrank ℝ E = m + 1) {t₀ : ℝ} {x₀ : E} (hx₀ : x₀ ∈ U) {V : Set (ℝ × E)} (hV : V ∈ 𝓝 (t₀, x₀))
    {K : Fin m → ℝ × E → ℝ × E} (hK : ∀ i, IsConformal g V (K i))
    (hli : LinearIndependent ℝ fun i => (fderiv ℝ (K i) (t₀, x₀) (1, 0)).2) :
    ∃ r > 0, ∃ k : ℝ, ball x₀ r ⊆ U ∧ ∀ x ∈ ball x₀ r, ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ) := by
  have hc : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W, hWV, hWo, hW0⟩ := _root_.mem_nhds_iff.1 hV
  -- vectors close to the given ones are independent
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 hli.eventually
  have h2 : ∀ i, ∀ᶠ z in 𝓝 (t₀, x₀), ‖fderiv ℝ (K i) z (1, 0) - fderiv ℝ (K i) (t₀, x₀) (1, 0)‖ ≤ η / 2 := fun i => by
    have k1 := (((hK i).contDiffOn.mono hWV).continuousOn_fderiv_of_isOpen hWo le_rfl).continuousAt (hWo.mem_nhds hW0)
    have k2 := (k1.clm_apply continuousAt_const (g := fun _ => ((1 : ℝ), (0 : E)))).tendsto
    have k3 := (tendsto_iff_norm_sub_tendsto_zero.1 k2).eventually (gt_mem_nhds (half_pos hη))
    exact k3.mono fun z hz => hz.le
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hW0) (eventually_all.2 h2))
  obtain ⟨r', hr', h4⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx₀)
  set ρ := min (r / 2) r' with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hr) hr'
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hBU : ball x₀ ρ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans h4
  have hbox : Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ ball x₀ ρ ⊆ ball (t₀, x₀) r := fun z hz => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨(abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩).trans hρr, (mem_ball.1 hz.2).trans hρr⟩
  have hK' : ∀ i, IsConformal g (Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ ball x₀ ρ) (K i) := fun i =>
    (hK i).mono fun z hz => hWV (h3 (hbox hz)).1
  set ε := ρ / 8 with hε
  have hε0 : 0 < ε := by positivity
  have hchain := fun i => isChain_averages hε0 isOpen_ball (hK' i)
  have ht : t₀ ∈ Ioo (t₀ - ρ) (t₀ + ρ - 4 * ε) := ⟨by linarith, by linarith⟩
  have h2E : 2 ≤ finrank ℝ E := by omega
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hsub : LeviCivita g Γ (ball x₀ ρ) := ⟨fun x hx => hg.symm x (hBU hx), fun x hx => hg.pos x (hBU hx),
    fun x hx => hg.torsion x (hBU hx), fun x hx => hg.metric x (hBU hx), fun x hx => hg.compatible x (hBU hx)⟩
  have hspan : Spanning g (Ioo (t₀ - ρ) (t₀ + ρ - 4 * ε)) (ball x₀ ρ) := fun x hx => by
    refine ⟨t₀, ht, fun w w' hw hw' h0 => ?_⟩
    have k1 : LinearIndependent ℝ fun i => (averages ε (K i) 1 (t₀, x)).2 := by
      refine h1 ?_
      refine (dist_pi_le_iff (half_pos hη).le).2 (fun i => ?_) |>.trans_lt (half_lt_self hη)
      have k2 := norm_averages_one hε0 isOpen_ball (hK' i).contDiffOn (fun z hz => mem_iInter.1
        (by simpa only [ofPred_forall] using (h3 (hbox hz)).2) i) (t₀, x) ⟨ht, hx⟩
      rw [dist_eq_norm, ← Prod.snd_sub]
      exact (norm_snd_le _).trans k2
    exact exists_smul_of_orthogonal (hsub.pos x hx) hdim k1 (fun i => hw _ (hchain i)) (fun i => hw' _ (hchain i)) h0
  obtain ⟨k, hk, -⟩ := exists_constant_curvature hsub (planar_of_finrank h2E) isOpen_Ioo isOpen_ball
    (convex_ball x₀ ρ).isPreconnected (fun x hx => hgd x (hBU hx)) (fun x hx => hΓ x (hBU hx)) hspan
  exact ⟨ρ, hρ, k, hBU, hk⟩

end PhysicalMemory
