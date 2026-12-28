module

public import PhysicalMemory.Geometry.Endpoints
public import PhysicalMemory.Geometry.Riemannian

/-!
# The derivative of the distance

Close to a point of a chart, the square of the distance is as often continuously differentiable as the metric. Its
derivative in the two points is given by the velocities of the shortest path at its ends.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_eq_of_le {f : ℝ → ℝ} {f' J C η : ℝ} (hη : 0 < η) (hf : HasDerivAt f f' 0)
    (h : ∀ ε : ℝ, |ε| ≤ η → f ε ≤ f 0 + ε * J + C * ε ^ 2) : f' = J := by
  have h1 : HasDerivAt (fun ε => f 0 + ε * J + C * ε ^ 2 - f ε) (J - f') 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const J).const_add (f 0)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul C)).sub hf
    refine h2.congr_deriv ?_
    simp
  have h3 : IsLocalMin (fun ε => f 0 + ε * J + C * ε ^ 2 - f ε) 0 := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) hη] with ε hε
    have := h ε (by simpa using hε)
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self]
    linarith
  linarith [h3.hasDerivAt_eq_zero h1]

namespace LocalMetric

variable {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {o : E} {R K ℓ : ℝ}
  {γ p : ℝ → E} (H : LocalMetric D g g' o R K)

include H

/-- The equation of a shortest path in the form of a derivative. -/
theorem hasDerivAt_momentum (hγ : IsShortest D o R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) (v : E)
    {t : ℝ} (ht : t ∈ Ioo 0 ℓ) : HasDerivAt (fun t => 2 * g (γ t) (p t) v) (g' (γ t) v (p t) (p t)) t := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hB : ContinuousOn (fun t => g' (γ t) v (p t) (p t)) (Icc 0 ℓ) :=
    (((H.continuousOn'.comp hγc.continuousOn hγ.mem).clm_apply continuousOn_const).clm_apply
      hp.continuousOn).clm_apply hp.continuousOn
  have hn : Icc 0 ℓ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h1 : HasDerivAt (fun u => 2 * g (γ 0) (p 0) v + ∫ r in (0)..u, g' (γ r) v (p r) (p r))
      (g' (γ t) v (p t) (p t)) t :=
    (integral_hasDerivAt_right
      ((hB.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable)
      (hB.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono (by rw [nhdsWithin_eq_nhds.2 hn]))
      (hB.continuousAt hn)).const_add _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hn] with u hu
  linarith [H.equation hγ hp hd v ⟨le_rfl, hγ.pos.le⟩ hu]

/-- The first variation without fixed ends. -/
theorem integral_variation (hγ : IsShortest D o R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) (v : E)
    {ψ ψ' : ℝ → ℝ} (hψ' : Continuous ψ') (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) :
    ∫ t in (0)..ℓ, (2 * g (γ t) (p t) v * ψ' t + g' (γ t) v (p t) (p t) * ψ t) =
      2 * g (γ ℓ) (p ℓ) v * ψ ℓ - 2 * g (γ 0) (p 0) v * ψ 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have hA : ContinuousOn (fun t => 2 * g (γ t) (p t) v) (Icc 0 ℓ) :=
    continuousOn_const.mul (((H.continuousOn.comp hγc.continuousOn hγ.mem).clm_apply hp.continuousOn).clm_apply
      continuousOn_const)
  have hB : ContinuousOn (fun t => g' (γ t) v (p t) (p t)) (Icc 0 ℓ) :=
    (((H.continuousOn'.comp hγc.continuousOn hγ.mem).clm_apply continuousOn_const).clm_apply
      hp.continuousOn).clm_apply hp.continuousOn
  exact integral_eq_sub_of_hasDerivAt_of_le hγ.pos.le (hA.mul hψc.continuousOn)
    (fun t ht => ((H.hasDerivAt_momentum hγ hp hd v ht).mul (hψ t)).congr_deriv (by ring))
    (((hA.mul hψ'.continuousOn).add (hB.mul hψc.continuousOn)).intervalIntegrable_of_Icc hγ.pos.le)

/-- The derivative of the square of the distance, if it exists, in the direction of one end. -/
theorem fderiv_sq_dist (hγ : IsShortest D o R γ ℓ) (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t)
    {T : E × E →L[ℝ] ℝ} (hT : HasFDerivAt (fun q : E × E => D q.1 q.2 ^ 2) T (γ 0, γ ℓ)) (ξ η : E) :
    T (ξ, η) = 2 * ℓ * (g (γ ℓ) (p ℓ) η - g (γ 0) (p 0) ξ) := by
  have hℓ := hγ.pos
  have key : ∀ (v : E) (a b : ℝ), T (a • v, b • v) = ℓ * (2 * g (γ ℓ) (p ℓ) v * b - 2 * g (γ 0) (p 0) v * a) := by
    intro v a b
    have hψ : ∀ t, HasDerivAt (fun t : ℝ => a + t * ((b - a) / ℓ)) ((b - a) / ℓ) t := fun t => by
      simpa using ((hasDerivAt_id t).mul_const ((b - a) / ℓ)).const_add a
    obtain ⟨C, -, η, hη, h⟩ := H.sq_dist_le hγ hp hd v continuous_const hψ
    rw [H.integral_variation hγ hp hd v continuous_const hψ, zero_mul, add_zero,
      mul_div_cancel₀ _ hℓ.ne', add_sub_cancel] at h
    have hc : HasDerivAt (fun ε : ℝ => (γ 0 + ε • a • v, γ ℓ + ε • b • v)) (a • v, b • v) 0 := by
      have h1 : ∀ x w : E, HasDerivAt (fun ε : ℝ => x + ε • w) w 0 := fun x w => by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      exact (h1 _ _).prodMk (h1 _ _)
    have h0 : (γ 0, γ ℓ) = (γ 0 + (0 : ℝ) • a • v, γ ℓ + (0 : ℝ) • b • v) := by simp
    rw [h0] at hT
    refine deriv_eq_of_le (C := ℓ * C) hη (hT.comp_hasDerivAt (0 : ℝ) hc) fun ε hε => ?_
    refine (h ε hε).trans_eq ?_
    simp only [Function.comp_apply, zero_smul, add_zero]
    rw [hγ.dist 0 ⟨le_rfl, hℓ.le⟩ ℓ ⟨hℓ.le, le_rfl⟩ hℓ.le, sub_zero]; ring
  have h1 := key ξ 1 0
  have h2 := key η 0 1
  rw [one_smul, zero_smul] at h1 h2
  have h3 : T (ξ, η) = T (ξ, 0) + T (0, η) := by rw [← map_add]; simp
  rw [h3, h1, h2]; ring

end LocalMetric

namespace Segments

variable {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {o : E} {R K : ℝ}
  {S : E × E → C(Times, E)} {e : OpenPartialHomeomorph (E × E) (E × E)} {n : ℕ}

/-- The ends and the middle are in the ball. -/
theorem mem_ball (P : Segments D o R S e n) {v : E × E} (hv : v ∈ e.source) (hne : (e v).1 ≠ (e v).2) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : position S v t ∈ ball o R := by
  obtain ⟨γ, p, h1, -, -, h4⟩ := P.path v hv hne
  rw [(h4 t ht).1]; exact h1.mem _ (mem_Icc_rescale h1.pos ht)

theorem fst_mem_ball (P : Segments D o R S e n) {v : E × E} (hv : v ∈ e.source) (hne : (e v).1 ≠ (e v).2) :
    v.1 ∈ ball o R := by
  have := P.mem_ball hv hne (t := 0) (by norm_num)
  rwa [position, integral_same, add_zero] at this

/-- The length is twice the speed. -/
theorem speed (P : Segments D o R S e n) (H : LocalMetric D g g' o R K) {v : E × E} (hv : v ∈ e.source)
    (hne : (e v).1 ≠ (e v).2) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    4 * g (position S v t) (extend (S v) t) (extend (S v) t) = D (e v).1 (e v).2 ^ 2 := by
  obtain ⟨γ, p, h1, h2, h3, h4⟩ := P.path v hv hne
  rw [(h4 t ht).1, (h4 t ht).2]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [H.speed h1 h2 h3 (mem_Icc_rescale h1.pos ht)]; ring

/-- The derivative of the square of the distance. -/
noncomputable def sqDeriv (g : E → E →L[ℝ] E →L[ℝ] ℝ) (S : E × E → C(Times, E))
    (e : OpenPartialHomeomorph (E × E) (E × E)) (q : E × E) : E × E →L[ℝ] ℝ :=
  (4 : ℝ) • ((g q.2 (S (e.symm q) last)).comp (.snd ℝ E E) - (g q.1 (S (e.symm q) first)).comp (.fst ℝ E E))

theorem sq_dist_eq (P : Segments D o R S e n) (H : LocalMetric D g g' o R K) {q : E × E} (hq : q ∈ e.target)
    (h : q.1 ∈ ball o R) : D q.1 q.2 ^ 2 = 4 * g (e.symm q).1 (e.symm q).2 (e.symm q).2 := by
  have hv := e.map_target hq
  have he := e.right_inv hq
  by_cases hne : q.1 = q.2
  · have h1 := (P.rest _ hv (by rw [he]; exact hne)).1
    rw [he] at h1
    rw [h1, ← hne, H.dist_self h]; simp
  · have h1 := P.speed H hv (by rwa [he]) (t := 0) (by norm_num)
    rw [he, P.middle _ hv, position, integral_same, add_zero] at h1
    exact h1.symm

/-- The square of the distance has a derivative off the diagonal and on it. -/
theorem hasFDerivAt_sq_dist (P : Segments D o R S e n) (H : LocalMetric D g g' o R K) (hg : ContDiffOn ℝ 2 g (ball o R))
    {q : E × E} (hq : q ∈ e.target) (h1 : q.1 ∈ ball o R) :
    HasFDerivAt (fun q : E × E => D q.1 q.2 ^ 2) (sqDeriv g S e q) q := by
  have hv := e.map_target hq
  have he := e.right_inv hq
  have hm : (e.symm q).1 ∈ ball o R := by
    by_cases hne : q.1 = q.2
    · have h2 := (P.rest _ hv (by rw [he]; exact hne)).1
      rw [h2, he]; exact h1
    · exact P.fst_mem_ball hv (by rwa [he])
  have hs := (P.contDiffOn_symm.contDiffAt (e.open_target.mem_nhds hq)).of_le (m := 1)
    (by exact_mod_cast P.one_le)
  have hd : DifferentiableAt ℝ (fun q : E × E => D q.1 q.2 ^ 2) q := by
    have k1 : ContDiffAt ℝ 1 (fun q => 4 * g (e.symm q).1 (e.symm q).2 (e.symm q).2) q :=
      contDiffAt_const.mul (((((hg.of_le one_le_two).contDiffAt (isOpen_ball.mem_nhds hm)).comp q
        (contDiffAt_fst.comp q hs)).clm_apply (contDiffAt_snd.comp q hs)).clm_apply (contDiffAt_snd.comp q hs))
    refine (k1.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds hq, continuousAt_fst.eventually (isOpen_ball.mem_nhds h1)] with r hr hr'
    exact P.sq_dist_eq H hr hr'
  have hT := hd.hasFDerivAt
  refine hT.congr_fderiv ?_
  by_cases hne : q.1 = q.2
  · have h3 : IsLocalMin (fun q : E × E => D q.1 q.2 ^ 2) q := Eventually.of_forall fun r => by
      beta_reduce
      rw [← hne, H.dist_self h1, zero_pow two_ne_zero]; exact sq_nonneg _
    have h2 := (P.rest _ hv (by rw [he]; exact hne)).2
    rw [h3.fderiv_eq_zero, sqDeriv, h2]; simp
  · obtain ⟨γ, p, a1, a2, a3, a4⟩ := P.path _ hv (by rwa [he])
    rw [he] at a1 a4
    set ℓ := D q.1 q.2
    have b0 := a4 (-1) (by norm_num)
    have b1 := a4 1 (by norm_num)
    rw [show ℓ / 2 * -1 + ℓ / 2 = 0 by ring] at b0
    rw [show ℓ / 2 * 1 + ℓ / 2 = ℓ by ring] at b1
    have hq' : q = (γ 0, γ ℓ) := by
      rw [← b0.1, ← b1.1, ← P.apply _ hv, he]
    have c0 : S (e.symm q) first = (ℓ / 2) • p 0 := by rw [← b0.2]; exact (extend_coe _ first).symm
    have c1 : S (e.symm q) last = (ℓ / 2) • p ℓ := by rw [← b1.2]; exact (extend_coe _ last).symm
    refine ContinuousLinearMap.ext fun w => ?_
    have h2 := H.fderiv_sq_dist a1 a2 a3 (T := fderiv ℝ (fun q : E × E => D q.1 q.2 ^ 2) q) (by rw [← hq']; exact hT)
      w.1 w.2
    refine h2.trans ?_
    simp only [sqDeriv, c0, c1, smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [show q.1 = γ 0 from congrArg Prod.fst hq', show q.2 = γ ℓ from congrArg Prod.snd hq']
    ring

/-- The square of the distance is continuously differentiable `n + 1` times. -/
theorem contDiffOn_sq_dist_of (P : Segments D o R S e n) (H : LocalMetric D g g' o R K)
    (hn : ContDiffOn ℝ (n + 1) g (ball o R)) :
    ContDiffOn ℝ (n + 1) (fun q : E × E => D q.1 q.2 ^ 2) (e.target ∩ ball o R ×ˢ ball o R) := by
  have hg : ContDiffOn ℝ 2 g (ball o R) := hn.of_le (by exact_mod_cast Nat.succ_le_succ P.one_le)
  have hO : IsOpen (e.target ∩ ball o R ×ˢ ball o R) := e.open_target.inter (isOpen_ball.prod isOpen_ball)
  have hD : ∀ q ∈ e.target ∩ ball o R ×ˢ ball o R,
      HasFDerivAt (fun q : E × E => D q.1 q.2 ^ 2) (sqDeriv g S e q) q := fun q hq =>
    P.hasFDerivAt_sq_dist H hg hq.1 hq.2.1
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := n) hO).2
    ⟨fun q hq => (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ fun q hq => (hD q hq).fderiv
  have h1 : ContDiffOn ℝ n (fun q => S (e.symm q)) (e.target ∩ ball o R ×ˢ ball o R) :=
    P.contDiffOn_velocity.comp (P.contDiffOn_symm.mono inter_subset_left) fun q hq => e.map_target hq.1
  have h2 : ∀ s : Times, ContDiffOn ℝ n (fun q => S (e.symm q) s) (e.target ∩ ball o R ×ˢ ball o R) := fun s =>
    (ContinuousMap.evalCLM (M := E) ℝ s).contDiff.comp_contDiffOn h1
  have h3 : ∀ f : E × E → E, ContDiff ℝ n f → (∀ q ∈ ball o R ×ˢ ball o R, f q ∈ ball o R) →
      ContDiffOn ℝ n (fun q => g (f q)) (e.target ∩ ball o R ×ˢ ball o R) := fun f hf hm =>
    (hn.of_le (by exact_mod_cast n.le_succ)).comp hf.contDiffOn fun q hq => hm q hq.2
  exact ((((h3 _ contDiff_snd fun q hq => hq.2).clm_apply (h2 last)).clm_comp contDiffOn_const).sub
    (((h3 _ contDiff_fst fun q hq => hq.1).clm_apply (h2 first)).clm_comp contDiffOn_const)).const_smul (4 : ℝ)

theorem of_le (P : Segments D o R S e n) {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ n) : Segments D o R S e m := { P with
  one_le := h1
  contDiffOn_velocity := P.contDiffOn_velocity.of_le (by exact_mod_cast hm)
  contDiffOn := P.contDiffOn.of_le (by exact_mod_cast hm)
  contDiffOn_symm := P.contDiffOn_symm.of_le (by exact_mod_cast hm) }

/-- The square of the distance is twice continuously differentiable. -/
theorem contDiffOn_sq_dist (P : Segments D o R S e n) (H : LocalMetric D g g' o R K)
    (hg : ContDiffOn ℝ 2 g (ball o R)) :
    ContDiffOn ℝ 2 (fun q : E × E => D q.1 q.2 ^ 2) (e.target ∩ ball o R ×ˢ ball o R) := by
  exact_mod_cast (P.of_le le_rfl P.one_le).contDiffOn_sq_dist_of H (by exact_mod_cast hg)

end Segments

section Manifold

open Manifold Bundle
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Local

variable {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- Every point of a Riemannian manifold has a chart with coordinates for the short paths. The square of the
distance is continuously differentiable `n + 1` times there by `Segments.contDiffOn_sq_dist_of`. -/
theorem exists_chart_segments_local (q : X) {n : ℕ} (hn : 1 ≤ n) :
    ∃ g g' R K S e, IsForm q g ∧ 0 < R ∧
    ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧
    LocalMetric (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) g g'
      (extChartAt 𝓘(ℝ, E) q q) R K ∧
    Segments (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b))
      (extChartAt 𝓘(ℝ, E) q q) R S e n := by
  obtain ⟨g, hg⟩ := exists_isForm (E := E) q
  obtain ⟨g', R, K, hR, hT, H⟩ := hg.exists_localMetric
  set φ := extChartAt 𝓘(ℝ, E) q
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨δ, hδ, hc⟩ := exists_isCompact_closedBall q
  obtain ⟨r₀, hr₀, H₀⟩ := Metric.mem_nhds_iff.1 (inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q)
    ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) q).preimage_mem_nhds (ball_mem_nhds (φ q) hR)))
  let r := min r₀ δ
  have hr : 0 < r := lt_min hr₀ hδ
  have hr' := (ball_subset_ball (min_le_left r₀ δ)).trans H₀
  have h1 : ∀ᶠ a in 𝓝 (φ q), φ.symm a ∈ ball q (r / 3) :=
    (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) q).preimage_mem_nhds
      (by rw [extChartAt_to_inv (I := 𝓘(ℝ, E)) q]; exact ball_mem_nhds q (by positivity))
  have h2 := h1.and ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds (mem_extChartAt_target q))
  obtain ⟨S, e, P⟩ := H.exists_segments hR hn ((hg.contDiffOn.mono hT).of_le
    (WithTop.coe_le_coe.2 (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))) (by
    filter_upwards [h2.prod_nhds h2] with ⟨a, b⟩ ⟨⟨ha, ha'⟩, hb, hb'⟩ hne
    simp only at ha ha' hb hb' hne ⊢
    set ℓ := dist (φ.symm a) (φ.symm b) with hℓe
    have hℓ : 0 < ℓ := dist_pos.2 fun h => hne (φ.symm.injOn ha' hb' h)
    have hℓr : ℓ < 2 * (r / 3) := by
      have := dist_triangle_right (φ.symm a) (φ.symm b) q
      linarith [mem_ball.1 ha, mem_ball.1 hb]
    have hxy : dist q (φ.symm a) + ℓ < δ :=
      lt_of_lt_of_le (by linarith [mem_ball'.1 ha] : dist q (φ.symm a) + ℓ < r) (min_le_right r₀ δ)
    obtain ⟨σ, s0, s1, hσ⟩ := (almostShortestPaths E).shortestPath_of_isCompact hc hxy
    have hin : ∀ t ∈ Icc 0 ℓ, σ t ∈ ball q r := fun t ht => by
      have h3 := dist_triangle q (σ 0) (σ t)
      rw [hσ 0 ⟨le_rfl, hℓ.le⟩ t ht, sub_zero, abs_of_nonneg ht.1, s0] at h3
      rw [mem_ball']; linarith [mem_ball'.1 ha, ht.2]
    refine ⟨φ ∘ σ, ⟨hℓ, fun t ht => (hr' (hin t ht)).2, fun s hs t ht hst => ?_⟩, ?_, ?_⟩
    · simp only [Function.comp_apply]
      rw [φ.left_inv (hr' (hin s hs)).1, φ.left_inv (hr' (hin t ht)).1, hσ s hs t ht, abs_of_nonneg (sub_nonneg.2 hst)]
    · rw [Function.comp_apply, s0, φ.right_inv ha']
    · rw [Function.comp_apply, s1, φ.right_inv hb'])
  exact ⟨g, g', R, K, S, e, hg, hR, hT, H, P⟩

end Local

/-- Every point of a closed Riemannian manifold has a chart with coordinates for the short paths. The square of the
distance is continuously differentiable `n + 1` times there by `Segments.contDiffOn_sq_dist_of`. -/
theorem exists_chart_segments {X : Type} [MetricSpace X] [CompactSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (q : X) {n : ℕ} (hn : 1 ≤ n) : ∃ g g' R K S e, IsForm q g ∧ 0 < R ∧
    ball (extChartAt 𝓘(ℝ, E) q q) R ⊆ (extChartAt 𝓘(ℝ, E) q).target ∧
    LocalMetric (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b)) g g'
      (extChartAt 𝓘(ℝ, E) q q) R K ∧
    Segments (fun a b => dist ((extChartAt 𝓘(ℝ, E) q).symm a) ((extChartAt 𝓘(ℝ, E) q).symm b))
      (extChartAt 𝓘(ℝ, E) q q) R S e n :=
  exists_chart_segments_local (E := E) q hn

end Manifold

end PhysicalMemory
