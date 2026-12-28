module

public import PhysicalMemory.LoopSeventeenComplete
public import PhysicalMemory.Geometry.Noncut
public import PhysicalMemory.Geometry.Through
public import PhysicalMemory.Geometry.Regular

/-!
# Distance variation along distinct shortest paths

The differential of distance from a point A on one shortest path
attains its lower bound of −1 in the direction back to A. It cannot
attain the same bound along a second path that misses A.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.LoopSeventeen

open Set Filter Topology Metric Manifold Bundle
open scoped ContDiff

variable {d : ℕ} {X : Type} [MetricSpace X]
local notation "V" => EuclideanSpace ℝ (Fin d)
variable [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- The distance from an interior point of a shortest path is differentiable
at the far endpoint, in its local coordinates. -/
theorem smooth_distance (hX : IsCompleteRiemannian d X) {p q A : X}
    (ha : dist p A + dist A q = dist p q) (ha₀ : 0 < dist p A) (ha₁ : 0 < dist A q)
    (C : RayChart V q) :
    DifferentiableAt ℝ (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) (C.coord q) := by
  have := hX.proper
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  have : IsManifold (𝓡 d) 2 X :=
    IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hs : SmoothDist V A q := smoothDist_of_between hX.shortestPaths
    (hX.locallyNonBranching.nonBranching hX.shortestPaths)
    (dist_pos.mp ha₀) (dist_pos.mp ha₁) ha.symm
  have h := (smoothDist_iff (mem_extChartAt_source (I := 𝓡 d) A)
    (mem_extChartAt_source (I := 𝓡 d) q)).mp hs
  let f (z : V) := ((extChartAt (𝓡 d) A A), z)
  have hf : DifferentiableAt ℝ f (C.coord q) := by unfold f; fun_prop
  have hsqrt := ((h.differentiableAt two_ne_zero).comp (C.coord q) hf).sqrt
    (by simp [chartSq, RayChart.coord, ha₁.ne'])
  simpa [Function.comp_def, chartSq, f, Real.sqrt_sq dist_nonneg] using hsqrt

section Local

variable {q A : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q)

omit [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] in
/-- A short initial part of a ray through q extends backwards in the chart.
Nonbranching ensures that the extension agrees with the given ray. -/
private theorem extend_back (hN : NonBranching X) {β : ℝ → X} {L : ℝ}
    (hb : IsRay β 0 L) (h₀ : β 0 = q) (hL : 0 < L) :
    ∃ r > 0, ∃ σ : ℝ → X, IsRay σ (0 - r) (0 + r) ∧
      (∀ t ∈ Icc (0 - r) (0 + r), σ t ∈ ball q C.r) ∧ σ 0 = q ∧ EqOn σ β (Icc 0 r) := by
  obtain ⟨R,hR,_,through⟩ := C.exists_through
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hL)
  obtain ⟨hrR,hrL⟩ := lt_min_iff.mp hr'
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have mr : r ∈ Icc 0 L := ⟨hr.le, hrL.le⟩
  have hqr := hb 0 h0 r mr
  rw [h₀, sub_zero, abs_of_pos hr] at hqr
  obtain ⟨σ,hσ,hm,hq,hend,_⟩ := through q (mem_ball_self hR) (β r)
    (mem_ball'.mpr (hqr.trans_lt hrR)) (dist_pos.mp (hr.trans_eq hqr.symm))
  rw [hqr] at hσ hm hend
  refine ⟨r,hr,σ,hσ.mono (by linarith) (by linarith),
    fun t ht => hm _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hq, ?_⟩
  intro t ht
  have mt : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hrL.le⟩
  have tau : t ∈ Icc (-(2 * R)) (r + 2 * R) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrσ := hσ t tau r ⟨by linarith, by linarith⟩
  have hqσ := hσ t tau 0 ⟨by linarith, by linarith⟩
  have hrt := hb t mt r mr
  have hLt := hb t mt L ⟨hL.le, le_rfl⟩
  have hLr := hb r mr L ⟨hL.le, le_rfl⟩
  have hLq := hb 0 h0 L ⟨hL.le, le_rfl⟩
  rw [hend, abs_of_nonneg (sub_nonneg.mpr ht.2), dist_comm] at hrσ
  rw [hq, zero_sub, abs_neg, abs_of_nonneg ht.1] at hqσ
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), dist_comm] at hrt
  rw [abs_of_nonneg (sub_nonneg.mpr mt.2), dist_comm] at hLt
  rw [abs_of_pos (sub_pos.mpr hrL), dist_comm] at hLr
  rw [h₀, sub_zero, abs_of_pos hL, dist_comm] at hLq
  have he := hN (β L) (β r) (σ t) (β t)
    (dist_pos.mp (by linarith)) (le_antisymm (dist_triangle _ _ _) (by
      linarith [dist_triangle (β L) (σ t) q])) (by linarith)
  rw [hrσ, hrt, sub_self, abs_zero] at he
  exact dist_eq_zero.mp he.symm

omit [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] in
private theorem along (F : V →L[ℝ] ℝ)
    (hF : HasFDerivAt (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) F (C.coord q))
    {σ : ℝ → X} {a b : ℝ} (hσ : IsRay σ a b) (hm : ∀ t ∈ Icc a b, σ t ∈ ball q C.r)
    (hσ₀ : σ 0 = q) (ht : (0 : ℝ) ∈ Ioo a b) :
    HasDerivAt (fun t => dist A (σ t)) (F (C.velocity σ 0)) 0 := by
  have hf : HasFDerivAt (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) F (C.coord (σ 0)) := by
    rw [hσ₀]; exact hF
  refine (hf.comp_hasDerivAt 0 (C.hasDerivAt_ray hσ hm ht)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with t ht'
  simp only [Function.comp_apply, C.symm_coord (hm _ ht')]

omit [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] in
private theorem bounded (F : V →L[ℝ] ℝ)
    (hF : HasFDerivAt (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) F (C.coord q)) :
    ∀ v, C.g (C.coord q) v v = 1 → -1 ≤ F v := by
  intro v hv
  obtain ⟨r,hr,h⟩ := C.exists_ray
  obtain ⟨hσ,hm,hq,he,_⟩ := h r hr le_rfl v hv
  have hd := along C F hF hσ hm hq ⟨neg_lt_zero.mpr hr,hr⟩
  rw [he] at hd
  have hl : ‖F v‖ ≤ 1 := hd.le_of_lip' zero_le_one (by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hr) hr] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    rw [dist_comm A, dist_comm A, abs_sub_comm (dist _ A)]
    exact (abs_dist_sub_le _ _ A).trans_eq
      (hσ 0 ⟨(neg_lt_zero.mpr hr).le,hr.le⟩ s hs))
  rw [Real.norm_eq_abs] at hl
  exact (abs_le.mp hl).1

omit [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] in
/-- A linear functional bounded below by −1 on the unit sphere attains
that bound in at most one direction. Normalize the sum of two directions. -/
private theorem strict (F : V →L[ℝ] ℝ)
    (hF : HasFDerivAt (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) F (C.coord q))
    {v w : V} (hv : C.g (C.coord q) v v = 1) (hw : C.g (C.coord q) w w = 1)
    (hne : v ≠ w) (he : F v = -1) : -1 < F w := by
  by_contra! h
  have hs : F (v+w) ≤ -2 := by rw [map_add, he]; linarith
  have hsum : v+w ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hs
    norm_num at hs
  let a := Real.sqrt (C.g (C.coord q) (v+w) (v+w))
  have hq : C.coord q ∈ ball (C.coord q) C.R := (C.near q C.center_mem).2
  have hp := C.form_pos hq hsum
  have hpos : 0 < a := Real.sqrt_pos.mpr hp
  have ha : a^2 = C.g (C.coord q) (v+w) (v+w) := Real.sq_sqrt hp.le
  have hlt : a < 2 := by
    have hd := C.form_pos hq (sub_ne_zero.mpr hne)
    simp only [map_add, add_apply, map_sub, sub_apply, hv, hw] at hd ha
    nlinarith
  have hu : C.g (C.coord q) (a⁻¹ • (v+w)) (a⁻¹ • (v+w)) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, ← ha]
    field_simp
  have hb := bounded C F hF _ hu
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hpos] at hb
  linarith

omit [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] in
private theorem outgoing (hN : NonBranching X) (F : V →L[ℝ] ℝ)
    (hF : HasFDerivAt (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) F (C.coord q))
    {β : ℝ → X} {L : ℝ} (hb : IsRay β 0 L) (h₀ : β 0 = q) (hL : 0 < L) :
    ∃ r > 0, ∃ σ : ℝ → X, IsRay σ (0 - r) (0 + r) ∧
      (∀ t ∈ Icc (0 - r) (0 + r), σ t ∈ ball q C.r) ∧ σ 0 = q ∧ EqOn σ β (Icc 0 r) ∧
      C.g (C.coord q) (C.velocity σ 0) (C.velocity σ 0) = 1 ∧
      HasDerivWithinAt (fun t => dist A (β t)) (F (C.velocity σ 0)) (Ici 0) 0 := by
  obtain ⟨r,hr,σ,hσ,hm,hq,he⟩ := extend_back C hN hb h₀ hL
  have ht : (0 : ℝ) ∈ Ioo (0-r) (0+r) := ⟨by linarith, by linarith⟩
  refine ⟨r,hr,σ,hσ,hm,hq,he,?_,?_⟩
  · simpa only [hq] using C.speed_ray hσ hm ht
  · refine (along C F hF hσ hm hq ht).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl
    filter_upwards [Icc_mem_nhdsGE hr] with t ht'
    rw [he ht']

end Local

/-- At q the one-sided derivative of distance to A along a distinct
shortest path missing A exists and is strictly greater than −1. -/
theorem angle (hX : IsCompleteRiemannian d X) {p q A : X}
    (ha : dist p A + dist A q = dist p q) (ha₀ : 0 < dist p A) (ha₁ : 0 < dist A q)
    {β : ℝ → X} (hb : IsRay β 0 (dist p q)) (h₀ : β 0 = q)
    (hne : A ≠ β (dist A q)) :
    ∃ c : ℝ, -1 < c ∧ HasDerivWithinAt (fun t => dist A (β t)) c (Ici 0) 0 := by
  have := hX.proper
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  obtain ⟨C, -⟩ := exists_rayChart_local (E := V) q
  have hN := hX.locallyNonBranching.nonBranching hX.shortestPaths
  let F := fderiv ℝ (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) (C.coord q)
  have hF : HasFDerivAt (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) F (C.coord q) :=
    (smooth_distance hX ha ha₀ ha₁ C).hasFDerivAt
  obtain ⟨α,hα₀,hα₁,hα⟩ := hX.shortestPaths q A
  rw [dist_comm q A] at hα₁ hα
  obtain ⟨r,hr,σ,hσ,ms,sq,se,sv,sd⟩ := outgoing C hN F hF hα hα₀ ha₁
  obtain ⟨s,hs,τ,hτ,mt,tq,te,tv,td⟩ := outgoing C hN F hF hb h₀ (by linarith)
  have ma : dist A q ∈ Icc 0 (dist A q) := ⟨ha₁.le, le_rfl⟩
  have hdist (t : ℝ) (ht : t ∈ Icc 0 (dist A q)) : dist A (α t) = dist A q - t := by
    have h := hα t ht _ ma
    rwa [hα₁, dist_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  have he : F (C.velocity σ 0) = -1 := by
    have hd : HasDerivAt (fun t : ℝ => dist A q - t) (-1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_sub _
    have hd' : HasDerivWithinAt (fun t => dist A (α t)) (-1) (Ici 0) 0 :=
      hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (by filter_upwards [Icc_mem_nhdsGE ha₁] with t ht using hdist t ht) le_rfl
    exact (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ sd hd'
  refine ⟨_, strict C F hF sv tv ?_ he, td⟩
  intro hv
  -- Equal velocities imply a common initial segment. Nonbranching then
  -- forces A to be the point of the second ray at the same distance.
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (lt_min hr hs) ha₁)
  obtain ⟨hmin,hta⟩ := lt_min_iff.mp ht'
  obtain ⟨htr,hts⟩ := lt_min_iff.mp hmin
  have hστ : EqOn σ τ (Icc (0-t) (0+t)) :=
    C.eq_of_velocity_eq (hσ.mono (by linarith) (by linarith))
      (hτ.mono (by linarith) (by linarith))
      (fun u hu => ms _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (fun u hu => mt _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (sq.trans tq.symm) hv
  have ht' : α t = β t := (se ⟨ht.le,htr.le⟩).symm.trans
    ((hστ ⟨by linarith,by linarith⟩).trans (te ⟨ht.le,hts.le⟩))
  have hta' := hdist t ⟨ht.le,hta.le⟩
  rw [ht', dist_comm] at hta'
  have m0 : (0 : ℝ) ∈ Icc 0 (dist p q) := ⟨le_rfl, dist_nonneg⟩
  have m1 : dist A q ∈ Icc 0 (dist p q) := ⟨ha₁.le, by linarith⟩
  have m2 : t ∈ Icc 0 (dist p q) := ⟨ht.le, by linarith⟩
  have d0 := hb _ m0 _ m2
  have d1 := hb _ m0 _ m1
  have d2 := hb _ m2 _ m1
  rw [h₀, sub_zero, abs_of_pos ht] at d0
  rw [h₀, sub_zero, abs_of_pos ha₁] at d1
  rw [abs_of_pos (sub_pos.mpr hta)] at d2
  have h := hN q (β t) A (β (dist A q)) (dist_pos.mp (by linarith))
    (by rw [dist_comm q A]; linarith) (by linarith)
  rw [hta', d2, sub_self, abs_zero] at h
  exact hne (dist_eq_zero.mp h.symm)

end PhysicalMemory.LoopSeventeen
