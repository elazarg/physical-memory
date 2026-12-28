module

public import PhysicalMemory.LoopSeventeenAngle

/-!
# Comparing distance derivatives along a ray

The difference of distances to two points on a minimizing segment
has a maximum at the endpoint beyond them. Its differential vanishes
there, so the two distances have equal derivatives along any outgoing ray.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.LoopSeventeen

open Set Filter Topology Metric Manifold Bundle

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]

local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem ray_ball {q : X} (C : RayChart V q) {β : ℝ → X} {L : ℝ}
    (hr : IsRay β 0 L) (h₀ : β 0 = q) (hL : 0 < L) :
    ∃ a : ℝ, 0 < a ∧ a ≤ L ∧ ∀ t ∈ Icc 0 a, β t ∈ ball q C.r := by
  refine ⟨min L (C.r/2), lt_min hL (half_pos C.r_pos), min_le_left _ _, ?_⟩
  intro t ht
  obtain ⟨ht₀, ht₁⟩ := ht
  obtain ⟨htL,htr⟩ := le_min_iff.mp ht₁
  have h := hr 0 ⟨le_rfl,hL.le⟩ t ⟨ht₀,htL⟩
  rw [h₀, sub_zero, abs_of_nonneg ht₀] at h
  exact mem_ball'.mpr (by rw [h]; linarith [C.r_pos])

/-- At an endpoint the ray has a one-sided coordinate derivative. -/
theorem ray_coord_deriv {q : X} (C : RayChart V q) {β : ℝ → X} {L : ℝ}
    (hr : IsRay β 0 L) (h₀ : β 0 = q) (hL : 0 < L) :
    ∃ v, HasDerivWithinAt (fun t => C.coord (β t)) v (Ici 0) 0 := by
  obtain ⟨a, ha, haL, hball⟩ := ray_ball C hr h₀ hL
  obtain ⟨γ, v, -, -, hder, heq⟩ := C.exists_path (hr.mono le_rfl haL) ha hball
  refine ⟨v 0, (hder 0).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl⟩
  filter_upwards [Icc_mem_nhdsGE ha] with t ht
  simpa only [sub_zero] using heq t ht

private theorem angle_eq_of_smooth {q A B : X} (C : RayChart V q)
    (ha : DifferentiableAt ℝ (fun z => dist A ((extChartAt (𝓡 d) q).symm z)) (C.coord q))
    (hb : DifferentiableAt ℝ (fun z => dist B ((extChartAt (𝓡 d) q).symm z)) (C.coord q))
    (hab : dist A B + dist B q = dist A q) {β : ℝ → X} {L : ℝ}
    (hr : IsRay β 0 L) (h₀ : β 0 = q) (hL : 0 < L)
    {c : ℝ} (hc : HasDerivWithinAt (fun t => dist A (β t)) c (Ici 0) 0) :
    HasDerivWithinAt (fun t => dist B (β t)) c (Ici 0) 0 := by
  let f := (extChartAt (𝓡 d) q).symm
  let F : V → ℝ := fun z => dist A (f z) - dist B (f z)
  have hm : IsLocalMax F (C.coord q) := by
    refine .of_forall fun z => ?_
    change dist A (f z) - dist B (f z) ≤ dist A (f (C.coord q)) - dist B (f (C.coord q))
    have h : f (C.coord q) = q := C.symm_coord C.center_mem
    rw [h]
    linarith [dist_triangle A B (f z)]
  have hd : HasFDerivAt F (0 : V →L[ℝ] ℝ) (C.coord q) := by
    rw [← hm.fderiv_eq_zero]
    exact (ha.sub hb).hasFDerivAt
  obtain ⟨v, hv⟩ := ray_coord_deriv C hr h₀ hL
  have hd' : HasDerivWithinAt (fun t => dist A (β t) - dist B (β t)) 0 (Ici 0) 0 := by
    have h := hd.comp_hasDerivWithinAt_of_eq 0 hv (by rw [h₀])
    refine h.congr_of_eventuallyEq_of_mem ?_ le_rfl
    obtain ⟨a, ha, -, hm⟩ := ray_ball C hr h₀ hL
    filter_upwards [Icc_mem_nhdsGE ha] with t ht
    change _ = dist A (f (C.coord (β t))) - dist B (f (C.coord (β t)))
    have h : f (C.coord (β t)) = β t := C.symm_coord (hm t ht)
    rw [h]
  simpa only [Pi.sub_def, sub_zero, sub_sub_cancel] using hc.sub hd'

variable [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- Distances from A and B have the same first variation at q when those
points lie, in order, in the interior of a shortest path from p to q. -/
theorem angle_eq (hX : IsCompleteRiemannian d X) {p q A B : X}
    (ha : dist p A + dist A q = dist p q) (hb : dist p B + dist B q = dist p q)
    (ha₀ : 0 < dist p A) (hb₁ : 0 < dist B q) (hab : dist A B + dist B q = dist A q)
    {β : ℝ → X} (hr : IsRay β 0 (dist p q)) (h₀ : β 0 = q)
    {c : ℝ} (hc : HasDerivWithinAt (fun t => dist A (β t)) c (Ici 0) 0) :
    HasDerivWithinAt (fun t => dist B (β t)) c (Ici 0) 0 := by
  have := hX.proper
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  obtain ⟨C, -⟩ := exists_rayChart_local (E := V) q
  have ha₁ : 0 < dist A q := by linarith [dist_nonneg (x := A) (y := B)]
  have hb₀ : 0 < dist p B := by linarith [dist_nonneg (x := A) (y := B)]
  exact angle_eq_of_smooth C (smooth_distance hX ha ha₀ ha₁ C)
    (smooth_distance hX hb hb₀ hb₁ C) hab hr h₀ (by linarith) hc

end PhysicalMemory.LoopSeventeen
