module

public import PhysicalMemory.GeodesicSegment
public import PhysicalMemory.LocalCAT
public import PhysicalMemory.Geometry.Cosines
public import PhysicalMemory.Geometry.RadialSign
import Mathlib.Analysis.Convex.Deriv

/-!
# Local comparison from the squared distance

For a fixed point w and a unit-speed shortest path γ, subtract t²/2
from half the squared distance between w and γ(t). Nonpositive curvature
makes this function convex. Evaluating the convexity inequality at a
dividing point gives the CAT(0) triangle comparison.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.RayChart

open Set Filter Topology Metric Manifold Bundle

variable {X : Type} [MetricSpace X] {q : X}

/-- Work on the open interval in the chart. Only continuity of the
metric distance is needed at the endpoints. -/
private theorem convex_sq_of_deriv {γ : ℝ → X} {d : ℝ} (hγ : IsRay γ 0 d) {w : X}
    {f g : ℝ → ℝ} (he : ∀ t ∈ Ioo 0 d, vs 0 (dist w (γ t)) = f t)
    (h : ∀ t ∈ Ioo 0 d, HasDerivAt f (g t) t ∧ ∃ a ≥ 1, HasDerivAt g a t) :
    ConvexOn ℝ (Icc 0 d) (fun t => vs 0 (dist w (γ t)) - vs 0 t) := by
  have hc : ContinuousOn (fun t => vs 0 (dist w (γ t))) (Icc 0 d) :=
    (contDiff_vs.continuous.comp (continuous_const.dist continuous_id)).comp_continuousOn hγ.continuousOn
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := fun t => g t - t)
    (f'' := fun t => deriv g t - 1) (hc.sub contDiff_vs.continuous.continuousOn) ?_ ?_ ?_
  all_goals rw [interior_Icc]; intro t ht
  · have h₁ : HasDerivAt (fun s => vs 0 (dist w (γ s))) (g t) t :=
      (h t ht).1.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => he s hs)
    have h₂ : HasDerivAt (vs 0) t t := by simpa using hasDerivAt_vs (k := 0) t
    exact (h₁.sub h₂).hasDerivWithinAt
  · obtain ⟨a, -, ha⟩ := (h t ht).2
    exact (ha.differentiableAt.hasDerivAt.sub (hasDerivAt_id' _)).hasDerivWithinAt
  · obtain ⟨a, ha, ha'⟩ := (h t ht).2
    exact sub_nonneg.mpr (ha.trans_eq ha'.deriv.symm)

/-- On a ray through the centre the difference is affine, including at
the centre itself where the distance is not differentiable. -/
private theorem convex_sq_of_mem {γ : ℝ → X} {d s : ℝ} (hγ : IsRay γ 0 d) (hs : s ∈ Icc 0 d) :
    ConvexOn ℝ (Icc 0 d) (fun t => vs 0 (dist (γ s) (γ t)) - vs 0 t) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := (convex_Icc (𝕜 := ℝ) (0:ℝ) d) hx hy ha hb hab
  simp only [hγ s hs _ hz, hγ s hs x hx, hγ s hs y hy]
  simp only [vs_abs, vs_flat, smul_eq_mul]
  rw [show b = 1-a by linarith]
  exact le_of_eq (by ring)

/-- A dividing point need not have been chosen on any given path.
Extend a shortest path ending at that point to the second endpoint.
Shrinking by three keeps the whole path in the original ball. -/
private theorem catOn_of_convex_rays (paths : ShortestPaths X) {r : ℝ} (hr : 0 < r)
    (hc : ∀ w ∈ ball q r, ∀ (γ : ℝ → X) (d : ℝ), IsRay γ 0 d →
      (∀ t ∈ Icc 0 d, γ t ∈ ball q r) → (∀ t ∈ Icc 0 d, γ t ≠ w) →
      ConvexOn ℝ (Icc 0 d) (fun t => vs 0 (dist w (γ t)) - vs 0 t)) :
    CATOn (ball q (r/3)) := by
  intro a ha b hb w hw t ht m hm
  obtain ⟨γ, h₀, h₁, hγm, hγ⟩ := paths.ray_dividing hm
  have hm' : ∀ s ∈ Icc 0 (dist a b), γ s ∈ ball q r := by
    intro s hs
    have h := hγ 0 (left_mem_Icc.mpr dist_nonneg) s hs
    rw [h₀, sub_zero, abs_of_nonneg hs.1] at h
    rw [mem_ball] at ha hb ⊢
    linarith only [h, ha, hb, hs.2, dist_triangle_right a b q, dist_triangle (γ s) a q, dist_comm (γ s) a]
  have hf : ConvexOn ℝ (Icc 0 (dist a b)) (fun s => vs 0 (dist w (γ s)) - vs 0 s) := by
    by_cases hin : ∃ s ∈ Icc 0 (dist a b), γ s = w
    · obtain ⟨s, hs, rfl⟩ := hin
      exact convex_sq_of_mem hγ hs
    push Not at hin
    exact hc w (ball_subset_ball (by linarith : r/3 ≤ r) hw) γ _ hγ hm' hin
  have h := hf.2 (left_mem_Icc.mpr dist_nonneg) (right_mem_Icc.mpr dist_nonneg)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, hγm, h₀, h₁, vs_flat] at h
  rw [dist_comm m w, dist_comm a w, dist_comm b w]
  linarith only [h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] (C : RayChart E q)

/-- At unit speed the identity part of the Hessian contributes one.
The remaining quadratic form is nonnegative along the ray. -/
private theorem convex_sq_of_hessian {w : X} (hw : w ∈ ball q C.r)
    {γ : ℝ → X} {d : ℝ} (hγ : IsRay γ 0 d) (hm : ∀ t ∈ Icc 0 d, γ t ∈ ball q C.r)
    {W : Set E} (hF : RadialField C.g (christoffel C.g) 0
      (fun x => vs 0 (C.chartDist (C.coord w) x)) (C.field 0 (C.coord w)) W)
    (h : ∀ t ∈ Ioo 0 d, C.coord (γ t) ∈ W ∧ ∀ v, 0 ≤ C.g (C.coord (γ t))
      (RadialField.defect (christoffel C.g) 0 (fun x => vs 0 (C.chartDist (C.coord w) x))
        (C.field 0 (C.coord w)) (C.coord (γ t)) v) v) :
    ConvexOn ℝ (Icc 0 d) (fun t => vs 0 (dist w (γ t)) - vs 0 t) := by
  refine convex_sq_of_deriv hγ
    (f := fun t => vs 0 (C.chartDist (C.coord w) (C.coord (γ t))))
    (g := fun t => C.g (C.coord (γ t)) (C.field 0 (C.coord w) (C.coord (γ t))) (C.velocity γ t))
    ?_ ?_
  · intro t ht
    rw [chartDist, C.symm_coord hw, C.symm_coord (hm _ (Ioo_subset_Icc_self ht))]
  intro t ht
  obtain ⟨hx, hn⟩ := h t ht
  obtain ⟨h₁, h₂⟩ := hF.hasDerivAt_geodesic_general (γ := fun t => C.coord (γ t))
    (γ' := C.velocity γ) hx (C.hasDerivAt_ray hγ hm ht) (C.hasDerivAt_velocity hγ hm ht)
  refine ⟨h₁, _, ?_, h₂⟩
  have h₃ := hn (C.velocity γ t)
  simpa [RadialField.defect, C.speed_ray hγ hm ht, sub_nonneg] using h₃

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- Nonpositive sectional curvature on a neighbourhood of q gives
the CAT(0) inequality for every dividing point of every sufficiently
small triangle near q. The chosen sign is that of R(u,v)u paired with v. -/
theorem exists_catOn (hg : IsForm q C.g) (paths : ShortestPaths X)
    (hk : ∀ᶠ x in 𝓝 (C.coord q), ∀ u v, 0 ≤ C.g x (curv (christoffel C.g) x u v u) v) :
    ∃ r > 0, CATOn (ball q r) := by
  obtain ⟨U, hkU, hU, hqU⟩ := _root_.mem_nhds_iff.1 hk
  obtain ⟨r, hr, hrc, key⟩ := C.exists_defect_of_radial (k := 0) hg hU hqU
    (fun x N => ∀ v, 0 ≤ C.g x (N v) v) (by
      intro f V W hF hsub c c' ℓ M hc hm hV _ _ _ _ hM t ht
      simp only [sn_flat] at hV hM
      exact hF.defect_nonneg_of_eventually (fun x hx => hkU (hsub hx)) hc hm hV hM ht)
  refine ⟨r/3, by positivity, catOn_of_convex_rays paths hr ?_⟩
  intro w hw γ d hγ hm hne
  have hwr := ball_subset_ball hrc hw
  have hF := C.radialField (k := 0) hg (a := C.coord w) (C.near w hwr).2 hU
  refine C.convex_sq_of_hessian hwr hγ (fun t ht => ball_subset_ball hrc (hm t ht)) hF ?_
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  exact key w hw _ (hm t ht') (hne t ht').symm

end PhysicalMemory.RayChart
