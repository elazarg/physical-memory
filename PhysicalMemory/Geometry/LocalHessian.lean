module

public import PhysicalMemory.GeodesicSegment
public import PhysicalMemory.LocalCBB
public import PhysicalMemory.Geometry.Cosines
public import PhysicalMemory.Geometry.RadialSign
import Mathlib.Analysis.Convex.Deriv

/-!
# Local comparison from the squared distance

For a fixed point w and a unit-speed shortest path γ, subtract t²/2
from half the squared distance between w and γ(t). The resulting
function is convex in nonpositive curvature and concave in nonnegative
curvature. Multiply it by σ = 1 or −1 respectively to use one convexity
argument for the two triangle comparisons.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.RayChart

open Set Filter Topology Metric Manifold Bundle

variable {X : Type} [MetricSpace X] {q : X} {σ : ℝ}

private def Comparison (σ : ℝ) (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : X, Divides a b t m →
    σ * dist m w ^ 2 ≤ σ * ((1-t) * dist a w ^ 2 + t * dist b w ^ 2 - t * (1-t) * dist a b ^ 2)

/-- Work on the open interval in the chart. Only continuity of the
metric distance is needed at the endpoints. -/
private theorem convex_sq_of_deriv {γ : ℝ → X} {d : ℝ} (hγ : IsRay γ 0 d) {w : X}
    {g : ℝ → ℝ} (h : ∀ t ∈ Ioo 0 d, HasDerivAt (fun s => vs 0 (dist w (γ s))) (g t) t ∧
      ∃ a, 0 ≤ σ * (a - 1) ∧ HasDerivAt g a t) :
    ConvexOn ℝ (Icc 0 d) (fun t => σ * (vs 0 (dist w (γ t)) - vs 0 t)) := by
  have hc : ContinuousOn (fun t => vs 0 (dist w (γ t))) (Icc 0 d) :=
    (contDiff_vs.continuous.comp (continuous_const.dist continuous_id)).comp_continuousOn hγ.continuousOn
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := fun t => σ * (g t - t))
    (f'' := fun t => σ * (deriv g t - 1))
    (continuousOn_const.mul (hc.sub contDiff_vs.continuous.continuousOn)) ?_ ?_ ?_
  all_goals rw [interior_Icc]; intro t ht
  · have h₂ : HasDerivAt (vs 0) t t := by simpa using hasDerivAt_vs (k := 0) t
    exact (((h t ht).1.sub h₂).const_mul σ).hasDerivWithinAt
  · obtain ⟨a, -, ha⟩ := (h t ht).2
    exact ((ha.differentiableAt.hasDerivAt.sub (hasDerivAt_id' _)).const_mul σ).hasDerivWithinAt
  · obtain ⟨a, ha, ha'⟩ := (h t ht).2
    rwa [ha'.deriv]

/-- On a ray through the centre the difference is affine, including at
the centre itself where the distance is not differentiable. -/
private theorem convex_sq_of_mem {γ : ℝ → X} {d s : ℝ} (hγ : IsRay γ 0 d) (hs : s ∈ Icc 0 d) :
    ConvexOn ℝ (Icc 0 d) (fun t => σ * (vs 0 (dist (γ s) (γ t)) - vs 0 t)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := (convex_Icc (𝕜 := ℝ) (0:ℝ) d) hx hy ha hb hab
  simp only [hγ s hs _ hz, hγ s hs x hx, hγ s hs y hy]
  simp only [vs_abs, vs_flat, smul_eq_mul]
  rw [show b = 1-a by linarith]
  exact le_of_eq (by ring)

/-- A dividing point need not have been chosen on any given path.
Extend a shortest path ending at that point to the second endpoint.
Shrinking by three keeps the whole path in the original ball. -/
theorem ray_dividing_mem_ball (paths : ShortestPaths X) {r t : ℝ} {a b m : X}
    (ha : a ∈ ball q (r/3)) (hb : b ∈ ball q (r/3)) (hm : Divides a b t m) :
    ∃ γ : ℝ → X, γ 0 = a ∧ γ (dist a b) = b ∧ γ (t * dist a b) = m ∧ IsRay γ 0 (dist a b) ∧
      ∀ s ∈ Icc 0 (dist a b), γ s ∈ ball q r := by
  obtain ⟨γ, h₀, h₁, hγm, hγ⟩ := paths.ray_dividing hm
  refine ⟨γ, h₀, h₁, hγm, hγ, fun s hs => ?_⟩
  have h := (hγ.ends hs).1
  rw [h₀] at h
  rw [mem_ball] at ha hb ⊢
  linarith only [h, ha, hb, hs.2, dist_triangle_right a b q, dist_triangle (γ s) a q, dist_comm (γ s) a]

private theorem comparison_of_convex_rays (paths : ShortestPaths X) {r : ℝ} (hr : 0 < r)
    (hc : ∀ w ∈ ball q r, ∀ (γ : ℝ → X) (d : ℝ), IsRay γ 0 d →
      (∀ t ∈ Icc 0 d, γ t ∈ ball q r) → (∀ t ∈ Icc 0 d, γ t ≠ w) →
      ConvexOn ℝ (Icc 0 d) (fun t => σ * (vs 0 (dist w (γ t)) - vs 0 t))) :
    Comparison σ (ball q (r/3)) := by
  intro a ha b hb w hw t ht m hm
  obtain ⟨γ, h₀, h₁, hγm, hγ, hm'⟩ := ray_dividing_mem_ball paths ha hb hm
  have hf : ConvexOn ℝ (Icc 0 (dist a b)) (fun s => σ * (vs 0 (dist w (γ s)) - vs 0 s)) := by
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

/-- The radial Hessian bound at curvature k gives a scalar differential
inequality along every unit-speed ray avoiding the centre w. The identity
part contributes the model cosine of the distance to w. -/
theorem exists_deriv_of_hessian {k : ℝ} {w : X} (hw : w ∈ ball q C.r)
    {γ : ℝ → X} {d : ℝ} (hγ : IsRay γ 0 d) (hm : ∀ t ∈ Icc 0 d, γ t ∈ ball q C.r)
    {W : Set E} (hF : RadialField C.g (christoffel C.g) k
      (fun x => vs k (C.chartDist (C.coord w) x)) (C.field k (C.coord w)) W)
    (h : ∀ t ∈ Ioo 0 d, C.coord (γ t) ∈ W ∧ ∀ v, 0 ≤ σ * C.g (C.coord (γ t))
      (RadialField.defect (christoffel C.g) k (fun x => vs k (C.chartDist (C.coord w) x))
        (C.field k (C.coord w)) (C.coord (γ t)) v) v) :
    ∃ g : ℝ → ℝ, ∀ t ∈ Ioo 0 d, HasDerivAt (fun s => vs k (dist w (γ s))) (g t) t ∧
      ∃ a, 0 ≤ σ * (a - cs k (dist w (γ t))) ∧ HasDerivAt g a t := by
  have he (t : ℝ) (ht : t ∈ Ioo 0 d) : C.chartDist (C.coord w) (C.coord (γ t)) = dist w (γ t) := by
    rw [chartDist, C.symm_coord hw, C.symm_coord (hm _ (Ioo_subset_Icc_self ht))]
  refine ⟨fun t => C.g (C.coord (γ t)) (C.field k (C.coord w) (C.coord (γ t))) (C.velocity γ t),
    fun t ht => ?_⟩
  obtain ⟨hx, hn⟩ := h t ht
  obtain ⟨h₁, h₂⟩ := hF.hasDerivAt_geodesic_general (γ := fun t => C.coord (γ t))
    (γ' := C.velocity γ) hx (C.hasDerivAt_ray hγ hm ht) (C.hasDerivAt_velocity hγ hm ht)
  refine ⟨h₁.congr_of_eventuallyEq ?_, _, ?_, h₂⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrArg (vs k) (he s hs).symm
  simpa [RadialField.defect, C.speed_ray hγ hm ht, he t ht, cs_eq] using hn (C.velocity γ t)

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The two radial estimates differ only in the sign of curvature. -/
private theorem exists_comparison (hg : IsForm q C.g) (paths : ShortestPaths X)
    (hσ : σ = 1 ∨ σ = -1)
    (hk : ∀ᶠ x in 𝓝 (C.coord q), ∀ u v, 0 ≤ σ * C.g x (curv (christoffel C.g) x u v u) v) :
    ∃ r > 0, Comparison σ (ball q r) := by
  obtain ⟨U, hkU, hU, hqU⟩ := _root_.mem_nhds_iff.1 hk
  obtain ⟨r, hr, hrc, key⟩ := C.exists_defect_of_radial (k := 0) hg hU hqU
    (fun x N => ∀ v, 0 ≤ σ * C.g x (N v) v) (by
      intro f V W hF hsub c c' ℓ M hc hm hV _ _ _ _ hM t ht
      simp only [sn_flat] at hV hM
      have hs (x : E) (hx : x ∈ W) (u v : E) := hkU (hsub hx) u v
      rcases hσ with rfl | rfl
      · simp only [one_mul] at hs ⊢
        exact hF.defect_nonneg_of_eventually hs hc hm hV hM ht
      · simp only [neg_one_mul, neg_nonneg] at hs ⊢
        exact hF.defect_nonpos_of_eventually hs hc hm hV hM ht)
  refine ⟨r/3, by positivity, comparison_of_convex_rays paths hr ?_⟩
  intro w hw γ d hγ hm hne
  have hwr := ball_subset_ball hrc hw
  have hF := C.radialField (k := 0) hg (a := C.coord w) (C.near w hwr).2 hU
  obtain ⟨g, hg'⟩ := C.exists_deriv_of_hessian (σ := σ) hwr hγ
    (fun t ht => ball_subset_ball hrc (hm t ht)) hF (fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      exact key w hw _ (hm t ht') (hne t ht').symm)
  exact convex_sq_of_deriv hγ (g := g) (by simpa only [cs_flat] using hg')

/-- Nonpositive sectional curvature on a neighbourhood of q gives
the CAT(0) inequality for every dividing point of every sufficiently
small triangle near q. The chosen sign is that of R(u,v)u paired with v. -/
theorem exists_catOn (hg : IsForm q C.g) (paths : ShortestPaths X)
    (hk : ∀ᶠ x in 𝓝 (C.coord q), ∀ u v, 0 ≤ C.g x (curv (christoffel C.g) x u v u) v) :
    ∃ r > 0, CATOn (ball q r) := by
  simpa only [Comparison, CATOn, one_mul] using
    C.exists_comparison hg paths (σ := 1) (Or.inl rfl) (by simpa only [one_mul] using hk)

/-- Nonnegative sectional curvature on a neighbourhood of q gives
the reversed triangle comparison near q, again for every dividing point. -/
theorem exists_cbbOn (hg : IsForm q C.g) (paths : ShortestPaths X)
    (hk : ∀ᶠ x in 𝓝 (C.coord q), ∀ u v, C.g x (curv (christoffel C.g) x u v u) v ≤ 0) :
    ∃ r > 0, CBBOn (ball q r) := by
  simpa only [Comparison, CBBOn, neg_one_mul, neg_le_neg_iff] using
    C.exists_comparison hg paths (σ := -1) (Or.inr rfl) (by simpa only [neg_one_mul, neg_nonneg] using hk)

end PhysicalMemory.RayChart
