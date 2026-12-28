module

public import PhysicalMemory.CoshComparison
public import PhysicalMemory.Geometry.LocalHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Hyperbolic midpoint comparison from an upper curvature bound

Let F be the hyperbolic cosine of the scaled distance from a point to
a unit-speed shortest path. Add the two values of F at distance t on
either side of the midpoint. The Hessian estimate makes this sum,
divided by the model cosine at t, nondecreasing. The comparison uses
only continuity at the endpoints.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.RayChart

open Set Filter Topology Metric Manifold Bundle

variable {k d : ℝ}

/-- The Wronskian of F and the model cosine starts at zero. Its
derivative is nonnegative, so F divided by the cosine increases. -/
private theorem initial_comparison {F G : ℝ → ℝ} (hd : 0 ≤ d)
    (hp : ∀ s, 0 < cs k s) (hc : ContinuousOn F (Icc 0 d)) (hg : G 0 = 0)
    (h : ∀ t ∈ Ico 0 d, HasDerivAt F (G t) t ∧
      ∃ a, -k * F t ≤ a ∧ HasDerivAt G a t) :
    F 0 * cs k d ≤ F d := by
  let J (t : ℝ) := G t * cs k t + k * F t * sn k t
  have hJ (t : ℝ) (ht : t ∈ Ico 0 d) :
      HasDerivAt J ((deriv G t + k * F t) * cs k t) t := by
    obtain ⟨hF, a, -, hG⟩ := h t ht
    refine ((hG.mul (hasDerivAt_cs t)).add
      ((hF.const_mul k).mul (hasDerivAt_sn t))).congr_deriv ?_
    rw [hG.deriv]
    ring
  have hm : MonotoneOn J (Ico 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _)
      (f' := fun t => (deriv G t + k * F t) * cs k t)
      (fun t ht => (hJ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hJ t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨_, a, ha, hG⟩ := h t (interior_subset ht)
    rw [hG.deriv]
    exact mul_nonneg (by linarith) (hp t).le
  have hq : MonotoneOn (fun t => F t / cs k t) (Icc 0 d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => J t / cs k t ^ 2)
      (hc.div contDiff_cs.continuous.continuousOn (fun t _ => (hp t).ne')) ?_ ?_
    all_goals rw [interior_Icc]; intro t ht
    · refine (HasDerivAt.hasDerivWithinAt ?_)
      refine ((h t ⟨ht.1.le, ht.2⟩).1.div (hasDerivAt_cs t) (hp t).ne').congr_deriv ?_
      unfold J
      ring
    · refine div_nonneg ?_ (sq_nonneg _)
      have h₀ : J 0 = 0 := by simp [J, hg]
      exact h₀ ▸ hm ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
  have ht := hq (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
  simpa using (le_div_iff₀ (hp d)).mp ht

/-- Symmetrizing about d/2 gives the zero initial slope. -/
private theorem midpoint_comparison {F G : ℝ → ℝ} (hd : 0 ≤ d)
    (hp : ∀ s, 0 < cs k s) (hc : ContinuousOn F (Icc 0 d))
    (h : ∀ t ∈ Ioo 0 d, HasDerivAt F (G t) t ∧
      ∃ a, -k * F t ≤ a ∧ HasDerivAt G a t) :
    2 * cs k (d/2) * F (d/2) ≤ F 0 + F d := by
  have h₁ : ContinuousOn (fun t => F (d/2 - t)) (Icc 0 (d/2)) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have h₂ : ContinuousOn (fun t => F (d/2 + t)) (Icc 0 (d/2)) :=
    hc.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h₃ (t : ℝ) (ht : t ∈ Ico 0 (d/2)) :
      HasDerivAt (fun s => F (d/2 - s) + F (d/2 + s)) (G (d/2 + t) - G (d/2 - t)) t ∧
      ∃ a, -k * (F (d/2 - t) + F (d/2 + t)) ≤ a ∧
        HasDerivAt (fun s => G (d/2 + s) - G (d/2 - s)) a t := by
    obtain ⟨hm, a, ha, ha'⟩ := h (d/2 - t) ⟨by linarith [ht.2], by linarith [ht.1, ht.2]⟩
    obtain ⟨hp, b, hb, hb'⟩ := h (d/2 + t) ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have hl := (hasDerivAt_id' t).const_sub (d/2)
    have hr := (hasDerivAt_id' t).const_add (d/2)
    exact ⟨((hm.comp t hl).add (hp.comp t hr)).congr_deriv (by ring), a + b,
      by linarith, ((hb'.comp t hr).sub (ha'.comp t hl)).congr_deriv (by ring)⟩
  have h₄ := initial_comparison (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 2)) hp (h₁.add h₂)
    (G := fun t => G (d/2 + t) - G (d/2 - t)) (by simp) h₃
  simp only [Pi.add_apply, sub_zero, add_zero, sub_self, add_halves] at h₄
  linarith only [h₄]

variable {X : Type} [MetricSpace X] {q : X} {γ : ℝ → X}

/-- If the centre is on the segment, the addition formulas give equality
even where the distance function itself has a corner. -/
private theorem midpoint_of_mem (k : ℝ) (hγ : IsRay γ 0 d) {s : ℝ} (hs : s ∈ Icc 0 d) :
    2 * cs k (d/2) * cs k (dist (γ s) (γ (d/2))) =
      cs k (dist (γ s) (γ 0)) + cs k (dist (γ s) (γ d)) := by
  have hd := hs.1.trans hs.2
  rw [hγ s hs _ ⟨by linarith, by linarith⟩, hγ s hs _ (left_mem_Icc.mpr hd),
    hγ s hs _ (right_mem_Icc.mpr hd)]
  simp only [cs_eq, vs_abs]
  rw [show 0 - s = d/2 - s - d/2 by ring, show d - s = d/2 - s + d/2 by ring,
    vs_sub (d/2 - s) (d/2), vs_add (d/2 - s) (d/2)]
  ring

private theorem midpoint_of_deriv {w : X} (hd : 0 ≤ d) (hγ : IsRay γ 0 d)
    (hk : k ≤ 0) (hp : ∀ s, 0 < cs k s)
    {g : ℝ → ℝ} (h : ∀ t ∈ Ioo 0 d, HasDerivAt (fun s => vs k (dist w (γ s))) (g t) t ∧
      ∃ a, 0 ≤ 1 * (a - cs k (dist w (γ t))) ∧ HasDerivAt g a t) :
    2 * cs k (d/2) * cs k (dist w (γ (d/2))) ≤ cs k (dist w (γ 0)) + cs k (dist w (γ d)) := by
  have hc : ContinuousOn (fun t => cs k (dist w (γ t))) (Icc 0 d) :=
    (contDiff_cs.continuous.comp (continuous_const.dist continuous_id)).comp_continuousOn hγ.continuousOn
  refine midpoint_comparison hd hp hc (G := fun t => -(k * g t)) ?_
  intro t ht
  obtain ⟨hf, a, ha, ha'⟩ := h t ht
  refine ⟨?_, -(k * a), ?_, (ha'.const_mul k).neg⟩
  · simp only [cs_eq]
    exact (hf.const_mul k).const_sub 1
  · rw [← neg_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr hk)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] (C : RayChart E q) [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- A sectional curvature bound of −1/R² near q gives the hyperbolic
comparison for every midpoint of every sufficiently small triangle near q. -/
theorem exists_coshOn {R : ℝ} (hR : 0 < R) (hg : IsForm q C.g) (paths : ShortestPaths X)
    (hk : ∀ᶠ x in 𝓝 (C.coord q), ∀ u v,
      0 ≤ C.g x (curv (christoffel C.g) x u v u) v +
        -(1/R^2) * (C.g x u u * C.g x v v - C.g x u v ^ 2)) :
    ∃ r > 0, CoshOn R (ball q r) := by
  let k := -(1/R^2)
  have hneg : k ≤ 0 := neg_nonpos.mpr (by positivity)
  have hcs (s : ℝ) : cs k s = Real.cosh (s/R) := by
    rw [show k = -(1/R)^2 by unfold k; ring, cs_neg_sq (by positivity)]
    congr 1
    ring
  have hp (s : ℝ) : 0 < cs k s := by rw [hcs]; exact Real.cosh_pos _
  obtain ⟨U, hkU, hU, hqU⟩ := _root_.mem_nhds_iff.1 hk
  obtain ⟨r, hr, hrc, key⟩ := C.exists_defect_of_radial (k := k) hg hU hqU
    (fun x N => ∀ v, 0 ≤ C.g x (N v) v) (by
      intro f V W hF hsub c c' ℓ M hc hm hV hS _ _ _ hM t ht
      exact hF.defect_nonneg_of_curvature_le hneg (fun _ hx => hkU (hsub hx)) hc hm hV hS hM ht)
  refine ⟨r/3, by positivity, ?_⟩
  intro a ha b hb w hw m hm
  obtain ⟨γ, h₀, h₁, hγm, hγ, hm'⟩ := ray_dividing_mem_ball paths ha hb hm
  have hmid : 2 * cs k (dist a b / 2) * cs k (dist w (γ (dist a b / 2))) ≤
      cs k (dist w (γ 0)) + cs k (dist w (γ (dist a b))) := by
    by_cases hin : ∃ s ∈ Icc 0 (dist a b), γ s = w
    · obtain ⟨s, hs, rfl⟩ := hin
      exact (midpoint_of_mem k hγ hs).le
    push Not at hin
    have hw' := ball_subset_ball (by linarith : r/3 ≤ r) hw
    have hwr := ball_subset_ball hrc hw'
    have hF := C.radialField (k := k) hg (a := C.coord w) (C.near w hwr).2 hU
    obtain ⟨g, h⟩ := C.exists_deriv_of_hessian (σ := 1) hwr hγ
      (fun t ht => ball_subset_ball hrc (hm' t ht)) hF (fun t ht => by
        have ht' := Ioo_subset_Icc_self ht
        simpa only [one_mul] using key w hw' _ (hm' t ht') (hin t ht').symm)
    exact midpoint_of_deriv dist_nonneg hγ hneg hp h
  rw [one_div_mul_eq_div] at hγm
  rw [hγm, h₀, h₁, dist_comm w m, dist_comm w a, dist_comm w b] at hmid
  simpa only [hcs, div_div] using hmid

end PhysicalMemory.RayChart
