module

public import PhysicalMemory.SectionTests
public import PhysicalMemory.SectionWait
public import PhysicalMemory.LoopWait
public import PhysicalMemory.HyperbolicWaitSmall

/-!
# Curvature bounds forced by a wait cutoff

These are the necessary conditions in the longest-wait theorem of
`notes/SPACES.md`. An essential loop violates the upper bound at some
scale. A section of excessive curvature violates it at every small scale.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Filter Topology Manifold Bundle
open scoped ContDiff

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [Nonempty X]
  {p : X} {K k : ℝ}

private theorem sqrt_two_bounds : 1 < √2 ∧ √2 < 2 := by
  constructor <;> nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

/-- The cubic lower estimate at every section. The diagonal bound is 2t.
Any strictly smaller coefficient than the section's own coefficient works. -/
theorem cubic [IsManifold (𝓡 d) ∞ X] [IsRiemannianManifold (𝓡 d) X]
    [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)]
    (hK : SectionalCurvature d p K) (hk : k < K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Bounded X (2*t) ((2-√2)*(2*t) + √2/48*k*(2*t)^3) := by
  obtain ⟨F,_,hF,hs⟩ := hK.normal
  let a : ℝ → ℝ := fun t => √2 - √2/12*k*t^2
  have ha : Tendsto a (𝓝[>] 0) (𝓝 (√2)) :=
    ((show Continuous a by unfold a; fun_prop).tendsto' 0 _ (by simp [a])).mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun t : ℝ => ((a t*t)^2 - 2*t^2) / t^4) (𝓝[>] 0) (𝓝 (-k/3)) := by
    have hl : Tendsto (fun t : ℝ => -k/3 + k^2*t^2/72) (𝓝[>] 0) (𝓝 (-k/3)) :=
      ((show Continuous (fun t : ℝ => -k/3 + k^2*t^2/72) by fun_prop).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    unfold a
    field_simp
    ring_nf
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ a t*t ∧ a t*t ≤ 2*t := by
    filter_upwards [ha.eventually (Ioo_mem_nhds (sqrt_pos_of_pos (by norm_num)) sqrt_two_bounds.2),
      self_mem_nhdsWithin] with t h ht
    have ht' : 0 < t := ht
    exact ⟨mul_nonneg h.1.le ht'.le, mul_le_mul_of_nonneg_right h.2.le ht'.le⟩
  filter_upwards [section_wait hF hs hk (s := fun t => a t*t) lim hp] with t h
  rwa [show (2-√2)*(2*t) + √2/48*k*(2*t)^3 = 4*t-2*(a t*t) by unfold a; ring]

private theorem simple (hX : IsCompleteRiemannian d X)
    (hw : ∀ D : ℝ, 0 < D → ∀ h, 0 ≤ h → Bounded X D h → h < (2-√2)*D) :
    SimplyConnectedSpace X := by
  by_contra ht
  have := hX.complete
  have := hX.distance
  obtain ⟨D,hD,h,hh,hlt,he⟩ := wait_of_complete_riemannian (EuclideanSpace ℝ (Fin d)) ht
    (show 2-√2 < 1 by linarith [sqrt_two_bounds.1])
  exact (hw D hD h hh he).not_ge hlt.le

theorem flat_cutoff (hX : IsCompleteRiemannian d X)
    (hw : ∀ D : ℝ, 0 < D → ¬ Bounded X D ((2-√2)*D)) :
    SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ 0 := by
  constructor
  · apply simple hX
    rintro D hD h _ ⟨E,ha,hb,ht,hr⟩
    by_contra! hle
    exact hw D hD ⟨E,ha,hb,by linarith,hr⟩
  intro p K hk
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  by_contra! hpos
  obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and (cubic hk hpos)).exists
  apply hw (2*t) (mul_pos two_pos ht)
  simpa using he

theorem negative_cutoff (hX : IsCompleteRiemannian d X) {R : ℝ} (hR : 0 < R)
    (hw : ∀ D : ℝ, 0 < D → ¬ Bounded X D (2*D - 4*R*arsinh (sinh (D/(2*R))/√2))) :
    SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2) := by
  constructor
  · apply simple hX
    rintro D hD h _ ⟨E,ha,hb,ht,hr⟩
    by_contra! hle
    exact hw D hD ⟨E,ha,hb,by linarith [(hyperbolic_cutoff_bounds hR hD.le).2],hr⟩
  intro p K hk
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  by_contra! hpos
  obtain ⟨F,_,hF,hk'⟩ := hk.normal
  let s : ℝ → ℝ := fun t => 2*R*arsinh (sinh (t/R)/√2)
  have eq (t : ℝ) : 2*(2*t) - 4*R*arsinh (sinh (2*t/(2*R))/√2) = 4*t-2*s t := by
    rw [mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
    unfold s
    ring
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ s t ∧ s t ≤ 2*t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hb := hyperbolic_cutoff_bounds hR (show 0 ≤ 2*t by positivity)
    rw [eq] at hb
    constructor <;> nlinarith [hb.1, hb.2, sqrt_two_bounds.1]
  obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and
    (section_wait hF hk' hpos (s := s) (hyperbolic_side_limit R hR) hp)).exists
  apply hw (2*t) (mul_pos two_pos ht)
  rwa [eq]

end PhysicalMemory.FourPoint
