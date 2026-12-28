module

public import PhysicalMemory.ChordInterpolation
public import PhysicalMemory.Geometry.ModelHessian
public import PhysicalMemory.SectionChange

/-!
# Uniform comparison at small scales

On a closed manifold compactness gives a common radius for the
curvature comparison and for uniqueness of short geodesics. The
radius can be reduced to keep the model cosine positive.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Real Set Filter Metric Manifold Bundle Topology

variable {X : Type} [MetricSpace X]

theorem LocallyUniquePaths.uniform [CompactSpace X] (h : LocallyUniquePaths X) :
    ∃ r > 0, ∀ x y : X, dist x y < r → ¬ TwoPaths x y := by
  let P := fun U : Set X => ∀ x ∈ U, ∀ y ∈ U, ¬ TwoPaths x y
  have localP (q : X) : ∃ r > 0, P (ball q r) := by
    obtain ⟨r, hr, hu⟩ := h q
    refine ⟨r, hr, ?_⟩
    rintro x hx y hy ⟨z,w,hne,he,hz,hw⟩
    exact hne (hu x hx y hy z w hz hw he)
  obtain ⟨r,hr,hp⟩ := uniform_comparison_radius isCompact_univ
    (P := P) (fun h hsub x hx y hy => h x (hsub hx) y (hsub hy)) localP
  exact ⟨r,hr,fun x y hxy => hp x (mem_univ _) x (mem_ball_self hr) y (mem_ball'.mpr hxy)⟩

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {k : ℝ}

/-- The same positive radius works for every centre and every choice
of a shortest segment. The curvature bound can have either sign. -/
theorem IsClosedRiemannian.small_chords (hX : IsClosedRiemannian d X)
    (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ k) :
    ∃ r > 0, Short k (2*r) ∧ ∀ p : X, ModelChordOn k (ball p r) := by
  have := hX.compact
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  have localMid (p : X) : ∃ r > 0, ModelMidOn k (ball p r) := by
    obtain ⟨C, hg⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
    exact C.exists_modelMidOn hg hX.shortestPaths (SectionalCurvature.le_chart hX.toComplete hk C hg)
  obtain ⟨δ,hδ,hmid⟩ := uniform_comparison_radius isCompact_univ ModelMidOn.mono localMid
  have good : ∀ᶠ t in 𝓝 (0:ℝ), 0 < cs k t ∧ √k*t < π := by
    apply Filter.Eventually.and
    · exact (contDiff_cs.continuous.tendsto 0).eventually (lt_mem_nhds (by simp))
    · exact ((continuous_const.mul continuous_id).tendsto 0).eventually (gt_mem_nhds (by simp [pi_pos]))
  obtain ⟨ε,hε,hgood⟩ := Metric.mem_nhds_iff.mp good
  let r := min δ ε / 3
  have hr : 0 < r := by unfold r; positivity
  have small (t : ℝ) (ht : t ∈ Icc 0 (2*r)) : 0 < cs k t ∧ √k*t < π := by
    apply hgood
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    unfold r at ht
    linarith [ht.2, min_le_right δ ε]
  have hs : Short k (2*r) := ⟨by positivity, fun _ => (small _ (right_mem_Icc.mpr (by positivity))).2⟩
  refine ⟨r,hr,hs,fun p => ModelMidOn.chord hX.shortestPaths hr (fun t ht => (small t ht).1) hs ?_⟩
  exact (hmid p (mem_univ _)).mono (ball_subset_ball (by unfold r; linarith [min_le_left δ ε]))

end PhysicalMemory
