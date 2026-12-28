module

public import PhysicalMemory.BendCriterion
public import PhysicalMemory.CircleWait
public import PhysicalMemory.ClockShift
public import PhysicalMemory.FlatComparison
public import PhysicalMemory.HingeQuotient
public import PhysicalMemory.OneDimProfiles
public import PhysicalMemory.RingClassification

/-!
# The complete spaces excluding both the 17 and the 55

The programs are independent existence tests with free placement. Both
fail precisely on Euclidean spaces and intrinsic circles. The latter
case can occur only in dimension one.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle

variable {X : Type} [MetricSpace X]

/-- An isometry onto the second space preserves the possible read values
of every program with parts at rest. -/
theorem possible_rest_iff_of_isometry [Nonempty X] {Y : Type} [MetricSpace Y] [Nonempty Y]
    (e : X ≃ᵢ Y) (P : Program) (v : P.Op → ℕ) :
    Possible (World.rest X) P v ↔ Possible (World.rest Y) P v :=
  Delays.possible_iff (D := Delays.metric X) (D' := Delays.metric Y)
    e (fun _ => 0) zero_lt_one e.surjective (fun p q => by simp [Delays.metric, e.dist_eq]) P v

/-- A geodesic zero-dimensional manifold has only one point. -/
theorem ShortestPaths.subsingleton [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    (hs : ShortestPaths X) : Subsingleton X := by
  have : DiscreteTopology X := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) X
  constructor
  intro p q
  obtain ⟨γ, h₀, h₁, hγ⟩ := hs p q
  change IsRay γ 0 (dist p q) at hγ
  exact (isPreconnected_Icc.image γ hγ.continuousOn).subsingleton
    ⟨0, left_mem_Icc.mpr dist_nonneg, h₀⟩ ⟨_, right_mem_Icc.mpr dist_nonneg, h₁⟩

variable [Nonempty X] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- Two distinct shortest paths suffice for the 17 in higher dimensions.
In dimension one they force an intrinsic circle. -/
private theorem topology (hX : IsCompleteRiemannian d X)
    (h : ¬ Possible (World.rest X) Seventeen.program Seventeen.values) :
    SimplyConnectedSpace X ∨ (d = 1 ∧ IsIntrinsicCircle X) := by
  by_cases ht : SimplyConnectedSpace X
  · exact .inl ht
  have := hX.proper
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨q, htwo⟩ := LoopSeventeen.two_of_not_simplyConnected hX.shortestPaths ht p
  have hd : d < 2 := lt_of_not_ge (fun hd => h (Seventeen.of_two_paths hd hX htwo))
  interval_cases d
  · have := hX.shortestPaths.subsingleton
    obtain ⟨z,w,ne,_⟩ := htwo
    exact (ne (Subsingleton.elim z w)).elim
  · right
    refine ⟨rfl, ?_⟩
    rcases (twoProfiles_of_dimension_one hX.shortestPaths).classify hX.shortestPaths with tree | circle
    · exact (tree.2.1 p q htwo).elim
    · exact circle

theorem both_impossible_iff (hX : IsCompleteRiemannian d X) :
    ((¬ Possible (World.rest X) Seventeen.program Seventeen.values) ∧
      ¬ Possible (World.rest X) Bend.program Bend.values) ↔
      Nonempty (X ≃ᵢ EuclideanSpace ℝ (Fin d)) ∨ (d = 1 ∧ IsIntrinsicCircle X) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    rcases topology hX h₁ with ht | hc
    · exact .inl (hX.euclidean_of_flat ht fun _ _ hk =>
        le_antisymm (Seventeen.nonpositive hX h₁ hk) (Bend.nonnegative hX h₂ hk))
    · exact .inr hc
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      rw [possible_rest_iff_of_isometry e, possible_rest_iff_of_isometry e]
      exact ⟨Seventeen.inner _, Bend.not_possible_inner _⟩
    · obtain ⟨_, L, hL, ⟨e⟩⟩ := h
      have : Fact (0 < L) := ⟨hL⟩
      rw [possible_rest_iff_of_isometry e.symm, possible_rest_iff_of_isometry e.symm]
      exact ⟨Seventeen.circle L, Bend.not_possible (Bend.weighted_circle L)⟩

end PhysicalMemory
