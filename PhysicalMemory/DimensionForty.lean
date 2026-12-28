module

public import PhysicalMemory.DimensionFortyEvents
public import PhysicalMemory.DimensionFortySpace
public import PhysicalMemory.DimensionTestHyperbolic
public import PhysicalMemory.SpherePatch
public import PhysicalMemory.LocalSchedule
public import PhysicalMemory.Geometry.Riemannian

/-!
# Forty operations separate three-space from the round sphere

The subset obstruction holds on any round sphere if one more event
is spacelike to all the subsets. The five extra operations enforce
precisely this condition, even when every part moves independently.
-/

@[expose] public section

namespace PhysicalMemory

/-- No round sphere of dimension d realizes the signal order on
the proper nonempty subsets of d + 2 elements together with one
unrelated event. The given coordinates can cover any part of the sphere. -/
theorem SpherePatch.not_signal_order {d : ℕ} (hd : 0 < d) {X : Type} [MetricSpace X]
    (R : Set.Ioi (0 : ℝ)) (f : X → EuclideanSpace ℝ (Fin (d+1)))
    (hf : ∀ x, ‖f x‖ = 1) (hR : ∀ x y, dist x y = R.val * Real.arccos (inner ℝ (f x) (f y)))
    (o : ℝ × X) :
    ¬ ∃ e : Middle (d+2) → ℝ × X, (∀ S, Spacelike o (e S)) ∧
      ∀ S T, Reach (e S) (e T) ↔ S.1 ⊆ T.1 := by
  rintro ⟨e, ho, he⟩
  obtain ⟨t, x, h⟩ := flatten R (f o.2) (hf o.2) (fun S => (e S).1 - o.1)
    (fun S => f (e S).2) (fun _ => hf _) (fun S => by rw [← hR]; exact ho S)
  apply DimensionTest.not_signal_order hd
  refine ⟨fun S => (t S, x S), fun S T => ?_⟩
  refine (h S T).trans ?_
  rw [← hR, sub_sub_sub_cancel_right]
  exact he S T

namespace DimensionForty

/-- The sphere obstruction requires only the prescribed reads. -/
theorem not_moving_sphere (R : Set.Ioi (0 : ℝ)) :
    ¬ Possible (World.moving (RoundSphere R)) program values := by
  rintro ⟨E, hE⟩
  exact SpherePatch.not_signal_order two_pos R (fun x : RoundSphere R => x.1)
    (fun x => x.2) RoundSphere.dist_eq (E.landAt 10 0) (subset_events E hE)

theorem not_rest_sphere (R : Set.Ioi (0 : ℝ)) :
    ¬ Possible (World.rest (RoundSphere R)) program values :=
  fun h => not_moving_sphere R h.moving_of_rest

theorem not_moving_hyperbolic : ¬ Possible (World.moving UpperHalfPlane) program values :=
  fun h => DimensionTest.not_moving_hyperbolic (possible_thirty_five h)

theorem not_rest_hyperbolic : ¬ Possible (World.rest UpperHalfPlane) program values :=
  fun h => not_moving_hyperbolic h.moving_of_rest

theorem moving_iff {d : ℕ} :
    Possible (World.moving (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d :=
  ⟨fun h => DimensionTest.moving_iff.mp (possible_thirty_five h),
   fun hd => (possible_euclidean hd).moving_of_rest⟩

theorem rest_iff {d : ℕ} :
    Possible (World.rest (EuclideanSpace ℝ (Fin d))) program values ↔ 3 ≤ d :=
  ⟨fun h => moving_iff.mp h.moving_of_rest, possible_euclidean⟩

open Metric Manifold Bundle
open scoped ContDiff

/-- All eight threads and eleven registers can remain at rest within
any prescribed ball of a smooth Riemannian manifold of dimension ≥ 3. -/
theorem riemannian {X : Type} [MetricSpace X] [Nonempty X]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsRiemannianManifold 𝓘(ℝ, V) X] (hd : 3 ≤ Module.finrank ℝ V)
    (p : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Execution program (World.rest X), F.Produces values ∧
      (∀ i, F.line i ∈ ball p ρ) ∧ ∀ r, F.regLine r ∈ ball p ρ :=
  Possible.rest_near (flatAt_of_riemannian V rfl p) hd hρ possible_three

end DimensionForty

end PhysicalMemory
