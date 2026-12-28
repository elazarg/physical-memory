module

public import PhysicalMemory.ShortLoopSites
public import PhysicalMemory.ShortLoopLocal
public import PhysicalMemory.ShortLoopArc
public import PhysicalMemory.Geometry.Riemannian

/-!
# Nineteen operations from an essential loop

Part 1 of the theorem in `notes/SPACES.md`, "Every complete space".
Choose a loop with distances close to those on a circle and use six
of its eighths. Completeness handles the case where essential loops
become arbitrarily short at infinity.
-/

namespace PhysicalMemory.Nineteen

open ShortLoop Manifold Bundle

variable {X : Type} [MetricSpace X] [Nonempty X] [CompleteSpace X]

/-- In a complete geodesic space with local homotopies, any failure of
simple connectivity permits the nineteen-operation read values. -/
public theorem of_not_simplyConnected (hs : ShortestPaths X) (hl : Local X)
    (ht : ¬ SimplyConnectedSpace X) : Possible (World.rest X) program values := by
  obtain ⟨L, hL, f, _, _, hf⟩ := almost_circle hs hl ht (show (0:ℝ) < 1/8000 by norm_num)
  let d := L/8
  have hd : 0 < d := by unfold d; positivity
  have hd' : L = 8*d := by unfold d; ring
  have arc (s t r : ℝ) (h₁ : 0 ≤ s) (h₂ : s ≤ t) (h₃ : t ≤ L)
      (he : min (t - s) (L - (t - s)) = r) : |dist (f s) (f t) - r| ≤ d/1000 := by
    rw [← he, show d / 1000 = 1/8000 * L by unfold d; ring]
    exact hf s t h₁ h₂ h₃
  apply approximate hd (f 0) (f (3*d)) (f (5*d)) (f (7*d)) (f d) (f (4*d))
  case' by' => rw [dist_comm]
  case' cy => rw [dist_comm]
  case' cz => rw [dist_comm]
  all_goals
    refine arc _ _ _ (by linarith) (by linarith) (by linarith) ?_
    rw [min_def]
    split <;> linarith

/-- In every complete Riemannian manifold without boundary, the presence
of a noncontractible loop suffices. The thread and register positions are
freely chosen and the observation consists only of read values. -/
public theorem of_complete_riemannian (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsRiemannianManifold 𝓘(ℝ, V) X] (ht : ¬ SimplyConnectedSpace X) :
    Possible (World.rest X) program values :=
  of_not_simplyConnected (shortestPaths_of_complete V) (local_of_charted V) ht

end PhysicalMemory.Nineteen
