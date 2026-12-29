module

public import PhysicalMemory.RoundTest.Cut
public import PhysicalMemory.RoundTest.Routes

/-!
# A single order characterizes the round three-sphere up to scale
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Manifold Bundle

variable {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]

/-- In a smooth connected closed three-space, the 35-event order is absent
exactly on a round sphere. Event positions and times are free. -/
theorem round_iff (hX : IsClosedRiemannian 3 X) :
    ¬ OccursOver X before ↔ Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) := by
  refine ⟨fun h => ?_, round⟩
  rcases round_or_cut_space hX h with hr | ⟨k,r,e,_,H,hc⟩
  · exact hr
  have := hX.connected
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  obtain ⟨q,ht,hs⟩ := hc p
  exact (h (two_paths H ht hs)).elim

end PhysicalMemory.RoundTest
