module

public import PhysicalMemory.OnlyWrites
public import PhysicalMemory.LocalSchedule
public import PhysicalMemory.Geometry.Riemannian

/-!
# Replaying final values in a small ball

The Riemannian case of Theorem 2 of `notes/RECALL.md`. First realize
the given final values in the plane. The local replay theorem then
copies that execution into any ball about the chosen point.
-/

namespace PhysicalMemory.OnlyWrites

open Set Metric Manifold Bundle
open scoped ContDiff

variable {X : Type} [MetricSpace X] {d : ℕ} {p : X} {ρ : ℝ}

variable [Nonempty X] {P : Program} {M : World} {f : P.Reg → ℕ}

/-- The threads and registers may all be placed in an arbitrarily small
ball about a point with a Euclidean tangent of dimension at least two.
Only final register values are observed. -/
public theorem near (hp : FlatAt d p) (hd : 2 ≤ d) (hρ : 0 < ρ)
    (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    ∃ F : Execution P (World.rest X), (∀ r, F.Final r (f r)) ∧
      (∀ i, F.line i ∈ ball p ρ) ∧ ∀ r, F.regLine r ∈ ball p ρ := by
  obtain ⟨F, hF⟩ := plane E hf
  obtain ⟨G, ha, hb, _, _, _, final⟩ := hp.replay_rest hd hρ F
  exact ⟨G, fun r => (final _ _).mp (hF r), ha, hb⟩

/-- Every possible vector of final values occurs at rest in every smooth
Riemannian manifold of dimension at least two. -/
public theorem riemannian (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsRiemannianManifold 𝓘(ℝ, V) X] (hd : 2 ≤ Module.finrank ℝ V)
    (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    ∃ F : Execution P (World.rest X), ∀ r, F.Final r (f r) := by
  obtain ⟨p⟩ : Nonempty X := inferInstance
  obtain ⟨F, hF, _⟩ := near (flatAt_of_riemannian V rfl p) hd one_pos E hf
  exact ⟨F, hF⟩

/-- Specialization to the closed spaces of the geometry paper. -/
public theorem closed [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    (hX : IsClosedRiemannian d X) (hd : 2 ≤ d)
    (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    ∃ F : Execution P (World.rest X), ∀ r, F.Final r (f r) := by
  obtain ⟨p⟩ : Nonempty X := inferInstance
  obtain ⟨F, hF, _⟩ := near (hX.flatAt p) hd one_pos E hf
  exact ⟨F, hF⟩

end PhysicalMemory.OnlyWrites
