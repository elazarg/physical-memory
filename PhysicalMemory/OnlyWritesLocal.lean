module

public import PhysicalMemory.OnlyWrites
public import PhysicalMemory.Geometry.Riemannian

/-!
# Replaying final values in a small ball

The Riemannian case of Theorem 2 of `notes/RECALL.md`. Only finitely many
strict distance comparisons are needed for a given program. A sufficiently
accurate copy of the planar configuration preserves all of them. It suffices
that one point of the target space admit these Euclidean approximations.
-/

namespace PhysicalMemory.OnlyWrites

open Set Metric Manifold Bundle
open scoped ContDiff

variable {X : Type} [MetricSpace X] {d : ℕ} {p : X} {ρ : ℝ}

/-- Approximate a finite configuration to within less than half of
the smallest gap in the required strict comparisons. -/
private theorem approximate (hp : FlatAt d p) (hρ : 0 < ρ) {T : Type} [Finite T]
    (a b : T → EuclideanSpace ℝ (Fin d))
    (far : ∀ i j, i ≠ j → dist (a i) (b j) < dist (a j) (b j)) :
    ∃ x y : T → ball p ρ, ∀ i j, i ≠ j → dist (x i) (y j) < dist (x j) (y j) := by
  let S := range a ∪ range b
  have ha (i) : a i ∈ S := .inl (mem_range_self i)
  have hb (i) : b i ∈ S := .inr (mem_range_self i)
  let I : Set (T × T) := {q | q.1 ≠ q.2}
  let gap (q : T × T) := dist (a q.2) (b q.2) - dist (a q.1) (b q.2)
  have room : ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → 2 * δ < gap (i, j) := by
    by_cases h : I.Nonempty
    · obtain ⟨q, hq, hm⟩ := I.exists_min_image gap I.toFinite h
      have hpos : 0 < gap q := sub_pos.mpr (far _ _ hq)
      refine ⟨gap q / 3, by positivity, fun i j hij => ?_⟩
      linarith [hm (i, j) hij]
    · exact ⟨1, one_pos, fun i j hij => (h ⟨(i, j), hij⟩).elim⟩
  obtain ⟨δ, hδ, hgap⟩ := room
  obtain ⟨ε, hε, _, g, hball, hdist⟩ :=
    hp S ((finite_range a).union (finite_range b)) δ hδ ρ hρ
  refine ⟨fun i => ⟨g (a i), mem_ball'.mpr (hball _ (ha i))⟩,
    fun i => ⟨g (b i), mem_ball'.mpr (hball _ (hb i))⟩, ?_⟩
  intro i j hij
  change dist (g (a i)) (g (b j)) < dist (g (a j)) (g (b j))
  have h := mul_lt_mul_of_pos_left (hgap i j hij) hε
  dsimp [gap] at h
  linarith [(abs_le.mp (hdist _ (ha i) _ (hb j))).2, (abs_le.mp (hdist _ (ha j) _ (hb j))).1]

variable [Nonempty X] {P : Program} {M : World} {f : P.Reg → ℕ}

/-- The threads and registers may all be placed in an arbitrarily small
ball about a point with a Euclidean tangent of dimension at least two.
Only final register values are observed. -/
public theorem near (hp : FlatAt d p) (hd : 2 ≤ d) (hρ : 0 < ρ)
    (E : Execution P M) (hf : ∀ r, E.Final r (f r)) :
    ∃ F : Execution P (World.rest X), (∀ r, F.Final r (f r)) ∧
      (∀ i, F.line i ∈ ball p ρ) ∧ ∀ r, F.regLine r ∈ ball p ρ := by
  obtain ⟨a, b, far⟩ := plane_positions P.Thread
  let J : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hd)
  obtain ⟨x, y, hxy⟩ := approximate hp hρ (J ∘ a) (J ∘ b) (by
    intro i j hij
    simp only [Function.comp_apply, J.isometry.dist_eq]
    exact far i j hij)
  have : Nonempty (ball p ρ) := ⟨⟨p, mem_ball_self hρ⟩⟩
  obtain ⟨F, hF⟩ := realize x y hxy (fun r => candidate E (hf r))
  -- The ball carries the subspace metric, so all arrival times are unchanged.
  let G : Execution P (World.rest X) :=
    ⟨fun i => (F.line i).val, fun r => (F.regLine r).val, F.time, F.time_lt, F.land_ne⟩
  exact ⟨G, hF, fun i => (F.line i).property, fun r => (F.regLine r).property⟩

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
