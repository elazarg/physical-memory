module

public import PhysicalMemory.NormalCurvature
public import PhysicalMemory.NegativeSection
public import PhysicalMemory.PositiveSection
public import PhysicalMemory.LoopSeventeen

/-!
# Testing sectional curvature by read values

Use any orthonormal pair at the chosen point. A section of either strict
sign gives an execution in every ball about that point.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Manifold Bundle Metric
open scoped ContDiff

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {p : X} {K : ℝ}

/-- Some tangent two-plane at p has sectional curvature K. The coordinate
form is specified by the inner product, with no condition on the distances
between nearby points. -/
def SectionalCurvature (d : ℕ) {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (p : X) (K : ℝ) : Prop :=
  let V := EuclideanSpace ℝ (Fin d)
  let a := extChartAt (𝓡 d) p p
  ∃ g : V → V →L[ℝ] V →L[ℝ] ℝ,
    (∀ x v w, g x v w = inner ℝ (chartDeriv p x v) (chartDeriv p x w)) ∧
    ∃ u v, g a u u = 1 ∧ g a v v = 1 ∧ g a u v = 0 ∧
      g a (curv (christoffel g) a u v v) u = K

/-- Agreement with the curvature convention of the geometry library. -/
theorem SectionalCurvature.of_constant {k : ℝ} (hK : SectionalCurvature d p K)
    (hk : HasConstantCurvature (EuclideanSpace ℝ (Fin d)) X k) : K = k := by
  obtain ⟨g,hg,u,v,hu,hv,huv,rfl⟩ := hK
  have hc := (hk p (Set.mem_univ p) g hg).self_of_nhds
  rw [hc u v v, hv, huv, one_smul, zero_smul, sub_zero, map_smul, smul_apply, hu, smul_eq_mul, mul_one]

section Local

variable [IsManifold (𝓡 d) ∞ X] [IsRiemannianManifold (𝓡 d) X]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)]

omit [IsRiemannianManifold (𝓡 d) X] in
/-- In dimension at least two every point contributes a value to the curvature tests. -/
theorem SectionalCurvature.exists (hd : 2 ≤ d) (p : X) : ∃ K, SectionalCurvature d p K := by
  obtain ⟨g,hg⟩ := exists_isForm (E := EuclideanSpace ℝ (Fin d)) p
  let a := extChartAt (𝓡 d) p p
  obtain ⟨A,hA⟩ := hg.frame a (mem_extChartAt_target p) d (by simp)
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hu : g a (A u) (A u) = 1 := by simp [hA, u]
  have hv : g a (A v) (A v) = 1 := by simp [hA, v]
  have h : inner ℝ u v = 0 := by simp [u, v, i, j, EuclideanSpace.inner_single_left]
  have huv : g a (A u) (A v) = 0 := by
    have e := hA (u+v)
    simp only [map_add, add_apply, hu, hv, hg.symm a (A v) (A u), norm_add_sq_real, h] at e
    simp [u, v] at e
    linarith
  exact ⟨_,g,hg.eq_inner,A u,A v,hu,hv,huv,rfl⟩

theorem SectionalCurvature.normal (hK : SectionalCurvature d p K) :
    ∃ F : PlaneCoord → X, F 0 = p ∧ NormalDisk F ∧ Section F K := by
  obtain ⟨C,hC⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  obtain ⟨g,hg,u,v,hu,hv,huv,rfl⟩ := hK
  have he : g = C.g := by
    ext x v w
    rw [hg,hC.eq_inner]
  subst g
  exact ⟨C.disk u v, C.disk_zero u v, C.normalDisk u v hu hv huv, C.disk_section hC u v hu hv huv⟩

variable [Nonempty X]

theorem Seventeen.positive (hK : SectionalCurvature d p K)
    (hsign : 0 < K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ E : Execution program (World.rest X), E.Produces values ∧
      (∀ i, E.line i ∈ ball p ρ) ∧ ∀ j, E.regLine j ∈ ball p ρ := by
  obtain ⟨F,rfl,hF,hs⟩ := hK.normal
  exact positive_section hF hs hsign ρ hρ

theorem Bend.negative (hK : SectionalCurvature d p K)
    (hsign : K < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ E : Execution program (World.rest X), E.Produces values ∧
      (∀ i, E.line i ∈ ball p ρ) ∧ ∀ j, E.regLine j ∈ ball p ρ := by
  obtain ⟨F,rfl,hF,hs⟩ := hK.normal
  exact negative_execution hF hs hsign hρ

end Local

variable [Nonempty X]

theorem Seventeen.nonpositive (hX : IsCompleteRiemannian d X)
    (h : ¬ Possible (World.rest X) program values) (hK : SectionalCurvature d p K) : K ≤ 0 := by
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  by_contra! hsign
  obtain ⟨E,he,_⟩ := positive hK hsign zero_lt_one
  exact h ⟨E,he⟩

theorem Bend.nonnegative (hX : IsCompleteRiemannian d X)
    (h : ¬ Possible (World.rest X) program values) (hK : SectionalCurvature d p K) : 0 ≤ K := by
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  by_contra! hsign
  obtain ⟨E,he,_⟩ := negative hK hsign zero_lt_one
  exact h ⟨E,he⟩

/-- Failure of both read patterns implies contractibility and flatness. -/
theorem flat_of_impossible (hd : 2 ≤ d) (hX : IsCompleteRiemannian d X)
    (h₁ : ¬ Possible (World.rest X) Seventeen.program Seventeen.values)
    (h₂ : ¬ Possible (World.rest X) Bend.program Bend.values) :
    ContractibleSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K = 0 :=
  ⟨Seventeen.contractible_of_impossible hd hX h₁, fun _ _ hK =>
    le_antisymm (Seventeen.nonpositive hX h₁ hK) (Bend.nonnegative hX h₂ hK)⟩

end PhysicalMemory
