module

public import PhysicalMemory.CartanHyperbolic
public import PhysicalMemory.CoshPtolemy
public import PhysicalMemory.HyperbolicWaitBound
public import PhysicalMemory.WaitCurvature
public import PhysicalMemory.WaitDiagonals

/-!
# The wait test for every strictly negative upper curvature bound

Simple connectivity and the curvature bound give global comparison.
Extend the diagonals to the specified length and apply the hyperbolic
Ptolemy inequality. Both competing sums would have to beat the square's
side sum for the observed wait to exceed the model cutoff.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Manifold Bundle

variable {d : ℕ} {X : Type} [MetricSpace X] [Nonempty X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {R D h : ℝ}

/-- A run achieving the prescribed reads and strictly exceeding h
forces h below the cutoff. Both diagonal distances are bounded by D. -/
theorem bounded_lt_of_curvature (hX : IsCompleteRiemannian d X) (ht : SimplyConnectedSpace X)
    (hR : 0 < R) (hk : ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2))
    (hh : 0 ≤ h) (he : Bounded X D h) :
    h < 2*D - 4*R*arsinh (sinh (D/(2*R))/√2) := by
  have := hX.proper
  obtain ⟨hcat, hc⟩ := cartan_hyperbolic hX ht hR hk
  have hu := (hX.localCATZero (fun p K h => (hk p K h).trans
    (neg_nonpos.mpr (by positivity)))).unique hX.shortestPaths
  obtain ⟨A, B, C, x, hab, hcx, hx, hy⟩ := he.diagonals hX (fun p q _ => hu p q) hh
  have hp := hc.ptolemy hR hX.shortestPaths hcat A B C x
  rw [hab, hcx] at hp
  have hD : 0 ≤ D := dist_nonneg.trans hab.le
  have upper {a b : ℝ} (hs : a + b + h < 2*D) :
      (a / (2*R) + b / (2*R))/2 < (2*D - h)/(4*R) := by
    field_simp
    linarith
  rw [add_comm (dist A x)] at hy
  have hbound := arsinh_lt_of_products (by positivity) (by positivity) (by positivity) hp
    (upper hx) (upper hy)
  linarith only [(lt_div_iff₀ (by positivity : 0 < 4*R)).mp hbound]

theorem negative_cutoff_iff (hX : IsCompleteRiemannian d X) (hR : 0 < R) :
    (∀ D : ℝ, 0 < D → ¬ Bounded X D (2*D - 4*R*arsinh (sinh (D/(2*R))/√2))) ↔
    SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ -(1/R^2) :=
  ⟨negative_cutoff hX hR, fun ⟨ht, hk⟩ _ hD he =>
    (bounded_lt_of_curvature hX ht hR hk (hyperbolic_cutoff_bounds hR hD.le).1 he).false⟩

end PhysicalMemory.FourPoint
