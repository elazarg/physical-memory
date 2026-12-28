module

public import PhysicalMemory.ComparisonTests
public import PhysicalMemory.NegativeWait
public import PhysicalMemory.WaitCutoff

/-!
# The observed wait tests every nonpositive upper curvature bound

Use the flat formula at zero and the hyperbolic formula at negative
curvature. The comparison is between the measured cutoff and the
model value at every positive diagonal bound.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.FourPoint

open Real Manifold Bundle

/-- Model wait for k ≤ 0, with the radius determined by k. -/
noncomputable def modelWait (k D : ℝ) : ℝ :=
  if k < 0 then
    let R := (√(-k))⁻¹
    2*D - 4*R*arsinh (sinh (D/(2*R))/√2)
  else (2-√2)*D

variable {d : ℕ} {X : Type} [MetricSpace X] [Nonempty X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {k : ℝ}

theorem cutoff_iff (hX : IsCompleteRiemannian d X) (hk : k ≤ 0) :
    (∀ D : ℝ, 0 < D → cutoff X D ≤ modelWait k D) ↔
      SimplyConnectedSpace X ∧ ∀ p : X, ∀ K, SectionalCurvature d p K → K ≤ k := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [← flat_cutoff_iff hX]
    refine forall_congr' fun D => forall_congr' fun hD => ?_
    have hpos : 0 ≤ 2-√2 := by norm_num
    rw [bounded_iff_lt_cutoff (mul_nonneg hpos hD.le), not_lt]
    simp [modelWait]
  let R := (√(-k))⁻¹
  have hR : 0 < R := inv_pos.mpr (sqrt_pos.mpr (neg_pos.mpr hk))
  have he : -(1/R^2) = k := by
    unfold R
    rw [inv_pow, one_div, inv_inv, sq_sqrt (neg_nonneg.mpr hk.le), neg_neg]
  have h := negative_cutoff_iff hX hR
  rw [he] at h
  rw [← h]
  refine forall_congr' fun D => forall_congr' fun hD => ?_
  rw [bounded_iff_lt_cutoff (hyperbolic_cutoff_bounds hR hD.le).1, not_lt]
  simp [modelWait, hk, R]

end PhysicalMemory.FourPoint
