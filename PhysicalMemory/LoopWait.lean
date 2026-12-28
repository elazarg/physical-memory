module

public import PhysicalMemory.BoundedWait
public import PhysicalMemory.ShortLoopLocal
public import PhysicalMemory.ShortLoopArc
public import PhysicalMemory.Geometry.Riemannian

/-!
# Waiting on an almost shortest loop

Quarter turns give a wait arbitrarily close to the diagonal bound in
`notes/SPACES.md`. The diameter bound may change with the requested
ratio. The observation consists of read values and one wait, with
freely chosen thread and register positions.
-/

namespace PhysicalMemory.FourPoint

open ShortLoop Manifold Bundle

variable {X : Type} [MetricSpace X] [Nonempty X] [CompleteSpace X] {c : ℝ}

/-- In a complete geodesic space with local homotopies and an essential
loop, no constant below one bounds the ratio of the wait to D. -/
public theorem wait_of_not_simplyConnected (hs : ShortestPaths X) (hl : Local X)
    (ht : ¬ SimplyConnectedSpace X) (hc : c < 1) :
    ∃ D > 0, ∃ h ≥ 0, c * D < h ∧ Bounded X D h := by
  obtain ⟨k, hk, hk'⟩ := exists_between (max_lt hc zero_lt_one)
  have hk₀ : 0 < k := (le_max_right _ _).trans_lt hk
  have hck : c < k := (le_max_left _ _).trans_lt hk
  have hδ : 0 < (1 - k) / 8 := by linarith
  obtain ⟨L, hL, f, hloop, hLip, hf⟩ := almost_circle hs hl ht hδ
  -- The Lipschitz bound controls all four sides and both diagonals.
  have arc (s t : ℝ) (h₁ : 0 ≤ s) (h₂ : s ≤ t) (h₃ : t ≤ L) :
      dist (f s) (f t) ≤ t - s := by
    have h := hLip.dist_le_mul (x := s) ⟨h₁, h₂.trans h₃⟩ (y := t) ⟨h₁.trans h₂, h₃⟩
    simpa [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr h₂)] using h
  -- Only the diagonals need a lower bound.
  have diag (s t : ℝ) (h₁ : 0 ≤ s) (h₂ : t - s = L/2) (h₃ : t ≤ L) :
      L/2 - (1-k)/8 * L ≤ dist (f s) (f t) := by
    have h := hf s t h₁ (by linarith) h₃
    rw [h₂, show L - L/2 = L/2 by ring, min_self] at h
    linarith [(abs_le.mp h).1]
  have gap : L/2 + k * (L/2) < dist (f 0) (f (L/2)) + dist (f (L/4)) (f (3*L/4)) := by
    linarith [diag 0 (L/2) le_rfl (by ring) (by linarith),
      diag (L/4) (3*L/4) (by linarith) (by ring) (by linarith), mul_pos hδ hL]
  have hh : 0 ≤ k * (L/2) := by positivity
  refine ⟨L/2, half_pos hL, k * (L/2), hh, mul_lt_mul_of_pos_right hck (half_pos hL),
    (bounded_iff hh).mpr ⟨f 0, f (L/2), f (L/4), f (3*L/4), ?_, ?_, ?_, ?_⟩⟩
  · linarith [arc 0 (L/2) le_rfl (by linarith) (by linarith)]
  · linarith [arc (L/4) (3*L/4) (by linarith) (by linarith) (by linarith)]
  · linarith [arc 0 (L/4) le_rfl (by linarith) (by linarith),
      arc (L/2) (3*L/4) (by linarith) (by linarith) (by linarith)]
  · have h := arc (3*L/4) L (by linarith) (by linarith) le_rfl
    rw [← hloop, dist_comm] at h
    rw [dist_comm (f (L/2)) (f (L/4))]
    linarith [arc (L/4) (L/2) (by linarith) (by linarith) (by linarith)]

/-- The complete Riemannian case needs no curvature hypothesis. -/
public theorem wait_of_complete_riemannian (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, V) x)]
    [IsRiemannianManifold 𝓘(ℝ, V) X] (ht : ¬ SimplyConnectedSpace X) (hc : c < 1) :
    ∃ D > 0, ∃ h ≥ 0, c * D < h ∧ Bounded X D h :=
  wait_of_not_simplyConnected (shortestPaths_of_complete V) (local_of_charted V) ht hc

end PhysicalMemory.FourPoint
