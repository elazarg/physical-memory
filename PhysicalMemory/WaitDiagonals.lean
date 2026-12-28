module

public import PhysicalMemory.LoopSeventeenCut
public import PhysicalMemory.BoundedWait

/-!
# Extending the two diagonals of the wait test

Only the distances AB and Cx have prescribed upper bounds. Extending
one of these segments increases each competing sum by at most the
increase in the diagonal. Uniqueness is needed only below the bound.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.FourPoint

open Manifold Bundle

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {D h : ℝ}

private theorem extend_diagonal (hX : IsCompleteRiemannian d X)
    (hu : ∀ p q : X, dist p q < D → ¬ TwoPaths p q)
    {A B : X} (hab : dist A B ≤ D) (hne : A ≠ B) :
    ∃ a, dist a B = D ∧ dist A B + dist A a = D := by
  rcases hab.eq_or_lt with e | h
  · exact ⟨A, e, by simp [e]⟩
  rw [dist_comm] at h
  obtain ⟨a, ha, ha'⟩ := LoopSeventeen.extend_to hX (hu B) h hne.symm
  rw [dist_comm B A, ha] at ha'
  exact ⟨a, (dist_comm _ _).trans ha, ha'⟩

theorem Bounded.diagonals [Nonempty X] (hX : IsCompleteRiemannian d X)
    (hu : ∀ p q : X, dist p q < D → ¬ TwoPaths p q) (hh : 0 ≤ h) (he : Bounded X D h) :
    ∃ A B C x : X, dist A B = D ∧ dist C x = D ∧
      dist A C + dist B x + h < 2*D ∧ dist A x + dist C B + h < 2*D := by
  obtain ⟨A, B, C, x, hab, hcx, h₁, h₂⟩ := (bounded_iff hh).mp he
  have hAB : A ≠ B := by
    rintro rfl
    rw [dist_self] at h₁
    linarith [dist_triangle_left C x A, dist_comm A C, dist_comm A x]
  have hCx : C ≠ x := by
    rintro rfl
    rw [dist_self] at h₁
    linarith [dist_triangle_right A B C]
  obtain ⟨a, ha, ha'⟩ := extend_diagonal hX hu hab hAB
  obtain ⟨c, hc, hc'⟩ := extend_diagonal hX hu hcx hCx
  refine ⟨a, B, c, x, ha, hc, ?_, ?_⟩
  · linarith only [ha', hc', h₁, dist_triangle_left a C A, dist_triangle a C c]
  · linarith only [ha', hc', h₂, dist_triangle_left a x A, dist_triangle_right c B C,
      dist_comm C c]

end PhysicalMemory.FourPoint
