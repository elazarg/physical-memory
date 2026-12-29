module

public import PhysicalMemory.RoundTest.Constant
public import PhysicalMemory.RoundTest.Exclusion
public import PhysicalMemory.Geometry.Sphere

/-!
# Short cuts in closed spaces of constant curvature

In a closed space of constant curvature, either the space is round
or every point admits two minimizing routes to some point strictly
before the first possible spherical focus.
-/

@[expose] public section

namespace PhysicalMemory

open Manifold Bundle Set

theorem ConstantSpace.short_cut {X : Type} [MetricSpace X] {k r e : ℝ} {n : ℕ}
    (H : ConstantSpace X k r e n) (hn : 2 ≤ n)
    (hs : ¬ Similar X (UnitSphere (EuclideanSpace ℝ (Fin (n+1))))) (x : X) :
    ∃ y, TwoPaths x y ∧ Short k (dist x y) := by
  by_contra h
  obtain ⟨hk,w,hw,hall⟩ := H.poles_of_cuts hn x fun y hxy ht hle => by
    have hc : ¬ Short k (dist x y) := fun hh => h ⟨y,ht,hh⟩
    have hk : 0 < k := by
      by_contra hn
      exact hc ⟨dist_pos.mpr hxy, fun hp => (hn hp).elim⟩
    exact ⟨hk, (hle hk).eq_or_lt.resolve_right fun hlt => hc ⟨dist_pos.mpr hxy, fun _ => hlt⟩⟩
  have hnw : w ≠ x := by
    intro he
    rw [he, dist_self, mul_zero] at hw
    exact Real.pi_pos.ne hw
  exact hs (H.similar_sphere hn isOpen_univ ⟨x,mem_univ x⟩ (.inl ⟨x,mem_univ x,w,hnw,hall⟩))

namespace RoundTest

variable {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)]

/-- Keep the polar charts and the two routes for the construction in `Routes`. -/
theorem round_or_cut_space (hX : IsClosedRiemannian 3 X) (h : ¬ OccursOver X before) :
    Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) ∨
      ∃ k r e, HasConstantCurvature (EuclideanSpace ℝ (Fin 3)) X k ∧ ConstantSpace X k r e 3 ∧
        ∀ x : X, ∃ y, TwoPaths x y ∧ Short k (dist x y) := by
  have := hX.connected
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨k,hk⟩ := constant_of_missing (d := 3) (by decide) h
  obtain ⟨r,hr,hl⟩ := exists_lawOfCosines (EuclideanSpace ℝ (Fin 3)) (X := X) (k := k) fun p => by
    obtain ⟨C,hC⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin 3)) p
    exact ⟨C,hC,hk p (mem_univ p) C.g hC.eq_inner⟩
  obtain ⟨r',e,H⟩ := hl.exists_constantSpace (d := 2) (by decide) hX hr
  exact ⟨k,r',e,hk,H,H.short_cut (by decide) hn⟩

theorem round_or_short_cut (hX : IsClosedRiemannian 3 X) (h : ¬ OccursOver X before) :
    Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) ∨
      ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin 3)) X k ∧
        ∀ x : X, ∃ y, TwoPaths x y ∧ Short k (dist x y) := by
  apply (round_or_cut_space hX h).imp_right
  rintro ⟨k,_,_,hk,_,hc⟩
  exact ⟨k,hk,hc⟩

end RoundTest
end PhysicalMemory
