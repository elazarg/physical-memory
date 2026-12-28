module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed Riemannian manifolds from finite causal orders: the statements

Events are pairs of a time and a place in a connected closed Riemannian manifold `X`. An event comes before another one
if a signal of speed one from the first arrives at the place of the second before its time. We ask which finite partial
orders occur as the order of finitely many events. They determine `X` up to a constant factor.

This file contains only the statements, over Mathlib. The proofs are in `Solution.lean`.
-/

@[expose] public section

open Manifold Bundle
open scoped ContDiff

namespace FiniteCausalOrders

/-- A smooth Riemannian metric on the `d`-dimensional manifold `X`: an inner product on each tangent space that depends
smoothly on the point. -/
abbrev SmoothMetric (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] :=
  ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)

/-- The Riemannian distance of the metric `g`: the infimum of the lengths of the continuously differentiable paths
between two points. It is finite if `X` is connected. -/
noncomputable def SmoothMetric.distance {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X] (g : SmoothMetric d X) (x y : X) : ℝ :=
  letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
  (riemannianEDist (𝓡 d) x y).toReal

/-- The distance on the round unit sphere `S^d` in the Euclidean space of dimension `d + 1`: the angle between two unit
vectors, which is the length of the shortest arc between them. -/
noncomputable def roundDistance (d : ℕ) (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : ℝ :=
  InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1)))

/-- The strict order `r` on `E` occurs as a causal order over a space `X` with the distance `δ`. Each element `e` is
placed at an event, at the time `t e` and the place `x e`. If `r e f`, then a signal of speed one from the event of `e`
arrives at the place of `f` before the time of `f`. If `e` and `f` are different and not comparable, then neither
signal arrives in time, and none arrives exactly at the time of the other event. -/
def Occurs {X : Type} (δ : X → X → ℝ) {E : Type} (r : E → E → Prop) : Prop :=
  ∃ (t : E → ℝ) (x : E → X), (∀ e f, r e f → δ (x e) (x f) < t f - t e) ∧
    ∀ e f, e ≠ f → ¬ r e f → ¬ r f e → |t f - t e| < δ (x e) (x f)

/-- Two spaces are similar: a bijection multiplies all distances by the same positive constant. -/
def Similar {X Y : Type} (δ : X → X → ℝ) (δ' : Y → Y → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ f : X ≃ Y, ∀ x y, δ' (f x) (f y) = c * δ x y

/-- Theorem 1.1. Two connected closed Riemannian manifolds of positive dimension have the same finite causal orders if
and only if they are isometric up to a constant factor. Their dimensions need not be assumed to be equal. -/
theorem same_orders_iff_similar {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y] [IsManifold (𝓡 e) ∞ Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (g : SmoothMetric d X) (h : SmoothMetric e Y) :
    (∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], Occurs g.distance r ↔ Occurs h.distance r) ↔
      Similar g.distance h.distance := by
  sorry

/-- Theorem 1.2. If two connected closed Riemannian manifolds have the same dimension, at least two, and every finite
causal order of the first occurs over the second, then they are isometric up to a constant factor, or the first is a
round sphere up to a constant factor. -/
theorem similar_or_round_of_orders_subset {d : ℕ} (hd : 2 ≤ d) {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (g : SmoothMetric d X) (h : SmoothMetric d Y)
    (hgh : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
      Occurs g.distance r → Occurs h.distance r) :
    Similar g.distance h.distance ∨ Similar g.distance (roundDistance d) := by
  sorry

/-- Theorem 1.3, first part. The round sphere is a true exception in the previous theorem. Every connected closed
manifold of dimension at least two has a Riemannian metric over which all finite causal orders of the round sphere
occur, and at least one other finite order occurs too. So this metric is not round. -/
theorem exists_metric_with_more_orders_than_round {d : ℕ} (hd : 2 ≤ d) {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] :
    ∃ g : SmoothMetric d X,
      (∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r],
        Occurs (roundDistance d) r → Occurs g.distance r) ∧
      ∃ (E : Type) (_ : Finite E) (r : E → E → Prop) (_ : IsStrictOrder E r),
        Occurs g.distance r ∧ ¬ Occurs (roundDistance d) r := by
  sorry

end FiniteCausalOrders
