module

public import PhysicalMemory.Geometry.Main

/-!
# Manifolds of dimension zero

A connected closed manifold of dimension zero is a point. Two events that are not comparable occur over every other
space and not over a point. With this Theorem 1.2 and Corollary 7.3 of the memory paper hold in all dimensions.
-/

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle

theorem IsClosedRiemannian.subsingleton {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 0) x)] (hX : IsClosedRiemannian 0 X) : Subsingleton X := by
  have := hX.connected
  have : DiscreteTopology X := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) X
  exact PreconnectedSpace.trivial_of_discrete

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- Two events that are not comparable require two points. -/
theorem OrdersSubset.subsingleton [Subsingleton X] (h : OrdersSubset Y X) : Subsingleton Y := by
  by_contra hY
  obtain ⟨y, y', hy⟩ := not_subsingleton_iff_nontrivial.1 hY |>.exists_pair_ne
  have : IsStrictOrder Bool fun _ _ => False := { irrefl := fun _ => id, trans := fun _ _ _ h _ => h }
  obtain ⟨t, x, -, h2⟩ := h Bool (fun _ _ => False) ⟨fun _ => 0, fun e => if e then y else y', fun _ _ => False.elim,
    fun e f hne _ _ => by cases e <;> cases f <;> simp_all [eq_comm]⟩
  have h3 := h2 false true Bool.false_ne_true id id
  rw [Subsingleton.elim (x false) (x true), dist_self] at h3
  exact h3.not_ge (abs_nonneg _)

theorem Similar.of_subsingleton [Nonempty X] [Nonempty Y] [Subsingleton X] [Subsingleton Y] : Similar X Y :=
  ⟨1, one_pos, ⟨fun _ => Classical.arbitrary Y, fun _ => Classical.arbitrary X, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩, fun x y => by rw [Subsingleton.elim x y, dist_self, dist_self, mul_zero]⟩

/-- Theorem 1.1 of the geometry paper together with the case of a point. -/
theorem IsClosedRiemannian.similar_of_ordersSubset {d e : ℕ} [Nonempty X] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] [RiemannianBundle (fun y : Y => TangentSpace (𝓡 e) y)]
    (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian e Y) (h : OrdersSubset X Y) (h' : OrdersSubset Y X) :
    Similar X Y := by
  rcases d with _ | d
  · have := hX.subsingleton
    have := h'.subsingleton
    exact .of_subsingleton
  rcases e with _ | e
  · have := hY.subsingleton
    have := h.subsingleton
    exact .of_subsingleton
  exact hX.similar hY fun E _ r _ => ⟨h E r, h' E r⟩

end PhysicalMemory
