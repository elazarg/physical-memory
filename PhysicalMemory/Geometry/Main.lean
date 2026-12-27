module

public import PhysicalMemory.Geometry.Sphere
public import PhysicalMemory.Geometry.Circle
public import PhysicalMemory.Geometry.Dimension

/-!
# Finite orders determine a closed Riemannian manifold

If all finite orders over a closed manifold `X` occur over a closed manifold `Y` of the same dimension, at least two,
then the two are similar, or `X` is similar to the round sphere. If the same finite orders occur over both, they are
similar.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

open scoped Manifold ContDiff

namespace PhysicalMemory

open Set Filter Topology Metric Bundle

variable {d : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)]

theorem similar_or_unitSphere (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    Similar X Y ∨ Similar X (UnitSphere (EuclideanSpace ℝ (Fin (d + 2)))) := by
  rcases similar_or_focus hd hX hY hXY with h | ⟨U, hU, hne, h⟩
  · exact .inl h
  rcases similar_or_lawOfCosines hd hX hY hXY with h' | ⟨k, r, hr, hlaw⟩
  · exact .inl h'
  obtain ⟨r', e, H⟩ := hlaw.exists_constantSpace hd hX hr
  refine .inr (H.similar_sphere (by omega) hU hne (h.imp_left fun h => ?_))
  have := hX.compact
  have := hX.connected
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, exists_antipode (EuclideanSpace ℝ (Fin (d + 1))) H.shortest H.nonBranching x (h x hx)⟩

/-- For equal dimensions, at least two. -/
theorem similar_of_iff (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X) (hY : IsClosedRiemannian (d + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r ↔ OccursOver Y r) :
    Similar X Y := by
  rcases similar_or_unitSphere hd hX hY fun E _ r _ => (hXY E r).1 with h | h
  · exact h
  rcases similar_or_unitSphere hd hY hX fun E _ r _ => (hXY E r).2 with h' | h'
  · exact h'.symm
  · exact h.trans h'.symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) Y]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
  [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (d + 1)) y)] in
/-- An inclusion of the orders gives an inequality of the dimensions. -/
theorem IsClosedRiemannian.dimension_le {d e : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin e)) Y] [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 e) y)] (hX : IsClosedRiemannian d X) (hY : IsClosedRiemannian e Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r → OccursOver Y r) :
    d ≤ e := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.zero_le e
  have := hX.connected
  have := hY.connected
  have := hY.compact
  have : Nontrivial X := nontrivial_of_chartedSpace hd
  exact PhysicalMemory.dimension_le (hX.flatAt (Classical.arbitrary X)) hY.shortestPaths hY.locallyUniquePaths hXY

/-- Closed manifolds of positive dimension over which the same finite orders occur are similar. -/
theorem IsClosedRiemannian.similar {d e : ℕ} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [ChartedSpace (EuclideanSpace ℝ (Fin (e + 1))) Y]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)]
    [RiemannianBundle (fun y : Y => TangentSpace (𝓡 (e + 1)) y)] (hX : IsClosedRiemannian (d + 1) X)
    (hY : IsClosedRiemannian (e + 1) Y)
    (hXY : ∀ (E : Type) [Finite E] (r : E → E → Prop) [IsStrictOrder E r], OccursOver X r ↔ OccursOver Y r) :
    Similar X Y := by
  have h1 := hX.dimension_le hY fun E _ r _ => (hXY E r).1
  have h2 := hY.dimension_le hX fun E _ r _ => (hXY E r).2
  obtain rfl : d = e := by omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := hX.compact
    have := hX.connected
    have := hY.compact
    have := hY.connected
    have : Nontrivial X := nontrivial_of_chartedSpace one_pos
    have : Nontrivial Y := nontrivial_of_chartedSpace one_pos
    exact similar_of_dimension_one hX.shortestPaths hX.locallyExtendable hY.shortestPaths hY.locallyExtendable
  · exact similar_of_iff hd hX hY hXY

end PhysicalMemory
