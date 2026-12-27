module

public import PhysicalMemory.Geometry.Dimension
public import PhysicalMemory.Geometry.Paths
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The conditions on spaces hold in flat space

Checks of the definitions that stand for the Riemannian metric. Shortest paths of a strictly convex normed space do not
branch and are determined by their ends, and the space is `Wide` if its dimension is at least two. The Euclidean space
`ℝ^d` satisfies `FlatAt d`.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

theorem nonBranching_of_strictConvexSpace : NonBranching V := by
  intro x y z z' hxy h h'
  have key : ∀ {z}, dist x z = dist x y + dist y z → SameRay ℝ (y - x) (z - y) := fun {z} h => by
    rw [sameRay_iff_norm_add, sub_add_sub_cancel', ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm z x, h,
      dist_comm y x, dist_comm z y]
  have h1 : SameRay ℝ (z - y) (z' - y) := (key h).symm.trans (key h') fun h0 => absurd (sub_eq_zero.1 h0).symm hxy
  rw [dist_comm y z, dist_comm y z', dist_eq_norm, dist_eq_norm, dist_eq_norm, ← SameRay.norm_sub h1,
    sub_sub_sub_cancel_right]

theorem shortestPaths_of_normedSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] : ShortestPaths V := by
  intro x y
  rcases eq_or_ne x y with rfl | h
  · refine ⟨fun _ => x, rfl, rfl, fun s hs t ht => ?_⟩
    rw [dist_self, Icc_self] at hs ht
    rw [mem_singleton_iff.1 hs, mem_singleton_iff.1 ht]; simp
  · have h0 : dist x y ≠ 0 := dist_ne_zero.2 h
    refine ⟨fun s => x + (s / dist x y) • (y - x), by simp, by simp [h0], fun s _ t _ => ?_⟩
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm y x, dist_comm y x, ← sub_div, norm_div,
      Real.norm_of_nonneg dist_nonneg, div_mul_cancel₀ _ h0, Real.norm_eq_abs, abs_sub_comm]

/-- Every sphere has points in three directions if there are two independent ones. -/
theorem threePoints_of_linearIndependent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : V}
    (huv : LinearIndependent ℝ ![u, v]) : ThreePoints V := by
  intro x ρ hρ
  have hpair : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := LinearIndependent.pair_iff.1 huv
  have hu : 0 < ‖u‖ := norm_pos_iff.2 (huv.ne_zero 0)
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (huv.ne_zero 1)
  let ε := ρ / 2
  have hε : 0 < ε := by positivity
  let a := ε / ‖u‖
  let b := ε / ‖v‖
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have na : ‖a • u‖ = ε := by rw [norm_smul, Real.norm_of_nonneg ha.le, div_mul_cancel₀ _ hu.ne']
  have nb : ‖b • v‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hb.le, div_mul_cancel₀ _ hv.ne']
  refine ⟨ε, hε, half_lt_self hρ, x + a • u, x + b • v, x + -(a • u), fun h => ?_, fun h => ?_, fun h => ?_,
    by rw [dist_self_add_right, na], by rw [dist_self_add_right, nb], by rw [dist_self_add_right, norm_neg, na]⟩
  · refine ha.ne' (hpair a (-b) ?_).1
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]; exact add_left_cancel h
  · have h1 := (hpair (2 * a) 0 (by
      have := add_left_cancel h
      rw [zero_smul, add_zero, mul_smul, two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _)).1
    linarith
  · refine hb.ne' (hpair a b ?_).2
    rw [add_left_cancel h, add_neg_cancel]

theorem wide_of_strictConvexSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]
    {u v : V} (huv : LinearIndependent ℝ ![u, v]) : Wide V :=
  wide_of_nonBranching shortestPaths_of_normedSpace nonBranching_of_strictConvexSpace
    (threePoints_of_linearIndependent huv)

theorem wide_euclidean {d : ℕ} (hd : 2 ≤ d) : Wide (EuclideanSpace ℝ (Fin d)) :=
  wide_of_nonBranching shortestPaths_of_normedSpace nonBranching_of_strictConvexSpace (threePoints_of_chartedSpace hd)

theorem locallyUniquePaths_of_strictConvexSpace {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] : LocallyUniquePaths V := by
  refine fun q => ⟨1, one_pos, fun x _ y _ z z' h h' hzz' => ?_⟩
  have key : ∀ {z}, dist x z + dist z y = dist x y → SameRay ℝ (z - x) (y - z) := fun {z} h => by
    rw [sameRay_iff_norm_add, sub_add_sub_cancel', ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm y x, ← h,
      dist_comm z x, dist_comm y z]
  -- both points divide the segment in the same ratio
  have h1 : ∀ {z}, dist x z + dist z y = dist x y → dist x y • (z - x) = dist x z • (y - x) := fun {z} h => by
    have h2 := (key h).norm_smul_eq
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z x, dist_comm y z] at h2
    rw [← h, add_smul, ← h2, ← smul_add, sub_add_sub_cancel']
  rcases eq_or_ne x y with rfl | hxy
  · rw [dist_self] at h h'
    have h2 : dist x z = 0 := by linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := x)]
    exact (dist_eq_zero.1 h2).symm.trans (dist_eq_zero.1 (hzz' ▸ h2))
  · have h2 := (h1 h).trans (hzz' ▸ (h1 h').symm)
    exact sub_left_injective (smul_right_injective V (dist_ne_zero.2 hxy) h2)

theorem flatAt_euclidean (d : ℕ) (p : EuclideanSpace ℝ (Fin d)) : FlatAt d p := by
  intro S hS δ hδ ρ hρ
  obtain ⟨C, hC⟩ := (hS.image norm).bddAbove
  have hC : ∀ u ∈ S, ‖u‖ ≤ C := fun u hu => hC (mem_image_of_mem _ hu)
  have hC1 : (0 : ℝ) < |C| + 1 := by positivity
  refine ⟨ρ / (|C| + 1) / 2, by positivity, ?_, fun u => p + (ρ / (|C| + 1) / 2) • u, fun u hu => ?_, fun u _ v _ => ?_⟩
  · have := div_le_self hρ.le (by linarith [abs_nonneg C] : 1 ≤ |C| + 1)
    linarith
  · rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ρ / (|C| + 1) / 2 * ‖u‖ ≤ ρ / (|C| + 1) / 2 * (|C| + 1) := by
          gcongr; linarith [hC u hu, le_abs_self C]
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  · rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity), sub_self, abs_zero]; positivity

end PhysicalMemory
