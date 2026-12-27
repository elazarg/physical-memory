module

public import PhysicalMemory.Topology.Odd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Invariance of domain

A continuous injective map between manifolds of the same dimension is open. For a compact manifold and a connected one
it follows that the map is onto, which is how the geometry paper uses it.

For a ball in `ℝ^n` the proof extends the usual one for the sphere. Let `f` be injective on the ball, and let `y` be a
value close to `f 0` that `f` does not take. For a unit vector `u` the points `a u` and `-b u` with `a + b = 1` are at
distance one, so `f (a u) - f (-b u)` is not small. We move from `a = 1` to `a = 1 / 2` near the boundary of the ball,
where the difference is odd in `u`. Inside we use `f - y`. This gives a map without zeros that is odd on the boundary.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {n : ℕ}

theorem image_ball_mem_nhds {f : (Fin n → ℝ) → Fin n → ℝ} (hc : ContinuousOn f (closedBall 0 1))
    (hf : InjOn f (closedBall 0 1)) : f '' closedBall 0 1 ∈ 𝓝 (f 0) := by
  let B : Set (Fin n → ℝ) := closedBall 0 1
  have hB : IsCompact B := isCompact_closedBall _ _
  -- points at distance at least one have values that are not close
  let K : Set ((Fin n → ℝ) × (Fin n → ℝ)) := B ×ˢ B ∩ {p | 1 ≤ dist p.1 p.2}
  have hK : IsCompact K := (hB.prod hB).inter_right (isClosed_le continuous_const continuous_dist)
  obtain ⟨δ, hδ, hK⟩ := hK.exists_forall_le' (f := fun p => dist (f p.1) (f p.2)) (a := 0)
    (continuous_dist.comp_continuousOn (((hc.comp (t := B) (s := B ×ˢ B) continuousOn_fst fun p hp => hp.1).prodMk
      (hc.comp (t := B) (s := B ×ˢ B) continuousOn_snd fun p hp => hp.2)).mono inter_subset_left))
    fun p hp => dist_pos.2 fun h => by
        have h1 := hf hp.1.1 hp.1.2 h
        have h2 : (1 : ℝ) ≤ dist p.1 p.2 := hp.2
        rw [h1, dist_self] at h2; exact absurd h2 (by norm_num)
  refine mem_nhds_iff.2 ⟨δ, hδ, fun y hy => by_contra fun hyB => ?_⟩
  let m (x : Fin n → ℝ) : ℝ := max ‖x‖ (1 / 2)
  have hm : ∀ x, 1 / 2 ≤ m x := fun x => le_max_right _ _
  have hm0 : ∀ x, 0 < m x := fun x => by linarith [hm x]
  have hxm : ∀ x, ‖x‖ ≤ m x := fun x => le_max_left _ _
  let a (x : Fin n → ℝ) : ℝ := 1 / (2 * m x ^ 2)
  let b (x : Fin n → ℝ) : ℝ := (2 * m x - 1) / (2 * m x ^ 2)
  have hmc : Continuous m := continuous_norm.max continuous_const
  have hac : Continuous a := continuous_const.div (by fun_prop) fun x => by have := hm0 x; positivity
  have hbc : Continuous b := (by fun_prop : Continuous fun x => 2 * m x - 1).div (by fun_prop) fun x => by
    have := hm0 x; positivity
  have ha0 : ∀ x, 0 ≤ a x := fun x => by have := hm0 x; positivity
  have hb0 : ∀ x, 0 ≤ b x := fun x => div_nonneg (by linarith [hm x]) (by positivity)
  have hab : ∀ x, (a x + b x) * m x = 1 := fun x => by have := (hm0 x).ne'; simp only [a, b]; field_simp; ring
  have hsum : ∀ x, a x * ‖x‖ + b x * ‖x‖ ≤ 1 := fun x => by
    rw [← add_mul, ← hab x]; exact mul_le_mul_of_nonneg_left (hxm x) (add_nonneg (ha0 x) (hb0 x))
  have haB : ∀ x, a x • x ∈ B := fun x => mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg (ha0 x)]
    linarith [hsum x, mul_nonneg (hb0 x) (norm_nonneg x)])
  have hbB : ∀ x, -(b x • x) ∈ B := fun x => mem_closedBall_zero_iff.2 (by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (hb0 x)]
    linarith [hsum x, mul_nonneg (ha0 x) (norm_nonneg x)])
  let G (x : Fin n → ℝ) : Fin n → ℝ := f (a x • x) - f (-(b x • x)) - (2 - 2 * m x) • (y - f 0)
  obtain ⟨x, hx, h⟩ := exists_zero_of_odd_boundary (G := G) (by
    refine Continuous.continuousOn (((hc.comp_continuous (by fun_prop) haB).sub
      (hc.comp_continuous (by fun_prop) hbB)).sub ?_)
    exact (by fun_prop : Continuous fun x => 2 - 2 * m x).smul continuous_const) fun x hx => by
      have h1 : m x = 1 := by simp only [m, hx]; norm_num
      have h2 : m (-x) = 1 := by simp only [m, norm_neg, hx]; norm_num
      simp only [G, a, b, h1, h2, smul_neg, neg_neg]
      norm_num
  have h : f (a x • x) - f (-(b x • x)) = (2 - 2 * m x) • (y - f 0) := sub_eq_zero.1 h
  rcases le_or_gt ‖x‖ (1 / 2) with h1 | h1
  · have h2 : m x = 1 / 2 := max_eq_right h1
    have h3 : b x = 0 := by simp [b, h2]
    rw [h3, zero_smul, neg_zero, h2] at h
    norm_num at h
    exact hyB ⟨_, haB x, h⟩
  · have h2 : m x = ‖x‖ := max_eq_left h1.le
    have h3 : 1 ≤ dist (a x • x) (-(b x • x)) := by
      rw [dist_eq_norm, sub_neg_eq_add, ← add_smul, norm_smul, Real.norm_of_nonneg (add_nonneg (ha0 x) (hb0 x)), ← h2,
        hab]
    have h4 : δ ≤ dist (f (a x • x)) (f (-(b x • x))) := hK (_, _) ⟨⟨haB x, hbB x⟩, h3⟩
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by linarith), h2] at h4
    rw [mem_ball, dist_eq_norm] at hy
    nlinarith [norm_nonneg (y - f 0)]

/-- Invariance of domain, for the range of a map. -/
theorem range_mem_nhds (n : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] {f : X → Y}
    (hc : Continuous f) (hf : Function.Injective f) (x : X) : range f ∈ 𝓝 (f x) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let a := chartAt (EuclideanSpace ℝ (Fin n)) x
  let c := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  have hx : x ∈ a.source := mem_chart_source _ x
  have hfx : f x ∈ c.source := mem_chart_source _ (f x)
  let W := a.target ∩ a.symm ⁻¹' (f ⁻¹' c.source)
  have hW : IsOpen W := a.isOpen_inter_preimage_symm (c.open_source.preimage hc)
  obtain ⟨ρ, hρ, hW⟩ := isOpen_iff.1 hW (a x) ⟨a.map_source hx, by simpa [a.left_inv hx] using hfx⟩
  let s : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := e.symm
  let r := ρ / (‖s‖ + 1)
  have hr : 0 < r := by positivity
  let u (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := a x + s (r • v)
  have hu : ∀ v ∈ closedBall (0 : Fin n → ℝ) 1, u v ∈ W := fun v hv => hW (by
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    calc ‖s (r • v)‖ ≤ ‖s‖ * ‖r • v‖ := s.le_opNorm _
      _ ≤ ‖s‖ * r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le hv) (norm_nonneg _)
      _ < (‖s‖ + 1) * r := by nlinarith
      _ = ρ := mul_div_cancel₀ _ (by positivity))
  let g (v : Fin n → ℝ) : Fin n → ℝ := e (c (f (a.symm (u v))))
  have hg : g '' closedBall 0 1 ∈ 𝓝 (g 0) := by
    refine image_ball_mem_nhds ?_ ?_
    · refine e.continuous.comp_continuousOn (c.continuousOn.comp (hc.comp_continuousOn (a.continuousOn_symm.comp
        (by fun_prop) fun v hv => (hu v hv).1)) fun v hv => (hu v hv).2)
    · intro v hv w hw h
      have h1 := a.symm.injOn (hu v hv).1 (hu w hw).1 (hf (c.injOn (hu v hv).2 (hu w hw).2 (e.injective h)))
      have h2 : r • v = r • w := e.symm.injective (add_left_cancel h1)
      exact smul_right_injective _ hr.ne' h2
  have h0 : g 0 = e (c (f x)) := by simp [g, u, a.left_inv hx]
  rw [h0] at hg
  filter_upwards [c.open_source.mem_nhds hfx,
    (e.continuous.continuousAt.comp (c.continuousAt hfx)).preimage_mem_nhds hg] with y hy h
  obtain ⟨v, hv, h⟩ := h
  exact ⟨_, c.injOn (hu v hv).2 hy (e.injective h)⟩

/-- A continuous injective map from a compact manifold to a connected manifold of the same dimension is onto. -/
theorem surjective_of_injective (n : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [CompactSpace X]
    [Nonempty X] [T2Space Y] [PreconnectedSpace Y] {f : X → Y} (hc : Continuous f) (hf : Function.Injective f) :
    Function.Surjective f :=
  range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hc).isClosed, isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, rfl⟩; exact range_mem_nhds n hc hf x)⟩ (range_nonempty f))

end PhysicalMemory
