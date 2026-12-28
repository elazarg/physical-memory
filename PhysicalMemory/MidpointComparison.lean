module

public import PhysicalMemory.Quadrilateral
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Monotone

/-!
# From midpoint comparison to CAT(0) comparison

For fixed endpoints, the squared-distance inequality determines the
distance between any two comparison points. Completeness then makes
the set of admissible parameters closed. It contains both endpoints
and is closed under taking midpoints, so it contains the whole interval.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

variable {X : Type} [MetricSpace X]

private def AtParameter (a c : X) (t : ℝ) (m : X) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ ∀ u : X, dist m u ^ 2 ≤
    (1-t) * dist a u ^ 2 + t * dist c u ^ 2 - t*(1-t) * dist a c ^ 2

variable {a c x y : X} {s t : ℝ}

/-- The two endpoint estimates exhaust the length of the segment. -/
private theorem AtParameter.endpoints (hx : AtParameter a c s x) :
    dist x a = s * dist a c ∧ dist x c = (1-s) * dist a c := by
  obtain ⟨hs, hs', h⟩ := hx
  have ha : dist x a ≤ s * dist a c := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    have h₁ := h a
    rw [dist_self, dist_comm c a] at h₁
    linarith only [h₁]
  have hc : dist x c ≤ (1-s) * dist a c := by
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr hs') dist_nonneg)).mp
    have h₂ := h c
    rw [dist_self] at h₂
    linarith only [h₂]
  have h₃ := dist_triangle a x c
  rw [dist_comm a x] at h₃
  constructor <;> linarith

/-- Applying the comparison for x with third vertex y gives the upper
bound. The reverse triangle inequality gives the matching lower bound. -/
private theorem AtParameter.distance (hx : AtParameter a c s x) (hy : AtParameter a c t y) :
    dist x y = dist s t * dist a c := by
  apply le_antisymm
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)).mp
    have hu := hx.2.2 y
    rw [dist_comm a y, dist_comm c y, hy.endpoints.1, hy.endpoints.2] at hu
    rw [Real.dist_eq, mul_pow, sq_abs]
    linarith only [hu]
  · have hu := abs_dist_sub_le x y a
    rw [hx.endpoints.1, hy.endpoints.1, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg] at hu
    rwa [Real.dist_eq]

private theorem parameters_closed [CompleteSpace X] (a c : X) :
    IsClosed {s : ℝ | ∃ x, AtParameter a c s x} := by
  refine IsSeqClosed.isClosed fun f t hf ht => ?_
  change ∀ i, ∃ x, AtParameter a c (f i) x at hf
  choose p hp using hf
  have hC : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [fun i j => (hp i).distance (hp j)]
    simpa only [zero_mul] using
      (cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq).mul_const (dist a c)
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨m, ge_of_tendsto' ht (fun i => (hp i).1),
    le_of_tendsto' ht (fun i => (hp i).2.1), fun u => ?_⟩
  exact le_of_tendsto_of_tendsto' ((hm.dist tendsto_const_nhds).pow 2)
    ((((ht.const_sub 1).mul_const _).add (ht.mul_const _)).sub
      ((ht.mul (ht.const_sub 1)).mul_const _)) (fun i => (hp i).2.2 u)

/-- The nearest members on either side of t cannot leave a gap
because their midpoint would belong to it. -/
private theorem mem_of_midpoints {S : Set ℝ} (hc : IsClosed S) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S)
    (hm : ∀ p ∈ S, ∀ q ∈ S, (p+q)/2 ∈ S) (ht : 0 ≤ t) (ht' : t ≤ 1) : t ∈ S := by
  obtain ⟨p, ⟨hp, hpt⟩, hp'⟩ : ∃ p, IsGreatest (S ∩ Iic t) p :=
    ⟨_, (hc.inter isClosed_Iic).isGreatest_csSup ⟨0, h₀, ht⟩ ⟨t, fun _ h => h.2⟩⟩
  obtain ⟨q, ⟨hq, htq⟩, hq'⟩ : ∃ q, IsLeast (S ∩ Ici t) q :=
    ⟨_, (hc.inter isClosed_Ici).isLeast_csInf ⟨1, h₁, ht'⟩ ⟨t, fun _ h => h.2⟩⟩
  change p ≤ t at hpt
  change t ≤ q at htq
  have he : t = p := by
    rcases le_total ((p+q)/2) t with h | h
    · linarith [hp' (show (p+q)/2 ∈ S ∩ Iic t from ⟨hm p hp q hq, h⟩)]
    · linarith [hq' (show (p+q)/2 ∈ S ∩ Ici t from ⟨hm p hp q hq, h⟩)]
  exact he.symm ▸ hp

/-- In a complete metric space the midpoint inequality for every pair
of endpoints implies the same comparison along the entire segment. -/
theorem catZeroComparison_of_midpoint [CompleteSpace X]
    (h : ∀ a c : X, ∃ m : X, ∀ u : X,
      dist m u ^ 2 ≤ (dist a u ^ 2 + dist c u ^ 2)/2 - dist a c ^ 2/4) :
    CATZeroComparison X := by
  intro a c t ht ht'
  suffices t ∈ {s : ℝ | ∃ x, AtParameter a c s x} by
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm.2.2⟩
  apply mem_of_midpoints (parameters_closed a c) _ _ _ ht ht'
  · exact ⟨a, by simp [AtParameter]⟩
  · exact ⟨c, by simp [AtParameter]⟩
  · rintro s ⟨x, hx⟩ r ⟨y, hy⟩
    obtain ⟨m, hm⟩ := h x y
    refine ⟨m, by linarith [hx.1, hy.1], by linarith [hx.2.1, hy.2.1], fun u => ?_⟩
    have hu := hm u
    rw [hx.distance hy, Real.dist_eq, mul_pow, sq_abs] at hu
    linarith only [hu, hx.2.2 u, hy.2.2 u]

end PhysicalMemory
