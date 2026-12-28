module

public import PhysicalMemory.LocalCBB
public import PhysicalMemory.GeodesicSegment

/-!
# Shortening the arms of a hinge

Compare two shortest paths from o by sampling them at the same small
distance t. In a Euclidean triangle with sides r, s and d, the squared
distance between the samples is t² (d² - (r-s)²) / (r s). We allow an
additive error E in d² for the induction that extends local comparison.
No angle or choice of shortest path is needed.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

variable {X : Type} [MetricSpace X] {o a b x y : X} {t E : ℝ}

def Arm (o a : X) (t : ℝ) (x : X) : Prop :=
  dist o x = t ∧ dist x a = dist o a - t

/-- Keep the initial direction fixed when shortening a side of a hinge. -/
def SegmentFrom (o a : X) (γ : ℝ → X) : Prop :=
  γ 0 = o ∧ γ (dist o a) = a ∧ IsRay γ 0 (dist o a)

theorem SegmentFrom.arm {γ : ℝ → X} (h : SegmentFrom o a γ)
    (ht : t ∈ Icc 0 (dist o a)) : Arm o a t (γ t) := by
  simpa only [Arm, h.1, h.2.1] using h.2.2.ends ht

theorem SegmentFrom.cut {γ : ℝ → X} (h : SegmentFrom o a γ)
    (ht : t ∈ Icc 0 (dist o a)) : SegmentFrom o (γ t) γ := by
  rw [SegmentFrom, (h.arm ht).1]
  exact ⟨h.1, rfl, h.2.2.mono le_rfl ht.2⟩

def CBBHinge (o a b : X) (E : ℝ) : Prop :=
  0 < dist o a → 0 < dist o b → ∀ γ δ, SegmentFrom o a γ → SegmentFrom o b δ →
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t^2 * (dist a b ^ 2 - (dist o a - dist o b)^2 - E) ≤ dist o a * dist o b * dist (γ t) (δ t) ^ 2

theorem Arm.le (h : Arm o a t x) : t ≤ dist o a :=
  sub_nonneg.mp (h.2 ▸ dist_nonneg (x := x) (y := a))

theorem Arm.divides (h : Arm o a t x) (ht : 0 < t) :
    t / dist o a ∈ Icc (0:ℝ) 1 ∧ Divides o a (t / dist o a) x := by
  have ha := ht.trans_le h.le
  refine ⟨⟨div_nonneg ht.le ha.le, (div_le_one ha).mpr h.le⟩, ?_⟩
  rw [Divides, h.1, h.2, sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
  exact ⟨rfl,rfl⟩

theorem CBBHinge.symm (h : CBBHinge o a b E) : CBBHinge o b a E := by
  intro hb ha δ γ hδ hγ
  filter_upwards [h ha hb γ δ hγ hδ] with t ht
  rw [dist_comm b a, sub_sq_comm, mul_comm (dist o b) (dist o a), dist_comm (δ t) (γ t)]
  exact ht

theorem CBBHinge.mono {F : ℝ} (h : CBBHinge o a b E) (he : E ≤ F) : CBBHinge o a b F := by
  intro ha hb γ δ hγ hδ
  filter_upwards [h ha hb γ δ hγ hδ] with t ht
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (sq_nonneg _)) ht

end PhysicalMemory
