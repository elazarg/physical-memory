module

public import PhysicalMemory.CBBArm

/-!
# Joining two hinges

Cut the arms from m to a, c and b at the same small distance. Since m
lies between a and c, the first two cut points have midpoint m. Local
comparison bounds the sum of squared distances from these cut points
to the third one. The two hinge inequalities then give the estimate
for the original points, retaining their individual error terms.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X]

theorem LocalCBBZero.join (hc : LocalCBBZero X) (hs : ShortestPaths X)
    {a m c b : X} {E F : ℝ} (hm : dist m a + dist m c = dist a c)
    (he : 0 ≤ E) (hf : 0 ≤ F) (ha : CBBHinge m a b E) (hc' : CBBHinge m c b F) :
    dist m c * (dist a b ^ 2 - E) + dist m a * (dist c b ^ 2 - F) ≤
      (dist m a + dist m c) * (dist m b ^ 2 + dist m a * dist m c) := by
  have hE := mul_nonneg (show 0 ≤ dist m c from dist_nonneg) he
  have hF := mul_nonneg (show 0 ≤ dist m a from dist_nonneg) hf
  by_cases h₁ : m = a
  · subst a
    rw [dist_self]
    linarith only [hE]
  by_cases h₂ : m = c
  · subst c
    rw [dist_self]
    linarith only [hF]
  by_cases h₃ : m = b
  · subst b
    rw [dist_self, dist_comm a m, dist_comm c m]
    linarith only [hE,hF]
  obtain ⟨r,hr,hlocal⟩ := hc m
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Ioo 0 (min r (min (dist m a) (min (dist m c) (dist m b)))) :=
    Ioo_mem_nhdsGT (lt_min hr (lt_min (dist_pos.mpr h₁)
      (lt_min (dist_pos.mpr h₂) (dist_pos.mpr h₃))))
  obtain ⟨α, hα⟩ : ∃ α, SegmentFrom m a α := hs m a
  obtain ⟨β, hβ⟩ : ∃ β, SegmentFrom m b β := hs m b
  obtain ⟨γ, hγ⟩ : ∃ γ, SegmentFrom m c γ := hs m c
  have ha' := ha (dist_pos.mpr h₁) (dist_pos.mpr h₃) α β hα hβ
  have hc'' := hc' (dist_pos.mpr h₂) (dist_pos.mpr h₃) γ β hγ hβ
  obtain ⟨t,⟨ht,hbound⟩,h₄,h₅⟩ := (small.and (ha'.and hc'')).exists
  simp only [lt_min_iff] at hbound
  obtain ⟨htr,hta,htc,htb⟩ := hbound
  set x := α t
  set z := γ t
  set y := β t
  have hx : Arm m a t x := hα.arm ⟨ht.le,hta.le⟩
  have hz : Arm m c t z := hγ.arm ⟨ht.le,htc.le⟩
  have hy : Arm m b t y := hβ.arm ⟨ht.le,htb.le⟩
  have hxz : dist x z = 2*t := by
    linarith only [dist_triangle_left x z m, hx.1,hz.1,hm,hx.2,hz.2,
      dist_triangle a x c,dist_comm a x,dist_triangle x z c]
  have mid : Divides x z (1/2) m := by
    rw [Divides,dist_comm x m,hx.1,hz.1,hxz]
    constructor <;> ring
  have cmp := hlocal x (mem_ball'.mpr (hx.1.trans_lt htr))
    z (mem_ball'.mpr (hz.1.trans_lt htr)) y (mem_ball'.mpr (hy.1.trans_lt htr))
    (1/2) (by norm_num) m mid
  rw [hxz,hy.1] at cmp
  have sum : dist x y^2 + dist z y^2 ≤ 4*t^2 := by linarith only [cmp]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  linarith only [mul_le_mul_of_nonneg_left h₄ (dist_pos.mpr h₂).le,
    mul_le_mul_of_nonneg_left h₅ (dist_pos.mpr h₁).le,
    mul_le_mul_of_nonneg_left sum (show 0 ≤ dist m a * dist m c * dist m b by positivity)]

end PhysicalMemory
