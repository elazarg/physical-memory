module

public import PhysicalMemory.Geometry.Rays
public import PhysicalMemory.Geometry.Cut

/-!
# Shortest paths with a prescribed intermediate point
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {X : Type} [MetricSpace X]

/-- Compare distances to the two ends of a segment. -/
theorem IsRay.ends {γ : ℝ → X} {L t : ℝ} (hγ : IsRay γ 0 L) (ht : t ∈ Icc 0 L) :
    dist (γ 0) (γ t) = t ∧ dist (γ t) (γ L) = L-t := by
  have hL := ht.1.trans ht.2
  rw [hγ 0 (left_mem_Icc.mpr hL) t ht, hγ t ht L (right_mem_Icc.mpr hL),
    sub_zero, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl, rfl⟩

theorem ShortestPaths.ray_through (hs : ShortestPaths X) {p q z : X}
    (hz : dist p z + dist z q = dist p q) :
    ∃ α : ℝ → X, α 0 = p ∧ α (dist p q) = q ∧ α (dist p z) = z ∧ IsRay α 0 (dist p q) := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := hs p z
  obtain ⟨α, hp, hq, he, hα⟩ := hs.exists_extension hz.symm h₀ h₁ hγ
  exact ⟨α, hp, hq, (he ⟨dist_nonneg, le_rfl⟩).trans h₁, hα⟩

theorem ShortestPaths.ray_dividing (hs : ShortestPaths X) {p q m : X} {t : ℝ}
    (hm : Divides p q t m) :
    ∃ γ : ℝ → X, γ 0 = p ∧ γ (dist p q) = q ∧ γ (t * dist p q) = m ∧ IsRay γ 0 (dist p q) := by
  rw [← hm.1]
  exact hs.ray_through hm.add_eq

theorem IsRay.reverse {G : ℝ → X} {a : ℝ} (hG : IsRay G 0 a) : IsRay (fun t => G (a - t)) 0 a := fun s hs t ht => by
  rw [hG _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_sub_comm]
  congr 1; ring

/-- The two shortest paths. -/
theorem TwoPaths.exists_rays (hS : ShortestPaths X) {x w : X} (h : TwoPaths x w) : ∃ G G' : ℝ → X,
    IsRay G 0 (dist x w) ∧ IsRay G' 0 (dist x w) ∧ G 0 = x ∧ G' 0 = x ∧ G (dist x w) = w ∧ G' (dist x w) = w ∧
      ∃ c ∈ Icc 0 (dist x w), G c ≠ G' c := by
  obtain ⟨z, z', hne, h1, h2, h3⟩ := h
  obtain ⟨G, a2, a3, a4, a1⟩ := hS.ray_through h2
  obtain ⟨G', b2, b3, b4, b1⟩ := hS.ray_through h3
  refine ⟨G, G', a1, b1, a2, b2, a3, b3, dist x z, ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := w)]⟩, ?_⟩
  rw [a4, h1, b4]
  exact hne

end PhysicalMemory
