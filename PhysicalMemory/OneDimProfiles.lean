module

public import PhysicalMemory.DistanceProfile
public import PhysicalMemory.Geometry.Circle

/-!
# Distance profiles in dimension one

The open part of an embedded segment is open in a one-dimensional
manifold. A path from outside that segment to a point on it must meet
one of its endpoints. On a shortest path this determines the distance.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]

/-- A connected set meeting a segment and its complement meets an endpoint. -/
private theorem meets_endpoint {γ : ℝ → X} {L : ℝ} (hγ : IsRay γ 0 L)
    {S : Set X} (hS : IsPreconnected S) {c : X} (hc : c ∉ γ '' Icc 0 L) (hcS : c ∈ S)
    {t : ℝ} (ht : t ∈ Icc 0 L) (htS : γ t ∈ S) : γ 0 ∈ S ∨ γ L ∈ S := by
  by_contra! hn
  have interior {u : ℝ} (hu : u ∈ Icc 0 L) (h : γ u ∈ S) : u ∈ Ioo 0 L :=
    ⟨hu.1.lt_of_ne (fun he => hn.1 (he.symm ▸ h)), hu.2.lt_of_ne (fun he => hn.2 (he ▸ h))⟩
  have hi : InjOn γ (Ioo 0 L) := by
    intro u hu v hv he
    have hd := hγ u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)
    rw [he, dist_self] at hd
    exact (sub_eq_zero.mp (abs_eq_zero.mp hd.symm)).symm
  have ho : IsOpen (γ '' Ioo 0 L) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact image_Ioo_mem_nhds hu (hγ.continuousOn.mono Ioo_subset_Icc_self) hi
  have sub : S ⊆ γ '' Ioo 0 L := by
    apply hS.subset_of_closure_inter_subset ho ⟨γ t, htS, t, interior ht htS, rfl⟩
    rintro y ⟨hy, hyS⟩
    obtain ⟨u, hu, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed hy
    exact ⟨u, interior hu hyS, rfl⟩
  exact hc (image_mono Ioo_subset_Icc_self (sub hcS))

/-- In a geodesic one-dimensional manifold, a point of the segment has
the lower profile and every point off the segment has the upper profile. -/
theorem twoProfiles_of_dimension_one (hs : ShortestPaths X) : TwoProfiles X := by
  intro γ L _ hγ c
  by_cases hc : c ∈ γ '' Icc 0 L
  · obtain ⟨u, hu, rfl⟩ := hc
    left
    intro t ht
    rw [hγ _ hu _ ht, dist_comm _ (γ 0), (hγ.ends hu).1, (hγ.ends hu).2]
    rcases le_total u t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (by linarith)]; ring
  right
  intro t ht
  obtain ⟨h₀, h₁⟩ := hγ.ends ht
  rw [dist_comm] at h₁
  apply le_antisymm
  · apply le_min
    · simpa only [h₀] using dist_triangle c (γ 0) (γ t)
    · simpa only [h₁] using dist_triangle c (γ L) (γ t)
  obtain ⟨α, ha, hb, hα⟩ := hs c (γ t)
  change IsRay α 0 (dist c (γ t)) at hα
  let S := α '' Icc 0 (dist c (γ t))
  have hS : IsPreconnected S := isPreconnected_Icc.image α hα.continuousOn
  have hcS : c ∈ S := ⟨0, ⟨le_rfl, dist_nonneg⟩, ha⟩
  have htS : γ t ∈ S := ⟨_, ⟨dist_nonneg, le_rfl⟩, hb⟩
  have cost {x : X} (hx : x ∈ S) : dist c x + dist x (γ t) = dist c (γ t) := by
    obtain ⟨s, h, rfl⟩ := hx
    obtain ⟨hcs, hst⟩ := hα.ends h
    rw [ha] at hcs
    rw [hb] at hst
    linarith
  rcases meets_endpoint hγ hS hc hcS ht htS with h | h
  · exact (min_le_left _ _).trans_eq (by simpa only [h₀] using cost h)
  · exact (min_le_right _ _).trans_eq (by simpa only [h₁] using cost h)

end PhysicalMemory
