module

public import PhysicalMemory.NormalStationary
public import PhysicalMemory.DoubleFactor

/-!
# A distance expansion uniform up to a straight hinge

Write the first endpoint as (r,rm) and the second as (t,tm+h).
The error in the flat squared distance and its first derivatives
vanish along both r = 0 and h = 0. Taylor division by those two
squares therefore leaves a continuous function. The removed factor
is the squared area of the parallelogram, even for very small angles.
-/

@[expose] public section

namespace PhysicalMemory.NormalDisk

open Filter Topology

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X}

private noncomputable def ends (z : (ℝ × ℝ) × ℝ × ℝ) : PlaneCoord × PlaneCoord :=
  ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2))

private theorem near (H : NormalDisk F) : ∀ᶠ p in 𝓝 (0 : PlaneCoord × PlaneCoord),
    PlaneCoord.det p.1 p.2 = 0 → excess F p = 0 ∧ HasFDerivAt (𝕜 := ℝ) (excess F) 0 p := by
  filter_upwards [H.radial, H.stationary, H.smooth.eventually (by simp)] with p h d hd hp
  exact ⟨h hp, (d hp) ▸ (hd.differentiableAt (by norm_num)).hasFDerivAt⟩

theorem factor (H : NormalDisk F) :
    ∃ c : (ℝ × ℝ) × ℝ × ℝ → ℝ, ContinuousAt c 0 ∧ ∀ᶠ z in 𝓝 0,
      excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) = z.2.1^2*z.2.2^2*c z := by
  have hz : ends 0 = 0 := by simp [ends]
  have hd : ContDiffAt ℝ 4 (excess F) (ends 0) := by rw [hz]; exact H.smooth
  have hf : ContDiffAt ℝ 4 (excess F ∘ ends) 0 := hd.comp _ (by unfold ends; fun_prop)
  apply double_factor _ hf
  · have ht : Tendsto (fun x : (ℝ × ℝ) × ℝ => ends (x.1,0,x.2)) (𝓝 0) (𝓝 0) := by
      simpa [ends] using! (show Continuous (fun x : (ℝ × ℝ) × ℝ => ends (x.1,0,x.2)) from
        by unfold ends; fun_prop).tendsto 0
    filter_upwards [ht.eventually H.near] with x h
    obtain ⟨he,hd'⟩ := h (by simp [ends, PlaneCoord.det])
    have dd : DifferentiableAt ℝ (fun r => ends (x.1,r,x.2)) 0 := by unfold ends; fun_prop
    exact ⟨he, (hd'.comp_hasDerivAt 0 dd.hasDerivAt).congr_deriv (by simp)⟩
  · have ht : Tendsto (fun x : (ℝ × ℝ) × ℝ => ends (x.1,x.2,0)) (𝓝 0) (𝓝 0) := by
      simpa [ends] using! (show Continuous (fun x : (ℝ × ℝ) × ℝ => ends (x.1,x.2,0)) from
        by unfold ends; fun_prop).tendsto 0
    filter_upwards [ht.eventually H.near] with x h
    obtain ⟨he,hd'⟩ := h (by simp [ends, PlaneCoord.det]; ring)
    have dd : DifferentiableAt ℝ (fun r => ends (x.1,x.2,r)) 0 := by unfold ends; fun_prop
    exact ⟨he, (hd'.comp_hasDerivAt 0 dd.hasDerivAt).congr_deriv (by simp)⟩

private theorem coefficient {c : (ℝ × ℝ) × ℝ × ℝ → ℝ} (hc : ContinuousAt c 0)
    (he : ∀ᶠ z in 𝓝 0,
      excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) = z.2.1^2*z.2.2^2*c z) :
    Tendsto (fun t : ℝ => excess F ((t,0),(0,t)) / t^4) (𝓝[>] 0) (𝓝 (c 0)) := by
  let a : ℝ → (ℝ × ℝ) × ℝ × ℝ := fun t => ((0,0),t,t)
  have ha : Tendsto a (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous a from by unfold a; fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hc.tendsto.comp ha).congr' ?_
  filter_upwards [ha.eventually he, self_mem_nhdsWithin] with t ht hp
  simp [a] at ht ⊢
  have h : t ≠ 0 := ne_of_gt hp
  rw [ht]
  field_simp

theorem exists_section (H : NormalDisk F) : ∃ K, Section F K := by
  obtain ⟨c,hc,he⟩ := H.factor
  refine ⟨-3 * c 0, ?_⟩
  unfold Section
  rw [show -(-3 * c 0) / 3 = c 0 by ring]
  exact coefficient hc he

theorem expand (H : NormalDisk F) {K : ℝ} (hK : Section F K) :
    ∃ c : (ℝ × ℝ) × ℝ × ℝ → ℝ, ContinuousAt c 0 ∧ c 0 = -K/3 ∧ ∀ᶠ z in 𝓝 0,
      excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) = z.2.1^2*z.2.2^2*c z := by
  obtain ⟨c,hc,he⟩ := H.factor
  exact ⟨c,hc,tendsto_nhds_unique (coefficient hc he) hK,he⟩

end PhysicalMemory.NormalDisk
