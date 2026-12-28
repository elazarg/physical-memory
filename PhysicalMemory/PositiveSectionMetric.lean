module

public import PhysicalMemory.PositiveSectionPath
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The metric along a pair of paths

Use the first path to set the slope in the normal disk expansion.
The transverse displacement of the second path, multiplied by the
first horizontal coordinate, is the determinant of the two points.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen.Path

open Filter Topology

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X}

/-- The determinant contributes a factor of ε⁸ to the squared distance correction. -/
theorem corrected {K : ℝ} {c : (ℝ × ℝ) × ℝ × ℝ → ℝ}
    (hc : ContinuousAt c 0) (hc0 : c 0 = -K/3)
    (hex : ∀ᶠ z in 𝓝 0, excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) =
      z.2.1^2*z.2.2^2*c z)
    (p q : Path) (hp : p.x ≠ 0) :
    ∃ f : ℝ → ℝ, ContinuousAt f 0 ∧ f 0 = -K/3 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      excess F (p.point K ε, q.point K ε) =
        ε^8 * (p.along K ε * q.height K ε - p.height K ε * q.along K ε)^2 * f ε := by
  let m (ε : ℝ) := ε^2 * p.height K ε / p.along K ε
  have ha : ContinuousAt (p.along K) 0 := by unfold along; fun_prop
  have ha0 : p.along K 0 ≠ 0 := by simpa [along] using hp
  have hm : ContinuousAt m 0 :=
    ContinuousAt.div (by unfold height; fun_prop) ha ha0
  let z (ε : ℝ) := ((m ε, ε * q.along K ε),
    ε * p.along K ε, ε^3 * q.height K ε - ε * q.along K ε * m ε)
  have hz0 : z 0 = 0 := by simp [z, m]
  have hz : ContinuousAt z 0 := by unfold z along height; fun_prop
  refine ⟨c ∘ z, ContinuousAt.comp (by rw [hz0]; exact hc) hz,
    by rw [Function.comp_apply, hz0, hc0], ?_⟩
  have ht : Tendsto z (𝓝 0) (𝓝 0) := by rw [← hz0]; exact hz.tendsto
  filter_upwards [((ht.eventually hex).and (ha.eventually_ne ha0)).filter_mono
    nhdsWithin_le_nhds] with ε h
  obtain ⟨he, hne⟩ := h
  have h₁ : ε * p.along K ε * m ε = ε^3 * p.height K ε := by
    unfold m
    rw [mul_assoc, mul_div_cancel₀ _ hne]
    ring
  have h₂ : (z ε).2.1 * (z ε).2.2 =
      ε^4 * (p.along K ε * q.height K ε - p.height K ε * q.along K ε) := by
    dsimp only [z]
    linear_combination -ε * q.along K ε * h₁
  change excess F ((ε * p.along K ε, ε * p.along K ε * m ε),
    (ε * q.along K ε, ε * q.along K ε * m ε + (ε^3 * q.height K ε - ε * q.along K ε * m ε))) =
      (z ε).2.1^2 * (z ε).2.2^2 * c (z ε) at he
  rw [h₁, add_sub_cancel, ← mul_pow, h₂, mul_pow, ← pow_mul] at he
  exact he

/-- Every path eventually stays within any prescribed radius of the centre. -/
theorem near (H : NormalDisk F) (p : Path) (K r : ℝ) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (F (p.point K ε)) (F 0) < r := by
  have hp : Tendsto (fun ε => (p.point K ε, (0 : PlaneCoord))) (𝓝[>] 0) (𝓝 0) :=
    (p.tends K).prodMk_nhds tendsto_const_nhds
  have hs : Continuous PlaneCoord.sq := by unfold PlaneCoord.sq; fun_prop
  have ht := (hs.tendsto' 0 0 (by simp [PlaneCoord.sq])).comp (p.tends K)
  filter_upwards [hp.eventually H.radial, ht.eventually_lt_const (pow_pos hr 2)] with ε hrad hlt
  have he : excess F (p.point K ε, 0) = 0 := hrad (by simp [PlaneCoord.det])
  simp [excess] at he
  apply (sq_lt_sq₀ dist_nonneg hr.le).mp
  rw [sub_eq_zero.mp he]
  exact hlt

end PhysicalMemory.Seventeen.Path
