module

public import PhysicalMemory.NormalDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A rational bend in the tangent plane

Use the rational parametrization of the unit circle with parameters
zero, t²/2 and t²/4, reversing the last direction. The radii are
those of `notes/BEND.md`, with x = t⁴. The identities below exhibit
the cancellations in the squared side lengths.
-/

@[expose] public section

namespace PhysicalMemory.Bend.Sites

open Filter Topology

noncomputable def b (t : ℝ) : ℝ := (4-2*t^4/3)*t
noncomputable def c (t : ℝ) : ℝ := (2-t^4/6)*t

noncomputable def A (t : ℝ) : PlaneCoord := (t,0)
noncomputable def B (t : ℝ) : PlaneCoord :=
  (b t * (4-t^4)/(4+t^4), b t * (4*t^2)/(4+t^4))
noncomputable def C (t : ℝ) : PlaneCoord :=
  (-c t * (16-t^4)/(16+t^4), -c t * (8*t^2)/(16+t^4))

theorem tendsto_A : Tendsto A (𝓝 0) (𝓝 0) := by
  simpa [A] using! (show ContinuousAt A 0 by unfold A; fun_prop).tendsto

theorem tendsto_B : Tendsto B (𝓝 0) (𝓝 0) := by
  simpa [B,b] using! (show ContinuousAt B 0 by unfold B b; fun_prop (disch := norm_num)).tendsto

theorem tendsto_C : Tendsto C (𝓝 0) (𝓝 0) := by
  simpa [C,c] using! (show ContinuousAt C 0 by unfold C c; fun_prop (disch := norm_num)).tendsto

theorem sq_A (t : ℝ) : (A t).sq = t^2 := by simp [PlaneCoord.sq, A]

theorem sq_B (t : ℝ) : (B t).sq = (b t)^2 := by
  simp only [B,PlaneCoord.sq]
  field_simp
  ring

theorem sq_C (t : ℝ) : (C t).sq = (c t)^2 := by
  simp only [C,PlaneCoord.sq]
  field_simp
  ring

noncomputable def slope (t : ℝ) : ℝ := 4*t^2/(4-t^4)

theorem tendsto_slope : Tendsto slope (𝓝 0) (𝓝 0) := by
  simpa [slope] using (show ContinuousAt slope 0 by unfold slope; fun_prop (disch := norm_num)).tendsto

theorem slope_B : ∀ᶠ t in 𝓝[>] 0, (B t).2 = (B t).1 * slope t := by
  have h : Tendsto (fun t : ℝ => t^4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (tendsto_id (x := (𝓝 (0:ℝ))))).pow 4
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 4 by norm_num)] with t ht
  have : 0 < 4-t^4 := by linarith
  simp only [B,slope]
  field_simp

theorem det_AB (t : ℝ) :
    PlaneCoord.det (A t) (B t) = t^4 * (-8*(t^4-6)/(3*(t^4+4))) := by
  simp only [PlaneCoord.det, A, B, b]
  field_simp
  ring

theorem det_BC (t : ℝ) :
    PlaneCoord.det (B t) (C t) =
      t^4 * (4*(t^4-12)*(t^4-6)*(t^4+8)/(9*(t^4+4)*(t^4+16))) := by
  simp only [PlaneCoord.det, B, C, b, c]
  field_simp
  ring

theorem det_AC (t : ℝ) :
    PlaneCoord.det (A t) (C t) = t^4 * (4*(t^4-12)/(3*(t^4+16))) := by
  simp only [PlaneCoord.det, A, C, c]
  field_simp
  ring

theorem error_AB (t : ℝ) :
    (A t - B t).sq - (3*t)^2 = t^10 * (4*(t^4-11)/(9*(t^4+4))) := by
  simp only [PlaneCoord.sq, A, B, b, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

theorem error_BC (t : ℝ) :
    (B t - C t).sq - (3*b t/2)^2 =
      t^10 * (-(11*t^8+212*t^4-1888)/(36*(t^4+4)*(t^4+16))) := by
  simp only [PlaneCoord.sq, B, C, b, c, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

theorem error_AC (t : ℝ) :
    (A t - C t).sq - (3*c t/2)^2 = t^10 * (-(5*t^4-88)/(144*(t^4+16))) := by
  simp only [PlaneCoord.sq, A, C, c, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

end PhysicalMemory.Bend.Sites
