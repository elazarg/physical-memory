module

public import PhysicalMemory.CBBArm
import Mathlib.Tactic.FieldSimp

/-!
# Local hinge comparison

Shorten two arms from the same vertex to the same small length.
The two fractions of the original lengths may differ. Clearing the
denominator after each comparison makes the intermediate squared
distance cancel.
-/

@[expose] public section

namespace PhysicalMemory

open Metric Set Filter Topology

variable {X : Type} [MetricSpace X] {U : Set X}

private theorem CBBOn.shorten (hc : CBBOn U) {o a b x : X}
    (ho : o ∈ U) (ha : a ∈ U) (hb : b ∈ U) {t : ℝ} (ht : 0 < t) (hx : Arm o a t x) :
    (dist o a - t) * dist o b ^ 2 + t * dist a b ^ 2 - t * (dist o a - t) * dist o a ≤
      dist o a * dist x b ^ 2 := by
  obtain ⟨hs, hd⟩ := hx.divides ht
  have h := hc o ho a ha b hb _ hs x hd
  have hpos := ht.trans_le hx.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hpos.le)
  field_simp

theorem CBBOn.hinge (hc : CBBOn U) {o a b : X}
    (ho : o ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hu : IsOpen U) : CBBHinge o a b 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds ho)
  intro hₐ hᵦ γ δ hγ hδ
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (lt_min hₐ hᵦ))] with t ht
  obtain ⟨ht', htr, hta, htb⟩ := show 0 < t ∧ t < r ∧ t < dist o a ∧ t < dist o b by
    simpa only [mem_Ioo, lt_min_iff] using ht
  have hx := hγ.arm (t := t) ⟨ht'.le, hta.le⟩
  have hy := hδ.arm (t := t) ⟨ht'.le, htb.le⟩
  have hyU : δ t ∈ U := hrU (mem_ball'.mpr (hy.1.trans_lt htr))
  have h₁ := hc.shorten ho hb ha ht' hy
  have h₂ := hc.shorten ho ha hyU ht' hx
  rw [dist_comm b a, dist_comm (δ t) a] at h₁
  rw [hy.1] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ ht'.le,
    mul_le_mul_of_nonneg_left h₂ (dist_nonneg (x := o) (y := b))]

end PhysicalMemory
