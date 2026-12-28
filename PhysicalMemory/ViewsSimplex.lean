module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The regular simplex used by the view experiment

Subtract the all-ones vector from each scaled coordinate vector. The
resulting vectors lie in its orthogonal complement, of dimension d.
-/

@[expose] public section

namespace PhysicalMemory.Views

open scoped EuclideanSpace
open Real

theorem simplex {d : ℕ} (hd : 2 ≤ d) :
    ∃ v : Fin (d+1) → EuclideanSpace ℝ (Fin d),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i j, i ≠ j → inner ℝ (v i) (v j) = -(1 / (d : ℝ))) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : EuclideanSpace ℝ (Fin (d+1)) := WithLp.toLp 2 (fun _ => 1)
  have uu : inner ℝ u u = (d : ℝ) + 1 := by
    rw [PiLp.inner_apply]
    simp [u]
  have hu : u ≠ 0 := by
    rintro h
    rw [h, inner_zero_left] at uu
    exact (show 0 < (d : ℝ) + 1 by positivity).ne uu
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) d hu).repr
  let w (i : Fin (d+1)) := EuclideanSpace.single i ((d : ℝ) + 1) - u
  have hw (i) : inner ℝ (w i) u = 0 := by
    unfold w
    rw [inner_sub_left, uu, EuclideanSpace.inner_single_left]
    simp [u]
  let v (i : Fin (d+1)) := e ⟨w i, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hw i)⟩
  have hv (i j) : inner ℝ (v i) (v j) =
      ((d : ℝ)+1) * ((if j = i then (d : ℝ)+1 else 0) - 1) := by
    unfold v
    rw [e.inner_map_map]
    change inner ℝ (w i) (w j) = _
    rw [show w j = EuclideanSpace.single j ((d : ℝ) + 1) - u from rfl,
      inner_sub_right, hw, sub_zero, EuclideanSpace.inner_single_right]
    simp [w, u, EuclideanSpace.single, PiLp.single_apply]
  let c := (√((d : ℝ) * (d+1)))⁻¹
  have sq : c ^ 2 = ((d : ℝ) * (d+1))⁻¹ := by
    unfold c
    rw [inv_pow, sq_sqrt (by positivity)]
  refine ⟨fun i => c • v i, ?_, ?_⟩
  · intro i
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hv,
      ite_eq_left rfl, add_sub_cancel_right, ← mul_assoc, ← pow_two, sq]
    field_simp
  · intro i j h
    rw [real_inner_smul_left, real_inner_smul_right, hv, ite_eq_right h.symm,
      ← mul_assoc, ← pow_two, sq]
    field_simp
    ring

end PhysicalMemory.Views
