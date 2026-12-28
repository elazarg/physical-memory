module

public import PhysicalMemory.Sphere
import PhysicalMemory.Geometry.UnitSphere

/-!
# Extending a diagonal on the round sphere

For the wait bound in `notes/SPACES.md`, each diagonal can be lengthened
up to half a great circle by moving just one endpoint.
-/

@[expose] public section

namespace PhysicalMemory.RoundSphere

variable {R : Set.Ioi (0 : ℝ)}

/-- Reparametrize great circles by arc length on the sphere of radius `R`. -/
theorem shortestPaths : ShortestPaths (RoundSphere R) := by
  intro A B
  let V := EuclideanSpace ℝ (Fin 3)
  let a : UnitSphere V := ⟨A.1, A.2⟩
  let b : UnitSphere V := ⟨B.1, B.2⟩
  let scale (p : UnitSphere V) : RoundSphere R := ⟨p.val, p.norm_eq⟩
  have hR : 0 < (R : ℝ) := R.2
  have hdim : 2 ≤ Module.finrank ℝ V := by simp [V]
  obtain ⟨γ, h0, h1, hγ⟩ := UnitSphere.shortestPaths (UnitSphere.exists_orthogonal hdim) a b
  have hab : dist A B = (R : ℝ) * dist a b := rfl
  have param (s : ℝ) (hs : s ∈ Set.Icc 0 (dist A B)) : s / R ∈ Set.Icc 0 (dist a b) :=
    ⟨div_nonneg hs.1 hR.le, (div_le_iff₀ hR).mpr (by rw [mul_comm, ← hab]; exact hs.2)⟩
  refine ⟨fun s => scale (γ (s / R)), ?_, ?_, fun s hs t ht => ?_⟩
  · change scale (γ (0 / R)) = A
    rw [zero_div, h0]
    rfl
  · change scale (γ (dist A B / R)) = B
    rw [hab, mul_div_cancel_left₀ _ hR.ne', h1]
    rfl
  · change (R : ℝ) * dist (γ (s / R)) (γ (t / R)) = |t - s|
    rw [hγ _ (param _ hs) _ (param _ ht), ← sub_div, abs_div, abs_of_pos hR,
      mul_div_cancel₀ _ hR.ne']

/-- Extend the arc from `B` through `A` to length `D`. This also works for
coincident endpoints and for an arc ending at the antipode. -/
theorem extend (A B : RoundSphere R) {D : ℝ} (ha : dist A B ≤ D)
    (hD : D ≤ Real.pi * (R : ℝ)) :
    ∃ A' : RoundSphere R, dist A' B = D ∧ dist A A' = D - dist A B := by
  let C : RoundSphere R := ⟨-B.1, by rw [norm_neg, B.2]⟩
  have antipodal (P : RoundSphere R) : dist P C = Real.pi * (R : ℝ) - dist P B := by
    change (R : ℝ) * InnerProductGeometry.angle P.1 (-B.1) =
      Real.pi * (R : ℝ) - (R : ℝ) * InnerProductGeometry.angle P.1 B.1
    rw [InnerProductGeometry.angle_neg_right, mul_sub, mul_comm _ Real.pi]
  obtain ⟨γ, h0, h1, hγ⟩ := shortestPaths A C
  let s := D - dist A B
  have hs : s ∈ Set.Icc 0 (dist A C) :=
    ⟨sub_nonneg.mpr ha, by rw [antipodal]; exact sub_le_sub hD le_rfl⟩
  refine ⟨γ s, ?_, ?_⟩
  · have h := hγ s hs _ ⟨dist_nonneg, le_rfl⟩
    rw [h1, antipodal, abs_of_nonneg (sub_nonneg.mpr hs.2), antipodal] at h
    dsimp [s] at h
    linarith
  · have h := hγ 0 ⟨le_rfl, dist_nonneg⟩ s hs
    rwa [h0, sub_zero, abs_of_nonneg hs.1] at h

end PhysicalMemory.RoundSphere
