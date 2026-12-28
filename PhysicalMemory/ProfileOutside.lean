module

public import PhysicalMemory.DistanceProfile

/-!
# No branch off an isometric circle

A nearest point on the circle is an interior minimum on arcs crossing it.
The lower profile then gives exact distances from the outside point to
the ends of these arcs. A path from outside continuing around the circle
violates both profiles for a point on the other side.
-/

@[expose] public section

namespace PhysicalMemory.TwoProfiles

open Set

variable {X : Type} [MetricSpace X]

/-- An interior minimum forces both endpoint distances to be the lengths
of the paths through that minimum. -/
private theorem minimum (H : TwoProfiles X) {γ : ℝ → X} {D p : ℝ} (hγ : IsRay γ 0 D)
    (hp : 0 < p) (hD : p < D) {z : X}
    (hm : ∀ t ∈ Icc 0 D, dist z (γ p) ≤ dist z (γ t)) :
    dist z (γ 0) = dist z (γ p) + p ∧ dist z (γ D) = dist z (γ p) + (D-p) := by
  have mp : p ∈ Icc 0 D := ⟨hp.le, hD.le⟩
  have m₀ : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, (hp.trans hD).le⟩
  have m₁ : D ∈ Icc 0 D := ⟨(hp.trans hD).le, le_rfl⟩
  have h₀ := hm _ m₀
  have h₁ := hm _ m₁
  rcases H γ D (hp.trans hD).le hγ z with lo | hi
  · have b₀ := dist_triangle z (γ p) (γ 0)
    have b₁ := dist_triangle z (γ p) (γ D)
    rw [dist_comm (γ p), hγ _ m₀ _ mp, sub_zero, abs_of_pos hp] at b₀
    rw [hγ _ mp _ m₁, abs_of_pos (sub_pos.mpr hD)] at b₁
    let t := (dist z (γ 0) - dist z (γ D) + D) / 2
    have ht : t ∈ Icc 0 D := by unfold t; constructor <;> linarith
    have h := hm t ht
    rw [lo t ht, max_eq_left (by unfold t; linarith)] at h
    unfold t at h
    constructor <;> linarith
  · exact False.elim ((lt_min (by linarith : dist z (γ p) < dist z (γ 0) + p)
      (by linarith : dist z (γ p) < dist z (γ D) + (D-p))).ne (hi p mp))

/-- Every isometrically embedded circle in a geodesic space with the two
profiles exhausts the space. -/
theorem surjective (H : TwoProfiles X) (hs : ShortestPaths X) {L : ℝ} (hL : 0 < L)
    {f : AddCircle L → X} (hf : Isometry f) : Function.Surjective f := by
  intro z
  have : Fact (0 < L) := ⟨hL⟩
  obtain ⟨B, -, hB⟩ := isCompact_univ.exists_isMinOn (f := fun x => dist z (f x))
    univ_nonempty (continuous_const.dist hf.continuous).continuousOn
  let P (t : ℝ) := f (B + (t : AddCircle L))
  let h := dist z (P 0)
  rcases (dist_nonneg (x := z) (y := P 0)).eq_or_lt with he | hh
  · exact ⟨_, (dist_eq_zero.mp he.symm).symm⟩
  change 0 < h at hh
  have nearest (t : ℝ) : dist z (P 0) ≤ dist z (P t) := by
    simp only [P, AddCircle.coe_zero, add_zero]
    exact hB (mem_univ (B + (t : AddCircle L)))
  let s := L / 8
  have h₈ : 8*s = L := by unfold s; ring
  have hpos : 0 < s := by unfold s; positivity
  have arc (u v : ℝ) (h : |u-v| ≤ 4*s) : dist (P u) (P v) = |u-v| := by
    unfold P
    rw [hf.dist_eq, dist_add_left, dist_eq_norm, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by rw [abs_of_pos hL]; linarith)
  -- Take arcs of half a turn, with the nearest point strictly inside.
  have ends (v : ℝ) (hv : 0 < v) (hv' : v < 4*s) :
      dist z (P (-v)) = h + v ∧ dist z (P (4*s-v)) = h + (4*s-v) := by
    have ray : IsRay (fun t => P (t-v)) 0 (4*s) := by
      intro t ht u hu
      rw [arc, sub_sub_sub_cancel_right, abs_sub_comm]
      rw [sub_sub_sub_cancel_right, abs_le]
      constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
    have hm := H.minimum ray hv hv' (z := z) fun t _ => by
      rw [sub_self]; exact nearest _
    simpa only [zero_sub, sub_self, h] using hm
  have d₃ : dist z (P (3*s)) = h + 3*s := by
    simpa only [show 4*s-s = 3*s by ring] using (ends s hpos (by linarith)).2
  have d₁ : dist z (P s) = h + s := by
    simpa only [show 4*s-3*s = s by ring] using (ends (3*s) (by linarith) (by linarith)).2
  have d₂ := (ends (2*s) (by linarith) (by linarith)).1
  have d₁₃ : dist (P s) (P (3*s)) = 2*s := by
    rw [arc _ _ (by rw [abs_le]; constructor <;> linarith), abs_of_neg (by linarith)]
    ring
  have d₂₁ : dist (P (-(2*s))) (P s) = 3*s := by
    rw [arc _ _ (by rw [abs_le]; constructor <;> linarith), abs_of_neg (by linarith)]
    ring
  have d₂₃ : dist (P (-(2*s))) (P (3*s)) = 3*s := by
    have wrap : P (-(2*s)) = P (6*s) := by
      rw [show 6*s = -(2*s) + L by linarith]
      simp only [P, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [wrap, arc _ _ (by rw [abs_le]; constructor <;> linarith), abs_of_pos (by linarith)]
    ring
  -- Continue from z through site 1 to site 3, and probe from site -2.
  have between : dist z (P (3*s)) = dist z (P s) + dist (P s) (P (3*s)) := by linarith
  obtain ⟨σ, k₀, k₁, k, hσ⟩ := hs.ray_through between.symm
  have m : dist z (P s) ∈ Icc 0 (dist z (P (3*s))) := ⟨dist_nonneg, by linarith⟩
  rcases H σ _ dist_nonneg hσ (P (-(2*s))) with lo | hi
  · have t := lo _ m
    rw [k₀, k₁, k, dist_comm _ z, d₂, d₂₁, d₂₃, d₁, d₃] at t
    exact False.elim ((max_lt (by linarith) (by linarith)).ne t.symm)
  · have t := hi _ m
    rw [k₀, k₁, k, dist_comm _ z, d₂, d₂₁, d₂₃, d₁, d₃] at t
    exact False.elim ((lt_min (by linarith) (by linarith)).ne t)

end PhysicalMemory.TwoProfiles
