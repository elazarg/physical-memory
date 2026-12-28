module

public import PhysicalMemory.SeventeenScheduleReads
public import PhysicalMemory.Seventeen

/-!
# The four inequalities suffice at the specified sites

Write L = Ax + Bx and M = Ay + By. The triangle inequalities and the
four strict bounds give L < Ay < Az and Ay - Cy < Ax + Cx. This permits
a schedule with all times affine in the distances and one small positive
slack. There is no need to move a thread or register.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

private theorem schedule_exists {ax ay az bx by' bz cx cy cz : ℝ}
    (ha : 0 ≤ ax) (hb : 0 ≤ bx) (hc : 0 ≤ cz)
    (t₁ : by' ≤ ax + bx + ay) (t₂ : by' ≤ bz + cz + cy)
    (t₃ : az ≤ ax + bx + bz) (t₄ : az ≤ ax + cx + cz)
    (h₁ : ax + cx + cz + bz < ay + by') (h₂ : 3 * (ax + bx) < ay + by')
    (h₃ : ay + cy < az + cz) (h₄ : ay + bz + 2 * cz < az + by') :
    ∃ t, Schedule ax ay az bx by' bz cx cy cz t := by
  let L := ax + bx
  let M := ay + by'
  obtain ⟨δ, hδ, h⟩ := exists_between (show 0 < min (M - (ax + cx + cz + bz))
      (min (M - 3*L) (min (az + cz - (ay + cy)) (az + by' - (ay + bz + 2*cz)))) / 20 from
    div_pos (lt_min (sub_pos.mpr h₁) (lt_min (sub_pos.mpr h₂)
      (lt_min (sub_pos.mpr h₃) (sub_pos.mpr h₄)))) (by norm_num))
  rw [lt_div_iff₀ (by norm_num), lt_min_iff, lt_min_iff, lt_min_iff] at h
  obtain ⟨d₁,d₂,d₃,d₄⟩ := h
  have p : L + 10*δ < ay := by unfold L M at *; linarith only [d₂, t₁]
  have q : ay + 20*δ < az := by linarith only [d₃, d₄, t₂]
  have r : ay - cy + 20*δ < ax + cx := by linarith only [d₄, t₂, t₄]
  refine ⟨![0, δ, 2*L+4*δ, 2*L+5*δ, 2*ay+2*δ, 2*ay+3*δ,
            2*ay-az-bz+5*δ, L+2*δ, L+3*δ, 3*L+6*δ, M-2*δ, M-δ,
            2*ay-az-cz+4*δ, ay-cy+δ, ax+cx+2*δ, M-bz-cz-4*δ, M-bz-cz-3*δ], ?_⟩
  simp [Schedule]
  unfold L M at *
  repeat' apply And.intro
  all_goals first
    | linarith only [hδ]
    | linarith only [hδ,ha,hb,hc]
    | linarith only [hδ,p,q,r,t₃,d₁,d₂,d₃,d₄]

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- The four strict inequalities suffice for the actual reads with these six sites. -/
theorem at_sites {A B C x y z : X} (h : Conditions A B C x y z) :
    ∃ E : Execution program (World.rest X), E.line = ![A,B,C] ∧ E.regLine = ![x,y,z] ∧
      E.Produces values := by
  have ab : dist A B ≤ dist A x + dist B x := by
    rw [dist_comm B x]
    exact dist_triangle A x B
  have bc : dist B C ≤ dist B z + dist C z := by
    rw [dist_comm C z]
    exact dist_triangle B z C
  have ac : dist A C ≤ dist A x + dist C x := by
    rw [dist_comm C x]
    exact dist_triangle A x C
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨t, ht⟩ := schedule_exists dist_nonneg dist_nonneg dist_nonneg
    (show dist B y ≤ dist A x + dist B x + dist A y by
      linarith only [dist_triangle B A y, dist_comm B A, ab])
    ((dist_triangle B C y).trans (add_le_add_left bc _))
    ((dist_triangle A B z).trans (add_le_add_left ab _))
    ((dist_triangle A C z).trans (add_le_add_left ac _))
    h₁ h₂ h₃ h₄
  exact ht.at_sites

/-- Free positions in a space admitting the four strict inequalities. -/
theorem sufficient {A B C x y z : X} (h : Conditions A B C x y z) :
    Possible (World.rest X) program values := by
  obtain ⟨E, _, _, hr⟩ := at_sites h
  exact ⟨E, hr⟩

/-- With the sites fixed, the four loops characterize all feasibility
of the specified read values. No landing order is assumed. -/
theorem at_sites_iff (A B C x y z : X) :
    (∃ E : Execution program (World.rest X), E.line = ![A,B,C] ∧ E.regLine = ![x,y,z] ∧
      E.Produces values) ↔ Conditions A B C x y z := by
  refine ⟨?_, at_sites⟩
  rintro ⟨E, h₁, h₂, hr⟩
  have h := necessary (X := X) (E := E) hr
  rw [h₁, h₂] at h
  exact h

theorem possible_iff : Possible (World.rest X) program values ↔
    ∃ A B C x y z : X, Conditions A B C x y z := by
  constructor
  · rintro ⟨E, hr⟩
    exact ⟨_, _, _, _, _, _, necessary (X := X) (E := E) hr⟩
  · rintro ⟨A, B, C, x, y, z, h⟩
    exact sufficient h

end PhysicalMemory.Seventeen
