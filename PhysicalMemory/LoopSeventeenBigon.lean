module

public import PhysicalMemory.Geometry.Rays
public import PhysicalMemory.Seventeen

/-!
# Two shortest paths with midpoints less than a full length apart

Start a little before the middle of one path at A. Place B twice as
far from the common start. Move the other endpoint back by t along the
second path. The distances to A and B have the same first variation,
strictly greater than -1. The two detours through A and B therefore
gain the same positive amount to first order. This provides slack for
three of the loops. The shorter distance between the midpoints supplies
the fourth.
-/

@[expose] public section

namespace PhysicalMemory.LoopSeventeen

open Set Filter Topology

private theorem increase {f : ℝ → ℝ} {c : ℝ} (h : HasDerivWithinAt f c (Ici 0) 0)
    (hc : 0 < c) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
  filter_upwards [h.eventually_const_lt hc, self_mem_nhdsWithin] with t h ht
  exact (slope_pos_iff_of_le (show 0 < t from ht).le).mp h

/-- Both detours start at zero and have the same positive derivative. -/
private theorem gains {f g : ℝ → ℝ} {c δ : ℝ} (hc : -1 < c) (hδ : 0 < δ)
    (hf : HasDerivWithinAt f c (Ici 0) 0) (hg : HasDerivWithinAt g c (Ici 0) 0) :
    ∃ t u : ℝ, 0 < t ∧ t < δ ∧ 0 < u ∧ f t = f 0 - t + u ∧ g t < g 0 - t + 5*u/4 := by
  have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Ici 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt
  have h₁ := increase (hf.add hid) (by linarith)
  have h₂ := increase (((hf.const_mul 5).sub (hg.const_mul 4)).add hid) (by linarith)
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  obtain ⟨t, h, ht, h₁, h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin).and (h₃.and (h₁.and h₂))).exists
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
  refine ⟨t, f t - f 0 + t, h, ht, ?_, ?_, ?_⟩ <;> linarith

variable {X : Type} [MetricSpace X]

theorem arc {α : ℝ → X} {L : ℝ} (h : IsRay α 0 L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    dist (α s) (α t) = t - s := by
  rw [h s ⟨hs,hst.trans ht⟩ t ⟨hs.trans hst,ht⟩, abs_of_nonneg (sub_nonneg.mpr hst)]

set_option maxHeartbeats 800000 in
/-- Parameterize α and β in opposite directions. Place y at their
common endpoint α(0), and z at β(t). The detour from y to z through
A = α(a) costs u extra. Choose C on β so that Cz = a − u/4. -/
theorem bigon {L a c : ℝ} {α β : ℝ → X} (ha : 0 < a) (hb : 2*a < L)
    (hα : IsRay α 0 L) (hβ : IsRay β 0 L) (hp : α 0 = β L) (hq : α L = β 0)
    (hclose : dist (α (L/2)) (β (L/2)) + 16*(L/2-a) < L)
    (hc : -1 < c)
    (h₁ : HasDerivWithinAt (fun t => dist (α a) (β t)) c (Ici 0) 0)
    (h₂ : HasDerivWithinAt (fun t => dist (α (2*a)) (β t)) c (Ici 0) 0) :
    ∃ A B C y z : X, Seventeen.Conditions A B C A y z := by
  obtain ⟨t,u,ht,hδ,hu,haz,hbz⟩ := gains hc (show 0 < L/2-a by linarith) h₁ h₂
  have ha' : 0 < L := by linarith
  have hδ' : L < 3*a := by linarith [dist_nonneg (x := α (L/2)) (y := β (L/2))]
  rw [← hq, arc hα ha.le (by linarith) le_rfl] at haz
  rw [← hq, arc hα (by positivity) hb.le le_rfl] at hbz
  have hu' : u ≤ 2*t := by
    have h := dist_triangle (α a) (β 0) (β t)
    rw [arc hβ le_rfl ht.le (by linarith), ← hq, arc hα ha.le (by linarith) le_rfl] at h
    linarith
  -- Move B back by u/16 and put C just beyond the comparison point on β.
  let b := 2*a - u/16
  let r := a + t - u/4
  have hab : a < b := by unfold b; linarith
  have hb' : b < 2*a := by unfold b; linarith
  have htr : t < r := by unfold r; linarith
  have hr : r < L/2 := by unfold r; linarith
  have hba : dist (α b) (α a) = b-a := by
    rw [dist_comm, arc hα ha.le hab.le (by linarith)]
  have hby : dist (α b) (α 0) = b := by
    rw [dist_comm, arc hα le_rfl (ha.trans hab).le (by linarith), sub_zero]
  have hay : dist (α a) (α 0) = a := by
    rw [dist_comm, arc hα le_rfl ha.le (by linarith), sub_zero]
  have hcy : dist (β r) (α 0) = L-r := by
    rw [hp, arc hβ (ht.trans htr).le (by linarith) le_rfl]
  have hcz : dist (β r) (β t) = r-t := by
    rw [dist_comm, arc hβ ht.le htr.le (by linarith)]
  have hsmall : dist (α b) (β t) < L-2*a-t+5*u/4+u/16 := by
    have h := dist_triangle (α b) (α (2*a)) (β t)
    rw [arc hα (ha.trans hab).le hb'.le hb.le] at h
    unfold b at h
    linarith
  have hca : dist (β r) (α a) < L-14*(L/2-a) := by
    have h := dist_triangle4 (α a) (α (L/2)) (β (L/2)) (β r)
    rw [arc hα ha.le (by linarith) (by linarith), dist_comm (β (L/2)) (β r),
      arc hβ (ht.trans htr).le hr.le (by linarith)] at h
    rw [dist_comm]
    unfold r at h
    linarith
  refine ⟨α a, α b, β r, α 0, β t, ?_⟩
  simp only [Seventeen.Conditions, dist_self, haz, hay, hby, hcy, hcz, hba]
  unfold b r at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end PhysicalMemory.LoopSeventeen
