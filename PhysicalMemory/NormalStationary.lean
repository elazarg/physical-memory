module

public import PhysicalMemory.NormalDisk
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

/-!
# First variation along a diameter

The triangle with one vertex at the centre gives a nonnegative squared
area, which vanishes on a diameter. Differentiating this inequality
forces the differential of the distance correction to vanish there.
-/

@[expose] public section

namespace PhysicalMemory.NormalDisk

open Filter Topology PlaneCoord

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X}

private noncomputable def dot (z : PlaneCoord × PlaneCoord) : ℝ :=
  z.1.1*z.2.1 + z.1.2*z.2.2

private theorem area (H : NormalDisk F) :
    ∀ᶠ z : PlaneCoord × PlaneCoord in 𝓝 0,
      0 ≤ det z.1 z.2 ^ 2 + excess F z * (dot z - excess F z / 4) := by
  have h₁ : Tendsto (fun z : PlaneCoord × PlaneCoord => (z.1, (0 : PlaneCoord))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  have h₂ : Tendsto (fun z : PlaneCoord × PlaneCoord => (z.2, (0 : PlaneCoord))) (𝓝 0) (𝓝 0) :=
    continuousAt_snd.prodMk_nhds continuousAt_const
  filter_upwards [h₁.eventually H.radial, h₂.eventually H.radial] with z hx hy
  have hA : dist (F z.1) (F 0) ^ 2 = PlaneCoord.sq z.1 := by
    simpa [excess, sub_eq_zero] using hx (by simp [det])
  have hB : dist (F z.2) (F 0) ^ 2 = PlaneCoord.sq z.2 := by
    simpa [excess, sub_eq_zero] using hy (by simp [det])
  have htri : (dist (F z.1) (F 0) - dist (F z.2) (F 0))^2 ≤ dist (F z.1) (F z.2)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2
  have htri' : dist (F z.1) (F z.2)^2 ≤ (dist (F z.1) (F 0) + dist (F z.2) (F 0))^2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ _) 2
  have area := mul_nonneg (sub_nonneg.mpr htri) (sub_nonneg.mpr htri')
  have aux : 0 ≤ 4 * PlaneCoord.sq z.1 * PlaneCoord.sq z.2 - (PlaneCoord.sq z.1 + PlaneCoord.sq z.2 - dist (F z.1) (F z.2)^2)^2 := by
    rw [← hA, ← hB]
    linarith only [area]
  simp only [det, dot, excess, PlaneCoord.sq, Prod.fst_sub, Prod.snd_sub] at aux ⊢
  linarith only [aux]

private theorem stationary_regular (H : NormalDisk F) :
    ∀ᶠ z : PlaneCoord × PlaneCoord in 𝓝 0,
      det z.1 z.2 = 0 → dot z ≠ 0 → fderiv ℝ (excess F) z = 0 := by
  filter_upwards [H.radial, H.smooth.eventually (by simp), H.area.eventually_nhds]
    with z hrad hs ha
  intro hdet hdot
  have he := hrad hdet
  let D (w : PlaneCoord × PlaneCoord) := det w.1 w.2
  have hd : DifferentiableAt ℝ D z := by unfold D det; fun_prop
  have hu : DifferentiableAt ℝ (excess F) z := hs.differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ (fun w => dot w - excess F w / 4) z := by
    unfold dot
    fun_prop
  have hm : IsLocalMin (fun w => D w ^ 2 + excess F w * (dot w - excess F w / 4)) z := by
    filter_upwards [ha] with w hw
    simpa [D, hdet, he] using hw
  have eq := ((hd.hasFDerivAt.pow 2).add (hu.hasFDerivAt.mul hv.hasFDerivAt)).fderiv.symm.trans
    hm.fderiv_eq_zero
  simpa [D, hdet, he, smul_eq_zero, hdot] using eq

private theorem positive {x : PlaneCoord} (hx : x ≠ 0) : 0 < x.sq := by
  unfold PlaneCoord.sq
  by_cases h : x.1 = 0
  · have hx₂ : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h h₂)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx₂)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

/-- Move a collinear pair a little along its common diameter so neither endpoint
is at the centre. -/
private theorem approximate (z : PlaneCoord × PlaneCoord)
    (hd : det z.1 z.2 = 0) (hz : dot z = 0) :
    ∃ c : ℝ → PlaneCoord × PlaneCoord, Continuous c ∧ c 0 = z ∧
      ∀ t > 0, det (c t).1 (c t).2 = 0 ∧ dot (c t) ≠ 0 := by
  rcases z with ⟨x,y⟩
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      exact ⟨fun t => ((t,0),(t,0)), by fun_prop, rfl, fun t ht => by simp [det, dot, ht.ne']⟩
    · refine ⟨fun t => (t • y,y), by fun_prop, by simp, fun t ht => ⟨?_,?_⟩⟩
      · simp [det]; ring
      · have h := mul_pos ht (positive hy)
        simp [dot]
        unfold PlaneCoord.sq at h
        linarith
  · refine ⟨fun t => (x,y+t • x), by fun_prop, by simp, fun t ht => ⟨?_,?_⟩⟩
    · simp [det] at hd ⊢
      linarith
    · have h := mul_pos ht (positive hx)
      simp [dot] at hz ⊢
      unfold PlaneCoord.sq at h
      linarith

/-- The correction to squared distance is stationary on every diameter,
including pairs with an endpoint at the centre. -/
theorem stationary (H : NormalDisk F) : ∀ᶠ z : PlaneCoord × PlaneCoord in 𝓝 0,
    det z.1 z.2 = 0 → fderiv ℝ (excess F) z = 0 := by
  filter_upwards [H.stationary_regular.eventually_nhds, H.smooth.eventually (by simp)] with z hr hs
  intro hd
  by_cases hz : dot z = 0
  · obtain ⟨c,hc,h0,h⟩ := approximate z hd hz
    have ht : Tendsto c (𝓝[>] 0) (𝓝 z) := h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    by_contra hn
    have hg := (hs.fderiv_right (m := 1) (by norm_num)).continuousAt.eventually_ne hn
    obtain ⟨t,ht',he,hne⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      (ht.eventually (hr.and hg))).exists
    exact hne (he (h t ht').1 (h t ht').2)
  · exact hr.self_of_nhds hd hz

end PhysicalMemory.NormalDisk
