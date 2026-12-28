module

public import PhysicalMemory.NormalDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing one side of the bent configuration

The sides in `notes/BEND.md` agree with their thresholds to high order
in the flat metric. The squared error has order ten in physical units.
The determinant has order four, so its square contributes an order-eight
term whose sign is opposite to that of the sectional curvature.
-/

@[expose] public section

namespace PhysicalMemory.Bend

open Filter Topology

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X}

/-- Parameters for two points, with the first on the line of slope m. -/
private noncomputable def params (P Q : ℝ → PlaneCoord) (m : ℝ → ℝ) (t : ℝ) :=
  ((m t, (Q t).1), (P t).1, (Q t).2 - (Q t).1*m t)

private theorem small_excess {u l t a : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l)
    (ht : 0 < t) (ha : 0 < a) (hb : t^6 * a < 1/100)
    (he : u^2-l^2 = t^8 * a) :
    0 < u-l ∧ u-l < t/10 := by
  have h : l < u := (sq_lt_sq₀ hl hu).mp (by linarith [mul_pos (pow_pos ht 8) ha])
  have h' : u < l+t/10 := by
    apply (sq_lt_sq₀ hu (by positivity : 0 ≤ l+t/10)).mp
    have h8 : t^8*a < t^2/100 := by
      linarith [mul_lt_mul_of_pos_left hb (pow_pos ht 2)]
    linarith [mul_nonneg hl ht.le]
  exact ⟨sub_pos.mpr h, by linarith⟩

/-- An arbitrarily small positive excess over the linear threshold,
uniformly for every sufficiently small t. -/
theorem bent_side
    (c : (ℝ × ℝ) × ℝ × ℝ → ℝ) (hc : ContinuousAt c 0) (hc0 : 0 < c 0)
    (hF : ∀ᶠ z in 𝓝 0, excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) =
      z.2.1^2*z.2.2^2*c z)
    (P Q : ℝ → PlaneCoord) (m d e L : ℝ → ℝ)
    (hP : Tendsto P (𝓝 0) (𝓝 0)) (hQ : Tendsto Q (𝓝 0) (𝓝 0))
    (hm : Tendsto m (𝓝 0) (𝓝 0)) (hd : ContinuousAt d 0) (he : ContinuousAt e 0)
    (hd0 : d 0 ≠ 0)
    (h₁ : ∀ᶠ t in 𝓝[>] 0, (P t).2 = (P t).1*m t)
    (h₂ : ∀ t, PlaneCoord.det (P t) (Q t) = t^4*d t)
    (h₃ : ∀ t, PlaneCoord.sq (P t-Q t) - L t ^ 2 = t^10*e t)
    (hL : ∀ᶠ t in 𝓝[>] 0, 0 ≤ L t) :
    ∀ᶠ t in 𝓝[>] 0, 0 < dist (F (P t)) (F (Q t)) - L t ∧
      dist (F (P t)) (F (Q t)) - L t < t/10 := by
  let Z := params P Q m
  have hZ : Tendsto Z (𝓝 0) (𝓝 0) := by
    simpa [Z, params] using!
      (hm.prodMk_nhds hQ.fst_nhds).prodMk_nhds
        (hP.fst_nhds.prodMk_nhds (hQ.snd_nhds.sub (hQ.fst_nhds.mul hm)))
  let a := fun t => t^2 * e t + (d t)^2 * c (Z t)
  have ha : Tendsto a (𝓝 0) (𝓝 ((d 0)^2 * c 0)) := by
    simpa [a] using (((tendsto_id (x := (𝓝 (0:ℝ)))).pow 2).mul he.tendsto).add
      ((hd.tendsto.pow 2).mul (hc.tendsto.comp hZ))
  have hb : Tendsto (fun t => t^6 * a t) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := (𝓝 (0:ℝ)))).pow 6).mul ha
  have ha' := ha.eventually_const_lt (mul_pos (sq_pos_of_ne_zero hd0) hc0)
  have hb' := hb.eventually_lt_const (show (0 : ℝ) < 1/100 by norm_num)
  have aux := (ha'.and (hb'.and (hZ.eventually hF))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, aux, h₁, hL] with t ht h ht₁ hl
  obtain ⟨hp,hq,hs⟩ := h
  apply small_excess dist_nonneg hl ht hp hq
  have hex : excess F (P t,Q t) = (PlaneCoord.det (P t) (Q t))^2*c (Z t) := by
    have hs' := hs
    change excess F (((P t).1,(P t).1*m t),
      ((Q t).1,(Q t).1*m t+((Q t).2-(Q t).1*m t))) =
        (P t).1^2*((Q t).2-(Q t).1*m t)^2*c (Z t) at hs'
    rw [← ht₁, Prod.mk.eta, add_sub_cancel, Prod.mk.eta] at hs'
    rw [hs', PlaneCoord.det, ht₁]
    ring
  rw [h₂, excess] at hex
  change dist (F (P t)) (F (Q t)) ^ 2 - PlaneCoord.sq (P t-Q t) = _ at hex
  unfold a
  linarith only [hex, h₃ t]

end PhysicalMemory.Bend
