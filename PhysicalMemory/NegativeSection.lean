module

public import PhysicalMemory.Bend
public import PhysicalMemory.NormalExpansion
public import PhysicalMemory.NegativeSectionSide
public import PhysicalMemory.NegativeSectionSites

/-!
# A small witness for negative sectional curvature

The three threads approach the centre along a bent line. In any normal
two-plane of negative curvature, every sufficiently small scale gives
the strict inequalities with the slack required by the 55 operations.
-/

@[expose] public section

namespace PhysicalMemory.Bend

open Filter Topology Sites

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X}

private theorem radii (H : NormalDisk F) {P : ℝ → PlaneCoord} {r : ℝ → ℝ}
    (hP : Tendsto P (𝓝 0) (𝓝 0)) (hs : ∀ t, (P t).sq = (r t)^2)
    (hr : ∀ᶠ t in 𝓝[>] 0, 0 ≤ r t) :
    ∀ᶠ t in 𝓝[>] 0, dist (F (P t)) (F 0) = r t := by
  have h : Tendsto (fun t => (P t, (0 : PlaneCoord))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hP.prodMk_nhds tendsto_const_nhds)
  filter_upwards [h.eventually H.radial, hr] with t h₁ h₂
  have h₃ := h₁ (by simp [PlaneCoord.det])
  apply (sq_eq_sq₀ dist_nonneg h₂).mp
  simpa [excess, hs] using sub_eq_zero.mp h₃

private theorem places (H : NormalDisk F)
    (w : (ℝ × ℝ) × ℝ × ℝ → ℝ) (hw : ContinuousAt w 0) (hw0 : 0 < w 0)
    (hF : ∀ᶠ z in 𝓝 0, excess F ((z.2.1,z.2.1*z.1.1),(z.1.2,z.1.2*z.1.1+z.2.2)) =
      z.2.1^2*z.2.2^2*w z) :
    ∀ᶠ t in 𝓝[>] 0, Placement (F 0) (F (A t)) (F (B t)) (F (C t)) t (t^4) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hx : ∀ᶠ t : ℝ in 𝓝[>] 0, t^4 ≤ 1/100 := by
    have h : Tendsto (fun t : ℝ => t^4) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (x := (𝓝 (0:ℝ))))).pow 4
    exact (h.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)).mono (fun _ h => h.le)
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ b t := by
    filter_upwards [ht, hx] with t he hu
    exact mul_nonneg (by linarith : 0 ≤ 4-2*t^4/3) he.le
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ c t := by
    filter_upwards [ht, hx] with t he hu
    exact mul_nonneg (by linarith : 0 ≤ 2-t^4/6) he.le
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, (A t).2 = (A t).1*0 :=
    .of_forall fun t => by simp [A]
  have hab := bent_side w hw hw0 hF A B (fun _ => 0) _ _ (fun t => 3*t)
    tendsto_A tendsto_B tendsto_const_nhds
    (by fun_prop (disch := norm_num)) (by fun_prop (disch := norm_num)) (by norm_num)
    ha det_AB error_AB (ht.mono (fun _ h => by positivity))
  have hbc := bent_side w hw hw0 hF B C slope _ _ (fun t => 3*b t/2)
    tendsto_B tendsto_C tendsto_slope
    (by fun_prop (disch := norm_num)) (by fun_prop (disch := norm_num)) (by norm_num)
    slope_B det_BC error_BC (hb.mono (fun _ h => by positivity))
  have hac := bent_side w hw hw0 hF A C (fun _ => 0) _ _ (fun t => 3*c t/2)
    tendsto_A tendsto_C tendsto_const_nhds
    (by fun_prop (disch := norm_num)) (by fun_prop (disch := norm_num)) (by norm_num)
    ha det_AC error_AC (hc.mono (fun _ h => by positivity))
  filter_upwards [ht, hx, radii H tendsto_A (r := id) sq_A (ht.mono (fun _ h => h.le)),
    radii H tendsto_B sq_B hb, radii H tendsto_C sq_C hc, hab, hbc, hac] with t hp hx' a' b' c' ab bc ac
  refine ⟨hp,pow_pos hp 4,hx',a',b',c',?_,?_,?_⟩
  · rw [a']
    exact ab
  · rw [b']
    exact bc
  · rw [c', dist_comm (F (C t)) (F (A t))]
    exact ac

/-- All sufficiently small values of t give the required placement. -/
theorem eventually_placement (H : NormalDisk F) {K : ℝ} (hK : Section F K) (hneg : K < 0) :
    ∀ᶠ t in 𝓝[>] 0, Placement (F 0) (F (A t)) (F (B t)) (F (C t)) t (t^4) := by
  obtain ⟨w,hw,he,hF⟩ := H.expand hK
  exact places H w hw (by linarith) hF

theorem negative_placement (H : NormalDisk F) {K : ℝ} (hK : Section F K) (hneg : K < 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (t x : ℝ) (A B C : X), t < ρ ∧ Placement (F 0) A B C t x := by
  obtain ⟨t,ht,h⟩ := (((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds).and
    (eventually_placement H hK hneg)).exists
  exact ⟨t, t^4, _, _, _, ht, h⟩

/-- All four threads and all seven registers fit into any prescribed
ball about the centre of the disk. -/
theorem negative_execution [Nonempty X] (H : NormalDisk F) {K : ℝ} (hK : Section F K)
    (hneg : K < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ E : Execution program (World.rest X), E.Produces values ∧
      (∀ i, E.line i ∈ Metric.ball (F 0) ρ) ∧ ∀ r, E.regLine r ∈ Metric.ball (F 0) ρ := by
  obtain ⟨t,x,A,B,C,ht,h⟩ := negative_placement H hK hneg
    (show 0 < ρ/4 from by positivity)
  obtain ⟨E,h₁,h₂,h₃⟩ := sufficient h
  have hA : A ∈ Metric.ball (F 0) ρ := Metric.mem_ball.mpr (by linarith [h.hA])
  have hB : B ∈ Metric.ball (F 0) ρ := Metric.mem_ball.mpr (by linarith [h.hB, mul_pos h.hx h.ht])
  have hC : C ∈ Metric.ball (F 0) ρ := Metric.mem_ball.mpr (by linarith [h.hC, mul_pos h.hx h.ht])
  have ho : F 0 ∈ Metric.ball (F 0) ρ := Metric.mem_ball_self hρ
  refine ⟨E,h₃,?_,?_⟩
  · rw [h₁]
    intro i
    change Fin 4 at i
    fin_cases i <;> assumption
  · rw [h₂]
    intro i
    change Fin 7 at i
    fin_cases i <;> assumption

end PhysicalMemory.Bend
