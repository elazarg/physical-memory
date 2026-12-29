module

public import PhysicalMemory.Geometry.Sphere

/-!
# The nearest other direction to a cut point

Before the first possible focus, two distinct shortest paths with the
same endpoints stay a definite distance apart at a fixed small time.
This lets us minimize the angle to a chosen path over all other paths.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Metric Set

variable {X : Type} [MetricSpace X] {k r e h : ℝ} {p q : X}

/-- Paths close at time `h` stay close enough to apply the law of cosines up
to the common endpoint. There the sine is nonzero, forcing the initial
angle to be zero. -/
private theorem route_gap (H : ConstantSpace X k r e 3) (hs : Short k (dist p q))
    (step : Step k r h) (ht : h ≤ dist p q) {G : ℝ → X}
    (hg : IsRay G 0 (dist p q)) (gp : G 0 = p) (gq : G (dist p q) = q) :
    ∃ θ > 0, ∀ z, dist p z = h → dist z q = dist p q - h → z ≠ G h → θ ≤ dist (G h) z := by
  have hr := H.short.1
  obtain ⟨θ, hθ, close⟩ := exists_close H.law step (dist p q) le_rfl (by linarith)
  refine ⟨θ, hθ, fun z hz hz' hne => le_of_not_gt fun hd => ?_⟩
  obtain ⟨F, fp, fq, fz, hf⟩ := H.shortest.ray_through
    (show dist p z + dist z q = dist p q by rw [hz, hz']; ring)
  rw [hz] at fz
  have h0 := gp.trans fp.symm
  have hc := close ht le_rfl hg.localRay hf.localRay h0 (by rwa [fz])
  obtain ⟨δ, hdδ⟩ := exists_third H.law step hs.1 hs.1 hg.localRay hf.localRay h0
    (fun t hmem _ => (hc t hmem).trans (by linarith))
  have he : ∀ t ∈ Icc 0 (dist p q), vs k (dist (G t) (F t)) = (1 - δ) * sn k t ^ 2 :=
    fun t hm => (hdδ t hm t hm (by simpa using step.pos.le)).trans (third_self _ _)
  have hq := he _ (right_mem_Icc.mpr hs.1.le)
  rw [gq, fq, dist_self, vs_zero] at hq
  have hδ := (mul_eq_zero.mp hq.symm).resolve_right (pow_ne_zero 2 (sn_pos hs).ne')
  have hh : h ∈ Icc 0 (dist p q) := ⟨step.pos.le, ht⟩
  have hz0 := he h hh
  rw [fz, hδ, zero_mul] at hz0
  have hzlt : dist (G h) z < r := by
    rw [← fz]
    exact (hc h hh).trans (by linarith)
  exact (vs_pos (k := k) (dist_pos.mpr hne.symm) fun hk =>
    ((H.short.mono (dist_pos.mpr hne.symm) hzlt.le).2 hk).le).ne hz0.symm

/-- Minimize the versed sine of the separation. At equal times this is
proportional to the squared distance between unit directions. -/
private theorem nearest_route (H : ConstantSpace X k r e 3) (ht : TwoPaths p q)
    (hs : Short k (dist p q)) (step : Step k r h) (hle : h ≤ dist p q) :
    ∃ a b : X, dist p a = h ∧ dist p b = h ∧ a ≠ b ∧
      dist a q = dist p q - h ∧ dist b q = dist p q - h ∧
      ∀ z, dist p z = h → dist z q = dist p q - h → z = a ∨ vs k (dist a b) ≤ vs k (dist a z) := by
  have := H.compact
  obtain ⟨G, F, hg, hf, gp, fp, gq, fq, t, hm, hne⟩ := ht.exists_rays H.shortest
  have hfg : F h ≠ G h := fun he =>
    hne (LocalRay.eqOn_of_eq H.law step hle hg.localRay hf.localRay (gp.trans fp.symm) he.symm hm)
  have hh : h ∈ Icc 0 (dist p q) := ⟨step.pos.le, hle⟩
  have eg := hg.ends hh
  have ef := hf.ends hh
  rw [gp, gq] at eg
  rw [fp, fq] at ef
  obtain ⟨θ, hθ, gap⟩ := route_gap H hs step hle hg gp gq
  let K : Set X := {z | dist p z = h ∧ dist z q = dist p q - h ∧ θ ≤ dist (G h) z}
  have hK : IsClosed K := by
    have h1 : IsClosed {z | dist p z = h} := isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {z | dist z q = dist p q - h} := isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {z | θ ≤ dist (G h) z} := isClosed_le continuous_const (by fun_prop)
    exact h1.inter (h2.inter h3)
  have hk : K.Nonempty := ⟨F h, ef.1, ef.2, gap _ ef.1 ef.2 hfg⟩
  have hc : Continuous fun z => vs k (dist (G h) z) := contDiff_vs.continuous.comp (by fun_prop)
  obtain ⟨b, ⟨hb, hb', hsep⟩, hmin⟩ := hK.isCompact.exists_isMinOn hk hc.continuousOn
  refine ⟨G h, b, eg.1, hb, dist_pos.mp (hθ.trans_le hsep), eg.2, hb', fun z hz hz' => ?_⟩
  exact or_iff_not_imp_left.mpr fun hn => isMinOn_iff.mp hmin z ⟨hz, hz', gap _ hz hz' hn⟩

/-- Choose two minimizing directions so that the second is a nearest
alternative to the first. -/
theorem fan (H : ConstantSpace X k r e 3) {p q : X} (ht : TwoPaths p q) (hs : Short k (dist p q)) :
    ∃ (h : ℝ) (D : EuclideanSpace ℝ (Fin 3) → ℝ → X) (u v : EuclideanSpace ℝ (Fin 3)),
      Polar k p h D ∧ Short k h ∧ h < dist p q ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧
      dist (D u h) q = dist p q - h ∧ dist (D v h) q = dist p q - h ∧
      ∀ w, ‖w‖ = 1 → dist (D w h) q = dist p q - h → w = u ∨ ‖u - v‖ ≤ ‖u - w‖ := by
  obtain ⟨ρ, hρ, hpol⟩ := H.polar p
  obtain ⟨h, step, -, hle⟩ := H.exists_step (lt_min hρ hs.1)
  have hlt : h < min ρ (dist p q) := by linarith [step.pos]
  obtain ⟨hρ', ht'⟩ := lt_min_iff.mp hlt
  have hshort := hs.mono step.pos ht'.le
  obtain ⟨D, P⟩ := hpol h step.pos hρ'.le
  obtain ⟨a, b, ha, hb, hab, haq, hbq, hmin⟩ := nearest_route H ht hs step ht'.le
  obtain ⟨u, hu, eu⟩ := P.surj a ha.le
  obtain ⟨v, hv, ev⟩ := P.surj b hb.le
  rw [ha] at eu
  rw [hb] at ev
  refine ⟨h, D, u, v, P, hshort, ht', hu, hv, fun he => hab ?_, by rwa [eu], by rwa [ev], ?_⟩
  · rw [← eu, he, ev]
  intro w hw hwq
  have hpw := P.ray w hw 0 ⟨by linarith [step.pos], step.pos.le⟩ h ⟨by linarith [step.pos], le_rfl⟩
  rw [P.zero w hw, sub_zero, abs_of_pos step.pos] at hpw
  have hh : h ∈ Icc 0 h := ⟨step.pos.le, le_rfl⟩
  have hw' := P.third u hu w hw h hh h hh
  rw [third_self, eu] at hw'
  have hsn := pow_pos (sn_pos hshort) 2
  rcases hmin _ hpw hwq with he | he
  · rw [he, dist_self, vs_zero] at hw'
    have h1 := (mul_eq_zero.mp hw'.symm).resolve_right hsn.ne'
    exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hw).mp (by linarith)).symm
  · have hv' := P.third u hu v hv h hh h hh
    rw [third_self, eu, ev] at hv'
    rw [hv', hw'] at he
    have h1 := le_of_mul_le_mul_right he hsn
    refine Or.inr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    rw [norm_sub_sq_real, norm_sub_sq_real, hu, hv, hw]
    linarith

end PhysicalMemory.RoundTest
