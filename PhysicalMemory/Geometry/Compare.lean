module

public import PhysicalMemory.Geometry.WaveFields
public import PhysicalMemory.Geometry.Enough

/-!
# The curvatures in two charts

The time component of a conformal field from a plane wave does not depend on the chart. In a space of constant
curvature its averages satisfy an equation that contains the curvature. So the curvatures in two charts agree.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module MeasureTheory

section Averages

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {K : ℝ × E → ℝ × E} {K' : ℝ × E' → ℝ × E'} {a b ε : ℝ} {B : Set E} {B' : Set E'} {y : E} {y' : E'}

theorem average_fst [CompleteSpace E] (hε : 0 < ε) (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) (hy : y ∈ B) {t : ℝ}
    (ht : t ∈ Ioo a (b - ε)) : (average ε K (t, y)).1 = ∫ r in (0 : ℝ)..1, (K (t + ε * r, y)).1 := by
  have h1 : ContinuousOn (fun r : ℝ => K (t + ε * r, y)) (uIcc 0 1) :=
    hK.continuousOn.comp (by fun_prop) fun r hr => by
      rw [uIcc_of_le zero_le_one] at hr
      exact mem_translate (z := (t, y)) hε ⟨ht, hy⟩ hr
  exact ((ContinuousLinearMap.fst ℝ ℝ E).intervalIntegral_comp_comm h1.intervalIntegrable).symm

/-- The time components of the averages depend only on those of the field. -/
theorem averages_fst_eq [CompleteSpace E] [CompleteSpace E'] (hε : 0 < ε) (hB : IsOpen B) (hB' : IsOpen B')
    (hK : ContDiffOn ℝ 1 K (Ioo a b ×ˢ B)) (hK' : ContDiffOn ℝ 1 K' (Ioo a b ×ˢ B')) (hy : y ∈ B) (hy' : y' ∈ B')
    (h : ∀ s ∈ Ioo a b, (K (s, y)).1 = (K' (s, y')).1) {j : ℕ} (hj : j ≤ 4) {t : ℝ} (ht : t ∈ Ioo a (b - 4 * ε)) :
    (averages ε K j (t, y)).1 = (averages ε K' j (t, y')).1 := by
  have h1 : ∀ n : ℕ, ContDiffOn ℝ 1 ((average ε)^[n] K) (Ioo a (b - n * ε) ×ˢ B) ∧
      ContDiffOn ℝ 1 ((average ε)^[n] K') (Ioo a (b - n * ε) ×ˢ B') ∧
      ∀ s ∈ Ioo a (b - n * ε), ((average ε)^[n] K (s, y)).1 = ((average ε)^[n] K' (s, y')).1 := fun n => by
    induction n with
    | zero => simpa using ⟨hK, hK', fun s hs hs' => h s ⟨hs, hs'⟩⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show b - ((n + 1 : ℕ) : ℝ) * ε = b - n * ε - ε by push_cast; ring]
      refine ⟨contDiffOn_average hε hB i1, contDiffOn_average hε hB' i2, fun s hs => ?_⟩
      rw [average_fst hε i1 hy hs, average_fst hε i2 hy' hs]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le zero_le_one] at hr
      exact i3 _ (mem_translate (z := (s, y)) hε ⟨hs, hy⟩ hr).1
  have h2 : ∀ (n i : ℕ), ∀ s ∈ Ioo a (b - n * ε - i * ε),
      ((change ε)^[i] ((average ε)^[n] K) (s, y)).1 = ((change ε)^[i] ((average ε)^[n] K') (s, y')).1 := fun n i => by
    induction i with
    | zero => intro s hs; exact (h1 n).2.2 s (by simpa using hs)
    | succ i ih =>
      intro s hs
      rw [show b - n * ε - ((i + 1 : ℕ) : ℝ) * ε = b - n * ε - i * ε - ε by push_cast; ring] at hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [change, Prod.smul_fst, Prod.fst_sub]
      rw [ih s ⟨hs.1, by linarith [hs.2]⟩, ih (s + ε) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  refine h2 (4 - j) j t ?_
  rwa [show b - ((4 - j : ℕ) : ℝ) * ε - j * ε = b - 4 * ε by rw [Nat.cast_sub hj]; push_cast; ring]

end Averages

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ}
  {Γ : E → E →L[ℝ] E →L[ℝ] E}

/-- In constant curvature the averages satisfy a linear equation, up to a constant. -/
theorem IsChain.exists_eq_const {J : Set ℝ} {B : Set E} {K : ℕ → ℝ × E → ℝ × E} (hK : IsChain g (J ×ˢ B) K)
    (hg : LeviCivita g Γ B) (h2 : Planar E) (hJ : IsOpen J) (hB : IsOpen B) (hBc : IsPreconnected B)
    {t : ℝ} (ht : t ∈ J)
    (hΓ : ∀ x ∈ B, DifferentiableAt ℝ Γ x) {k : ℝ}
    (hk : ∀ x ∈ B, ∀ ζ ξ η, curv Γ x ζ ξ η = k • (g x ξ η • ζ - g x ζ η • ξ)) :
    ∃ c, ∀ x ∈ B, (K 2 (t, x)).1 + k * (K 0 (t, x)).1 = c := by
  have h1 : ∀ x ∈ B, HasFDerivAt (fun x => (K 2 (t, x)).1 + k * (K 0 (t, x)).1) 0 x := fun x hx => by
    have k1 := (hK.hasFDerivAt_fst hg hJ hB (j := 2) (by omega) ht hx).add
      ((hK.hasFDerivAt_fst hg hJ hB (j := 0) (by omega) ht hx).const_mul k)
    refine k1.congr_fderiv ?_
    rw [hK.snd_eq hg h2 hJ hB ht hx (hΓ x hx) (hk x hx), map_smul, neg_smul, neg_add_cancel]
  exact hB.exists_is_const_of_fderiv_eq_zero hBc (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
    fun x hx => (h1 x hx).fderiv

/-- A box around an event on which the averages have an acceleration. -/
theorem exists_box [CompleteSpace E] {t₀ : ℝ} {x₀ : E} {V : Set (ℝ × E)} (hV : V ∈ 𝓝 (t₀, x₀)) {K : ℝ × E → ℝ × E}
    (hK : IsConformal g V K) (h0 : (fderiv ℝ K (t₀, x₀) (1, 0)).2 ≠ 0) : ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ ball x₀ ρ ⊆ V ∧ (averages (ρ / 8) K 1 (t₀, x₀)).2 ≠ 0 := by
  obtain ⟨W, hWV, hWo, hW0⟩ := _root_.mem_nhds_iff.1 hV
  set c := fderiv ℝ K (t₀, x₀) (1, 0)
  have hc : 0 < ‖c.2‖ := norm_pos_iff.2 h0
  have h2 : ∀ᶠ z in 𝓝 (t₀, x₀), ‖fderiv ℝ K z (1, 0) - c‖ ≤ ‖c.2‖ / 2 := by
    have k1 := ((hK.contDiffOn.mono hWV).continuousOn_fderiv_of_isOpen hWo le_rfl).continuousAt (hWo.mem_nhds hW0)
    have k2 := (k1.clm_apply continuousAt_const (g := fun _ => ((1 : ℝ), (0 : E)))).tendsto
    have k3 := (tendsto_iff_norm_sub_tendsto_zero.1 k2).eventually (gt_mem_nhds (half_pos hc))
    exact k3.mono fun z hz => hz.le
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hW0) h2)
  refine ⟨r / 2, half_pos hr, fun ρ hρ hρr => ?_⟩
  have hbox : Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ ball x₀ ρ ⊆ ball (t₀, x₀) r := fun z hz => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨(abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ : |z.1 - t₀| < ρ).trans (by linarith),
      (mem_ball.1 hz.2).trans (by linarith)⟩
  have hbox' : Ioo (t₀ - ρ) (t₀ + ρ) ×ˢ ball x₀ ρ ⊆ V := fun z hz => hWV (h3 (hbox hz)).1
  refine ⟨hbox', fun k => ?_⟩
  have h4 := norm_averages_one (ε := ρ / 8) (by positivity) isOpen_ball (hK.contDiffOn.mono hbox')
    (fun z hz => (h3 (hbox hz)).2) (t₀, x₀) ⟨⟨by linarith, by linarith⟩, mem_ball_self hρ⟩
  have h5 := (norm_snd_le _).trans h4
  rw [Prod.snd_sub, k, zero_sub, norm_neg] at h5
  linarith

end PhysicalMemory
