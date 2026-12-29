module

public import PhysicalMemory.Geometry.Sphere

/-!
# A direction that misses the target

If the ray in direction `w` does not start a shortest path to `q`, moving
a small distance along it saves strictly less than that distance, by a
uniform fraction. The argument uses a fixed sphere about the starting
point and the local law of cosines, even when `q` is a cut point.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Metric Set Filter Topology

variable {X : Type} [MetricSpace X] {k h : ℝ} {p q : X}

/-- A shortest path from inside to outside the sphere meets it. -/
private theorem crossing (hp : ShortestPaths X) {a : X} (ha : dist p a ≤ h) (hq : h ≤ dist p q) :
    ∃ z, dist p z = h ∧ dist a z + dist z q = dist a q := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := hp a q
  have hc : ContinuousOn (fun s => dist p (γ s)) (Icc 0 (dist a q)) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk (IsRay.continuousOn hγ))
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc dist_nonneg hc (show h ∈ Icc _ _ from
    ⟨by rwa [h₀], by rwa [h₁]⟩)
  refine ⟨γ s, he, ?_⟩
  have h₁' := hγ 0 ⟨le_rfl, dist_nonneg⟩ s hs
  have h₂' := hγ s hs _ ⟨dist_nonneg, le_rfl⟩
  rw [h₀, sub_zero, abs_of_nonneg hs.1] at h₁'
  rw [h₁, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h₂'
  rw [h₁', h₂', add_sub_cancel]

/-- On the sphere, either the remaining distance to the target or the
separation from the chosen endpoint has a fixed positive gap. -/
private theorem sphere_gap [CompactSpace X] (hs : Short k h) {a : X} (ha : dist p a = h)
    (hn : dist a q ≠ dist p q - h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, dist p z = h →
      ε ≤ vs k (dist a z) ∨ dist p q - h + ε ≤ dist z q := by
  let f (z : X) := vs k (dist a z) + (dist z q - (dist p q - h))
  have hf : Continuous f :=
    (contDiff_vs.continuous.comp (continuous_const.dist continuous_id)).add
      ((continuous_id.dist continuous_const).sub continuous_const)
  have hm : ∀ z, z ∈ sphere p h ↔ dist p z = h := fun z => by rw [mem_sphere, dist_comm]
  obtain ⟨z, hz, hmin⟩ := (isClosed_sphere (x := p) (ε := h)).isCompact.exists_isMinOn
    ⟨a, (hm a).2 ha⟩ hf.continuousOn
  have hz' := (hm z).1 hz
  have hzq : dist p q - h ≤ dist z q := by linarith [dist_triangle p z q]
  have hpos : 0 < f z := by
    unfold f
    by_cases he : a = z
    · subst z
      exact add_pos_of_nonneg_of_pos (vs_nonneg _) (sub_pos.mpr (hzq.lt_of_ne hn.symm))
    have hd : 0 < dist a z / 2 := half_pos (dist_pos.mpr he)
    have hd' : dist a z / 2 ≤ h := by linarith [dist_triangle_left a z p]
    rw [vs_eq_sq]
    have := sn_pos (hs.mono hd hd')
    exact add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr hzq)
  refine ⟨f z / 2, half_pos hpos, fun y hy => ?_⟩
  have hle : f z ≤ vs k (dist a y) + (dist y q - (dist p q - h)) := hmin ((hm y).2 hy)
  by_cases hy' : f z / 2 ≤ vs k (dist a y)
  · exact .inl hy'
  · exact .inr (by linarith)

/-- Choosing `c` small makes the derivative of the right side strictly
larger than that of the left at zero. -/
private theorem slope_gap (hs : Short k h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      (vs k (h - t + c*t) - vs k (h - t)) * sn k h < ε * sn k t := by
  have hh := sn_pos hs
  let c := min 1 (ε / (2 * sn k h ^ 2))
  have hc : c * (2 * sn k h ^ 2) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c, by unfold c; positivity, min_le_left _ _, ?_⟩
  have hd := (hasDerivAt_id' (0 : ℝ)).const_sub h
  have dh := hasDerivAt_vs (k := k) h
  have h₁ := dh.comp_of_eq 0 (hd.add ((hasDerivAt_id' (0 : ℝ)).const_mul c)) (by simp)
  have h₂ := dh.comp_of_eq 0 hd (by simp)
  have hg : HasDerivAt (fun t => ε * sn k t - (vs k (h - t + c*t) - vs k (h - t)) * sn k h)
      (ε - c * sn k h ^ 2) 0 := by
    apply (((hasDerivAt_sn (k := k) 0).const_mul ε).sub ((h₁.sub h₂).mul_const (sn k h))).congr_deriv
    rw [cs_zero]
    ring
  have hpos : 0 < ε - c * sn k h ^ 2 := by linarith
  filter_upwards [hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
    self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  simpa [smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr ht0), sub_pos] using ht

/-- The excess over radial motion is proportional to the separation
of the two endpoints, measured by the versed sine. -/
private theorem excess {D : EuclideanSpace ℝ (Fin 3) → ℝ → X} (H : Polar k p h D)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) {z : X} (hz : dist p z = h) {t : ℝ} (ht : t ∈ Icc 0 h) :
    (vs k (dist (D w t) z) - vs k (h - t)) * sn k h = vs k (dist (D w h) z) * sn k t := by
  obtain ⟨u, hu, hu'⟩ := H.surj z hz.le
  rw [hz] at hu'
  have hh : h ∈ Icc 0 h := ⟨H.pos.le, le_rfl⟩
  rw [← hu', H.third w hw u hu t ht h hh, H.third w hw u hu h hh h hh, vs_sub, third, third]
  linear_combination sn k t * sq_sn (k := k) h

/-- If the endpoint of the ray lies on no shortest path from `p` to `q`,
the distance to `q` decreases by at most a fixed fraction of the distance travelled. -/
theorem deficit [CompactSpace X] {k h : ℝ} {p q : X} {D : EuclideanSpace ℝ (Fin 3) → ℝ → X}
    (H : Polar k p h D) (hs : Short k h) (hlt : h < dist p q) (hp : ShortestPaths X)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1) (hn : dist (D w h) q ≠ dist p q - h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, dist p q - t + c*t < dist (D w t) q := by
  have radial : ∀ t ∈ Icc 0 h, dist p (D w t) = t := by
    intro t ht
    have hr := H.ray w hw 0 ⟨neg_nonpos.mpr hs.1.le, hs.1.le⟩ t
      ⟨(neg_nonpos.mpr hs.1.le).trans ht.1, ht.2⟩
    rwa [H.zero w hw, sub_zero, abs_of_nonneg ht.1] at hr
  obtain ⟨ε, hε, gap⟩ := sphere_gap hs (radial _ ⟨hs.1.le, le_rfl⟩) hn
  obtain ⟨c, hc, hc', slope⟩ := slope_gap hs hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [slope, Ioo_mem_nhdsGT hs.1, Ioo_mem_nhdsGT hε] with t hgap ht htε
  have ht' := radial t ⟨ht.1.le, ht.2.le⟩
  have hct : c*t ≤ t := mul_le_of_le_one_left ht.1.le hc'
  obtain ⟨z, hz, he⟩ := crossing hp (ht'.le.trans ht.2.le) hlt.le
  rcases gap z hz with hsep | hrem
  · have hu := hgap.trans_le (mul_le_mul_of_nonneg_right hsep (sn_pos (hs.mono ht.1 ht.2.le)).le)
    rw [← excess H hw hz ⟨ht.1.le, ht.2.le⟩, mul_lt_mul_iff_left₀ (sn_pos hs), sub_lt_sub_iff_right] at hu
    have hd : h - t + c*t < dist (D w t) z := by
      by_contra! hle
      rcases hle.eq_or_lt with heq | hlt'
      · exact hu.ne (congrArg (vs k) heq.symm)
      exact hu.not_ge (vs_strictMono dist_nonneg hlt' fun hk =>
        (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg k)).trans (hs.2 hk).le).le
    linarith [dist_triangle p z q]
  · linarith [dist_triangle p (D w t) z, htε.2]

end PhysicalMemory.RoundTest
