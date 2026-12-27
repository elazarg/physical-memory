module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicalMemory.Geometry.ThickSphere

/-!
# The curvature of the thick sphere is not constant

A constant curvature would be one, by the law of cosines for thin triangles with one side on the circle: the metric
agrees with the round one up to fourth order there. Then opposite points of the circle would be poles, and they are not.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

/-- The chain rule for quotients. -/
theorem tendsto_div_of_hasDerivAt {l : Filter ℝ} {f u w : ℝ → ℝ} {f' u₀ L : ℝ} (hf : HasDerivAt f f' u₀)
    (hu : Tendsto u l (𝓝 u₀)) (hL : Tendsto (fun η => (u η - u₀) / w η) l (𝓝 L)) :
    Tendsto (fun η => (f (u η) - f u₀) / w η) l (𝓝 (f' * L)) := by
  have h1 : Tendsto (fun η => dslope f u₀ (u η)) l (𝓝 f') := by
    have h := (continuousAt_dslope_same.2 hf.differentiableAt).tendsto
    rw [dslope_same, hf.deriv] at h
    exact h.comp hu
  refine (h1.mul hL).congr fun η => ?_
  rw [← sub_smul_dslope f u₀ (u η), smul_eq_mul]; ring

theorem tendsto_cos_sub_one : Tendsto (fun η : ℝ => (Real.cos η - 1) / η ^ 2) (𝓝[>] 0) (𝓝 (-(1 / 2))) := by
  have h1 : Tendsto (fun η : ℝ => (Real.sin (η / 2) - Real.sin 0) / η) (𝓝[>] 0) (𝓝 (Real.cos 0 * (1 / 2))) := by
    refine tendsto_div_of_hasDerivAt (u := fun η => η / 2) (Real.hasDerivAt_sin 0)
      ((by fun_prop : Continuous fun η : ℝ => η / 2).tendsto' 0 0 (by simp) |>.mono_left nhdsWithin_le_nhds) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : (0 : ℝ) < η := hη
    field_simp; ring
  have h2 := (h1.pow 2).const_mul (-2)
  rw [Real.cos_zero] at h2
  refine (h2.congr fun η => ?_).trans_eq (by norm_num)
  have h3 : Real.cos η = 1 - 2 * Real.sin (η / 2) ^ 2 := by
    have := Real.cos_two_mul (η / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sq'] at this
    linarith
  rw [h3, Real.sin_zero, sub_zero, div_pow]; ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : ℂ →ₗᵢ[ℝ] V}

namespace ThickSphere

variable {a : ℝ} {X : Type} [MetricSpace X] {Y : X ≃ UnitSphere V} (H : ThickSphere J a X Y)

include H

/-- The law of cosines for a thin triangle on the circle. -/
theorem sn_mul_cos {k r : ℝ} (hL : LawOfCosines X k r) {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ (J z) N = 0) {ρ : ℝ}
    (h0 : 0 < ρ) (hr : ρ < r) (hρ : ρ < Real.pi / 2) : sn k ρ * Real.cos ρ = cs k ρ * Real.sin ρ := by
  have hpi := Real.pi_pos
  have ha := H.pos
  have h1 : ‖J 1‖ = 1 := by simp
  have h2 : ‖J Complex.I‖ = 1 := by simp
  have h3 : inner ℝ (J 1) (J Complex.I) = 0 := (inner_plane_plane J 1 Complex.I).trans (by simp)
  let c (t : ℝ) : UnitSphere V := circle h1 h2 h3 t
  let p (t : ℝ) : UnitSphere V := circle h1 hN (h 1) t
  let C (t : ℝ) : X := Y.symm (c t)
  let P (t : ℝ) : X := Y.symm (p t)
  have hsin : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have tc : ∀ t, transverse J (c t).val = 0 := fun t => by
    change transverse J (Real.cos t • J 1 + Real.sin t • J Complex.I) = 0
    rw [← J.map_smul, ← J.map_smul, ← map_add, transverse_plane]
  have tp : ∀ t, transverse J (p t).val = |Real.sin t| := fun t => transverse_circle J hN h 1 _ _
  have e0 : p 0 = c 0 := UnitSphere.ext (by simp [p, c, circle])
  -- the sides on the round sphere
  let A (η : ℝ) : ℝ := Real.arccos (Real.cos η * Real.cos ρ)
  have hA : ∀ η t, |t| = ρ → dist (p η) (c t) = A η := fun η t ht => by
    refine UnitSphere.dist_eq_of_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _) ?_
    have k1 : |Real.cos η * Real.cos ρ| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)
    rw [Real.cos_arccos (abs_le.1 k1).1 (abs_le.1 k1).2, ← ht, Real.cos_abs]
    change inner ℝ (Real.cos η • J 1 + Real.sin η • N) (Real.cos t • J 1 + Real.sin t • J Complex.I) = _
    have n1 : ∀ z, inner ℝ N (J z) = 0 := fun z => by rw [real_inner_comm, h]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h3, n1,
      real_inner_self_eq_norm_sq, h1]
    ring
  have lim0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have tA : Tendsto A (𝓝[>] 0) (𝓝 ρ) := by
    refine (Continuous.tendsto' ?_ 0 ρ ?_).mono_left nhdsWithin_le_nhds
    · exact Real.continuous_arccos.comp (by fun_prop)
    · simp only [A, Real.cos_zero, one_mul]; exact Real.arccos_cos h0.le (by linarith)
  have dA : Tendsto (fun η => (A η - ρ) / η ^ 2) (𝓝[>] 0) (𝓝 (Real.cos ρ / (2 * Real.sin ρ))) := by
    have k0 : Real.cos ρ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
      rwa [Real.cos_zero] at this
    have k1 : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩
    have k2 := tendsto_div_of_hasDerivAt (l := 𝓝[>] 0) (w := fun η => η ^ 2)
      (u := fun η => Real.cos η * Real.cos ρ) (L := -(1 / 2) * Real.cos ρ)
      (Real.hasDerivAt_arccos (by linarith : Real.cos ρ ≠ -1) k0.ne)
      ((by fun_prop : Continuous fun η : ℝ => Real.cos η * Real.cos ρ).tendsto' 0 _ (by simp)
        |>.mono_left nhdsWithin_le_nhds)
      ((tendsto_cos_sub_one.mul_const (Real.cos ρ)).congr fun η => by ring)
    rw [Real.arccos_cos h0.le (by linarith), ← Real.sin_sq, Real.sqrt_sq hsin.le] at k2
    refine k2.trans_eq ?_
    congr 1; field_simp
  -- the same limit for the space
  have dD : ∀ t, |t| = ρ → Tendsto (fun η => dist (P η) (C t)) (𝓝[>] 0) (𝓝 ρ) ∧
      Tendsto (fun η => (dist (P η) (C t) - ρ) / η ^ 2) (𝓝[>] 0) (𝓝 (Real.cos ρ / (2 * Real.sin ρ))) := fun t ht => by
    have tS : Tendsto (fun η => Real.sin (A η)) (𝓝[>] 0) (𝓝 (Real.sin ρ)) :=
      (Real.continuous_sin.tendsto ρ).comp tA
    have bound : ∀ᶠ η in 𝓝[>] (0 : ℝ), A η ≤ dist (P η) (C t) ∧
        dist (P η) (C t) - A η ≤ a * Real.pi * η ^ 4 / Real.sin (A η) ^ 4 := by
      filter_upwards [tS.eventually (lt_mem_nhds hsin), self_mem_nhdsWithin] with η k1 k2
      have k2 : (0 : ℝ) < η := k2
      have k3 := H.le_dist (P η) (C t)
      simp only [P, C, Y.apply_symm_apply, hA η t ht] at k3
      refine ⟨k3, ?_⟩
      have k4 := H.dist_le_of_sin (p := p η) (q := c t) (by rwa [hA η t ht])
      rw [hA η t ht, tc, tp, add_zero, div_pow] at k4
      have k5 : |Real.sin η| ^ 4 ≤ η ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans_eq (abs_of_pos k2)) 4
      calc dist (P η) (C t) - A η ≤ a * (|Real.sin η| ^ 4 / Real.sin (A η) ^ 4) * A η := by linarith
        _ ≤ a * (η ^ 4 / Real.sin (A η) ^ 4) * Real.pi := by
          gcongr
          · exact Real.arccos_nonneg _
          · exact Real.arccos_le_pi _
        _ = _ := by ring
    have z : ∀ n : ℕ, n ≠ 0 → Tendsto (fun η : ℝ => a * Real.pi * η ^ n / Real.sin (A η) ^ 4) (𝓝[>] 0) (𝓝 0) :=
      fun n hn => by
        have := ((lim0.pow n).const_mul (a * Real.pi)).div (tS.pow 4) (by positivity)
        rw [zero_pow hn, mul_zero, zero_div] at this
        exact this
    refine ⟨?_, ?_⟩
    · have := squeeze_zero' (bound.mono fun η h => sub_nonneg.2 h.1) (bound.mono fun η h => h.2) (z 4 (by norm_num))
      simpa using this.add tA
    · have k : Tendsto (fun η => (dist (P η) (C t) - A η) / η ^ 2) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' (bound.mono fun η h => div_nonneg (sub_nonneg.2 h.1) (sq_nonneg _)) ?_ (z 2 two_ne_zero)
        filter_upwards [bound, self_mem_nhdsWithin] with η k1 k2
        have k2 : (0 : ℝ) < η := k2
        rw [div_le_iff₀ (by positivity)]
        exact k1.2.trans_eq (by ring)
      have := k.add dA
      rw [zero_add] at this
      exact this.congr fun η => by ring
  -- the height
  have hm : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ dist (P η) (C 0) ∧ dist (P η) (C 0) ≤ (1 + a * η ^ 4) * η := by
    filter_upwards [Ioo_mem_nhdsGT hpi] with η hη
    have k0 : ∀ s ∈ Icc 0 η, ∀ t ∈ Icc 0 η, dist (p s) (p t) = |t - s| := fun s hs t ht =>
      PhysicalMemory.dist_circle _ _ _ (abs_le.2 ⟨by linarith [hs.2, ht.1, hη.2], by linarith [hs.1, ht.2, hη.2]⟩)
    have k1 := H.le_dist (P η) (C 0)
    simp only [P, C, Y.apply_symm_apply, ← e0] at k1
    rw [dist_comm, k0 0 ⟨le_rfl, hη.1.le⟩ η ⟨hη.1.le, le_rfl⟩, sub_zero, abs_of_pos hη.1] at k1
    have k2 := H.dist_le (c := p) hη.1.le k0 (θ := η) fun t ht => by
      rw [tp]; exact Real.abs_sin_le_abs.trans (by rw [abs_of_nonneg ht.1]; exact ht.2)
    refine ⟨?_, ?_⟩
    · simp only [P, C, ← e0]; exact k1
    · simp only [P, C, ← e0]; rw [dist_comm]; exact k2
  have tm : Tendsto (fun η => dist (P η) (C 0) / η) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ)))
      (h := fun η => 1 + a * η ^ 4) ?_ ?_ ?_
    · exact ((by fun_prop : Continuous fun η : ℝ => 1 + a * η ^ 4).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [hm, self_mem_nhdsWithin] with η k1 k2
      rw [le_div_iff₀ k2, one_mul]; exact k1.1
    · filter_upwards [hm, self_mem_nhdsWithin] with η k1 k2
      rw [div_le_iff₀ k2]; exact k1.2
  have tm0 : Tendsto (fun η => dist (P η) (C 0)) (𝓝[>] 0) (𝓝 0) := by
    have := tm.mul lim0
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact div_mul_cancel₀ _ (ne_of_gt hη)
  have dm : Tendsto (fun η => vs k (dist (P η) (C 0)) / η ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have k1 := tendsto_div_of_hasDerivAt (l := 𝓝[>] 0) (w := fun η => η) (u := fun η => dist (P η) (C 0) / 2)
      (L := 1 / 2) (hasDerivAt_sn (k := k) 0) (by simpa using tm0.div_const 2)
      ((tm.div_const 2).congr fun η => by ring)
    have k2 := (k1.pow 2).const_mul 2
    rw [cs_zero] at k2
    refine (k2.congr fun η => ?_).trans_eq (by norm_num)
    rw [vs_eq_sq, sn_zero, sub_zero, div_pow]; ring
  have dv : ∀ t, |t| = ρ → Tendsto (fun η => (vs k (dist (P η) (C t)) - vs k ρ) / η ^ 2) (𝓝[>] 0)
      (𝓝 (sn k ρ * (Real.cos ρ / (2 * Real.sin ρ)))) := fun t ht =>
    tendsto_div_of_hasDerivAt (hasDerivAt_vs (k := k) ρ) (dD t ht).1 (dD t ht).2
  -- the law
  have hray : IsRay C (-ρ) ρ := fun s hs t ht =>
    H.dist_circle (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩) h1 h2 h3
  have law : ∀ᶠ η in 𝓝[>] (0 : ℝ), (vs k (dist (P η) (C ρ)) - vs k ρ) / η ^ 2 +
      (vs k (dist (P η) (C (-ρ))) - vs k ρ) / η ^ 2 = 2 * cs k ρ * (vs k (dist (P η) (C 0)) / η ^ 2) := by
    filter_upwards [tm0.eventually (gt_mem_nhds (h0.trans hr))] with η hη
    obtain ⟨α, β, k1⟩ := hL (C 0) (P η) hη C (-ρ) ρ hray fun t ht => by
      rw [mem_ball, hray t ht 0 ⟨by linarith, h0.le⟩, zero_sub, abs_neg]
      exact (abs_le.2 ht).trans_lt hr
    have m1 := k1 ρ ⟨by linarith, le_rfl⟩
    have m2 := k1 (-ρ) ⟨le_rfl, by linarith⟩
    have m3 := k1 0 ⟨by linarith, h0.le⟩
    simp only [cs_zero, sn_zero, vs_zero, mul_zero, add_zero, mul_one] at m3
    rw [cs_neg, sn_neg, vs_neg] at m2
    beta_reduce at m1 m2 m3
    rw [m1, m2, m3]; ring
  have := tendsto_nhds_unique (((dv ρ (abs_of_pos h0)).add (dv (-ρ) (by rw [abs_neg, abs_of_pos h0]))).congr' law)
    (dm.const_mul (2 * cs k ρ))
  field_simp at this
  linarith

/-- If the curvature is constant, it is one. -/
theorem curvature_eq_one {k r : ℝ} (hL : LawOfCosines X k r) (hr : Short k r) {N : V} (hN : ‖N‖ = 1)
    (h : ∀ z, inner ℝ (J z) N = 0) : k = 1 := by
  have hpi := Real.pi_pos
  let ρ₀ := min r (Real.pi / 2)
  have h0 : 0 < ρ₀ := lt_min hr.1 (by positivity)
  let ρ := ρ₀ / 2
  have hρ : ρ ∈ Ioo 0 ρ₀ := ⟨by positivity, by simp only [ρ]; linarith⟩
  have h1 : (fun t => sn k t * Real.cos t - cs k t * Real.sin t) =ᶠ[𝓝 ρ] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
    exact sub_eq_zero.2 (H.sn_mul_cos hL hN h ht.1 (ht.2.trans_le (min_le_left _ _))
      (ht.2.trans_le (min_le_right _ _)))
  have hcs : HasDerivAt (cs k) (-(k * sn k ρ)) ρ := by
    have : cs k = fun t => 1 - k * vs k t := funext fun t => cs_eq t
    rw [this]; exact ((hasDerivAt_vs (k := k) ρ).const_mul k).const_sub 1
  have h2 := (((hasDerivAt_sn (k := k) ρ).mul (Real.hasDerivAt_cos ρ)).sub
    (hcs.mul (Real.hasDerivAt_sin ρ))).unique ((hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq h1)
  have h3 : (k - 1) * (sn k ρ * Real.sin ρ) = 0 := by linear_combination h2
  have h4 : 0 < sn k ρ := sn_pos (hr.mono hρ.1 (hρ.2.le.trans (min_le_left _ _)))
  have h5 : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ.1
    (by linarith [hρ.2, min_le_right r (Real.pi / 2)])
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (mul_pos h4 h5).ne')

/-- The curvature is not constant. -/
theorem not_constantSpace {k r e : ℝ} {n : ℕ} (hn : 2 ≤ n) (S : ConstantSpace X k r e n) {N : V} (hN : ‖N‖ = 1)
    (h : ∀ z, inner ℝ (J z) N = 0) : False := by
  have hpi := Real.pi_pos
  obtain rfl := H.curvature_eq_one S.law S.short hN h
  have h1 : ‖J 1‖ = 1 := by simp
  have h2 : ‖J Complex.I‖ = 1 := by simp
  have h3 : inner ℝ (J 1) (J Complex.I) = 0 := (inner_plane_plane J 1 Complex.I).trans (by simp)
  let C (t : ℝ) : X := Y.symm (circle h1 h2 h3 t)
  have hray : IsRay C 0 Real.pi := fun s hs t ht =>
    H.dist_circle (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩) h1 h2 h3
  have a5 : |Real.pi - 0| = Real.pi := by rw [sub_zero, abs_of_pos hpi]
  have d5 : dist (C 0) (C Real.pi) = Real.pi := (hray 0 ⟨le_rfl, hpi.le⟩ _ ⟨hpi.le, le_rfl⟩).trans a5
  have hd : dist (Y (C 0)) (Y (C Real.pi)) = Real.pi := by
    simp only [C, Y.apply_symm_apply]; rw [PhysicalMemory.dist_circle _ _ _ a5.le, a5]
  refine H.not_poles hN h d5 hd ?_ fun y => ?_
  · simp only [C, Y.apply_symm_apply, circle, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    exact h 1
  -- a longer geodesic through `y` arrives at the opposite point
  rcases eq_or_ne (C 0) y with rfl | hy
  · rw [dist_self, zero_add]
  have hy0 := dist_pos.2 hy
  have hyπ : dist (C 0) y ≤ Real.pi := by
    by_contra! hlt
    have := (S.twoPaths_of_long hn one_pos (x := C 0) (w := y) (by rw [Real.sqrt_one, one_mul]; exact hlt.le)).1
    rw [Real.sqrt_one, one_mul] at this
    linarith
  obtain ⟨σ, σ0, σ1, hσ⟩ := H.shortest (C 0) y
  have hσ : IsRay σ 0 (dist (C 0) y) := hσ
  obtain ⟨u, hu, hue, hle⟩ := S.exists_step hy0
  obtain ⟨G, g1, g2⟩ := S.exists_long hu hue hσ.localRay hle Real.pi
  have G0 : G 0 = C 0 := (g1 ⟨le_rfl, hy0.le⟩).trans σ0
  have Gy : G (dist (C 0) y) = y := (g1 ⟨hy0.le, le_rfl⟩).trans σ1
  have hu0 := hu.pos
  have hmeet := S.meet hn one_pos (T := Real.pi) (by rw [Real.sqrt_one, one_mul]) (by linarith : 0 < 2 * u)
    hray.localRay g2 G0.symm
  have k1 := g2.dist_le (by linarith) (s := dist (C 0) y) (t := Real.pi) ⟨hy0.le, hyπ⟩ ⟨hpi.le, le_rfl⟩ hyπ
  rw [Gy, ← hmeet] at k1
  have k2 := dist_triangle (C 0) y (C Real.pi)
  linarith

end ThickSphere

end PhysicalMemory
