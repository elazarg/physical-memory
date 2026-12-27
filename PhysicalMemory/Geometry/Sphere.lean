module

public import PhysicalMemory.Geometry.Poles
public import PhysicalMemory.Geometry.UnitSphere
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A closed space of constant curvature with two poles is a round sphere

If all points are between two poles, all geodesics from one pole are shortest paths to the other one. Polar coordinates
at the first pole give a map from the round sphere. By the law of cosines it preserves small distances up to a factor,
and as both spaces have shortest paths, it preserves all distances up to this factor.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X] {k r e h : ℝ} {n : ℕ}

theorem cs_of_pos (hk : 0 < k) (t : ℝ) : cs k t = Real.cos (√k * t) := by simp only [cs, hk, ite_true]

theorem sn_of_pos (hk : 0 < k) (t : ℝ) : sn k t = Real.sin (√k * t) / √k := by simp only [sn, hk, ite_true]

/-- The law of cosines in terms of cosines. -/
theorem cos_of_third (hk : 0 < k) {δ s t d : ℝ} (h : vs k d = third k δ s t) : Real.cos (√k * d) =
    Real.cos (√k * s) * Real.cos (√k * t) + Real.sin (√k * s) * Real.sin (√k * t) * δ := by
  have h1 : √k ^ 2 = k := Real.sq_sqrt hk.le
  have h2 : 0 < √k := Real.sqrt_pos.2 hk
  have h3 : ∀ t, Real.sin (√k * t) = √k * sn k t := fun t => by rw [sn_of_pos hk]; field_simp
  rw [h3, h3, ← cs_of_pos hk, ← cs_of_pos hk, ← cs_of_pos hk, cs_eq, cs_eq, cs_eq, h, third]
  linear_combination (-(sn k s * sn k t * δ)) * h1

/-- The space that contains the round sphere: the axis and the directions at the pole. -/
abbrev Axial (n : ℕ) : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

theorem finrank_axial (n : ℕ) : Module.finrank ℝ (Axial n) = n + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin n))).finrank_eq, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin, add_comm]

/-- The directions at a pole are rays to the other pole. -/
structure Poles (k r h T : ℝ) (x w : X) (D : EuclideanSpace ℝ (Fin n) → ℝ → X) : Prop extends
    LongPolar k r h T x D where
  curved : 0 < k
  length : √k * T = Real.pi
  step : Step k r h
  le : 2 * h ≤ T
  ray : ∀ u, ‖u‖ = 1 → IsRay (D u) 0 T
  last : ∀ u, ‖u‖ = 1 → D u T = w
  all : ∀ y, dist x y ≤ T ∧ ∃ u, ‖u‖ = 1 ∧ D u (dist x y) = y
  inj : ∀ u, ‖u‖ = 1 → ∀ u', ‖u'‖ = 1 → ∀ t ∈ Ioo 0 T, D u t = D u' t → u = u'
  dist_le : ∀ y z : X, √k * dist y z ≤ Real.pi

theorem ConstantSpace.exists_directions (H : ConstantSpace X k r e n) (hn : 2 ≤ n) (hk : 0 < k) {x w : X}
    (hw : √k * dist x w = Real.pi) (hall : ∀ y, dist x y + dist y w = dist x w) :
    ∃ h, ∃ D : EuclideanSpace ℝ (Fin n) → ℝ → X, Poles k r h (dist x w) x w D := by
  have hk1 := Real.sqrt_pos.2 hk
  set T := dist x w with hT
  have hT0 : 0 < T := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hk1.le (not_lt.1 h)
    linarith [Real.pi_pos]
  obtain ⟨ρ₀, hρ₀, hpol⟩ := H.polar x
  obtain ⟨h, hs, hh, hle⟩ := H.exists_step (lt_min hρ₀ hT0)
  obtain ⟨b1, b2⟩ := le_min_iff.1 hle
  have h0 := hs.pos
  obtain ⟨D₀, P⟩ := hpol (2 * h) (by linarith) b1
  obtain ⟨D, L⟩ := H.exists_longPolar hs hh P b2
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have mT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have last : ∀ u, ‖u‖ = 1 → D u T = w := fun u hu => by
    obtain ⟨G, G0, G1, hG⟩ := H.shortest x w
    have hG : IsRay G 0 T := hG
    have := H.meet hn hk hw (by linarith : 0 < 2 * h) (L.path u hu) hG.localRay ((L.zero u hu).trans G0.symm)
    exact this.trans G1
  have ray : ∀ u, ‖u‖ = 1 → IsRay (D u) 0 T := fun u hu => by
    have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → dist (D u s) (D u t) = t - s := fun s hs t ht hst => by
      have k1 := (L.path u hu).dist_le (by linarith) m0 hs hs.1
      have k2 := (L.path u hu).dist_le (by linarith) hs ht hst
      have k3 := (L.path u hu).dist_le (by linarith) ht mT ht.2
      rw [L.zero u hu] at k1
      rw [last u hu] at k3
      have k4 := dist_triangle4 x (D u s) (D u t) w
      linarith
    intro s hs t ht
    rcases le_total s t with h | h
    · rw [key s hs t ht h, abs_of_nonneg (by linarith)]
    · rw [dist_comm, key t ht s hs h, abs_of_nonpos (by linarith)]; ring
  refine ⟨h, D, L, hk, hw, hs, b2, ray, last, fun y => ?_, fun u hu u' hu' t ht heq => ?_, fun y z => ?_⟩
  · have hy := hall y
    obtain ⟨σ₁, a0, a1, ha⟩ := H.shortest x y
    obtain ⟨σ, c0, c1, c2, hσ⟩ := H.shortest.exists_extension hy.symm a0 a1 ha
    have hσ : IsRay σ 0 T := hσ
    obtain ⟨u, hu, h1⟩ := L.surj σ T (by linarith) le_rfl hσ.localRay c0
    have m : dist x y ∈ Icc 0 T := ⟨dist_nonneg, by linarith [dist_nonneg (x := y) (y := w)]⟩
    exact ⟨m.2, u, hu, (h1 m).symm.trans ((c2 ⟨dist_nonneg, le_rfl⟩).trans a1)⟩
  · -- the point is not the last one, so there is one path to it
    have mt : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have d1 : ∀ u, ‖u‖ = 1 → ∀ s ∈ Icc 0 T, dist x (D u s) = s ∧ dist (D u s) (D u t) = |t - s| ∧
        dist (D u s) w = T - s := fun u hu s hs => by
      have k1 := ray u hu 0 m0 s hs
      have k2 := ray u hu s hs T mT
      rw [L.zero u hu, sub_zero, abs_of_nonneg hs.1] at k1
      rw [last u hu, abs_of_nonneg (by linarith [hs.2])] at k2
      exact ⟨k1, ray u hu s hs t mt, k2⟩
    have hu1 : ¬ TwoPaths x (D u t) := by
      obtain ⟨k1, -, k2⟩ := d1 u hu t mt
      exact H.not_twoPaths (w := w) (dist_pos.1 (by rw [k2]; linarith [ht.2])) (by rw [k1, k2, ← hT]; ring)
    have hτ : 0 < min t h := lt_min ht.1 h0
    have mτ : min t h ∈ Icc 0 T := ⟨hτ.le, (min_le_left _ _).trans mt.2⟩
    have hτt := min_le_left t h
    have e1 : D u (min t h) = D u' (min t h) := by
      by_contra hne
      obtain ⟨k1, k2, -⟩ := d1 u hu _ mτ
      obtain ⟨k1', k2', -⟩ := d1 u' hu' _ mτ
      obtain ⟨k3, -, -⟩ := d1 u hu t mt
      rw [← heq] at k2'
      rw [abs_of_nonneg (sub_nonneg.2 hτt)] at k2 k2'
      exact hu1 ⟨_, _, hne, k1.trans k1'.symm, by rw [k1, k2, k3]; ring, by rw [k1', k2', k3]; ring⟩
    have e2 := L.early u hu u' hu' _ ⟨hτ.le, min_le_right _ _⟩ _ ⟨hτ.le, min_le_right _ _⟩
    rw [e1, dist_self, vs_zero, third_self] at e2
    have e3 := hs.sn_ne hτ (by linarith [min_le_right t h])
    have e4 := (mul_eq_zero.1 e2.symm).resolve_right (pow_ne_zero 2 e3)
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hu').1 (by linarith)
  · rcases le_total Real.pi (√k * dist y z) with h1 | h1
    · exact (H.twoPaths_of_long hn hk h1).1.le
    · exact h1

namespace Poles

variable {T : ℝ} {x w : X} {D : EuclideanSpace ℝ (Fin n) → ℝ → X}

/-- The distance from the pole. -/
noncomputable def time (k : ℝ) (p : UnitSphere (Axial n)) : ℝ := Real.arccos p.val.fst / √k

open Classical in
/-- The direction at the pole. For the poles themselves it is some unit vector `u₀`. -/
noncomputable def direction (u₀ : EuclideanSpace ℝ (Fin n)) (p : UnitSphere (Axial n)) : EuclideanSpace ℝ (Fin n) :=
  if p.val.snd = 0 then u₀ else ‖p.val.snd‖⁻¹ • p.val.snd

/-- Polar coordinates. -/
noncomputable def polar (k : ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (D : EuclideanSpace ℝ (Fin n) → ℝ → X)
    (p : UnitSphere (Axial n)) : X := D (direction u₀ p) (time k p)

variable {u₀ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1)

include hu₀ in
theorem norm_direction (p : UnitSphere (Axial n)) : ‖direction u₀ p‖ = 1 := by
  rw [direction]
  split_ifs with h
  · exact hu₀
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem sq_add_sq (p : UnitSphere (Axial n)) : p.val.fst ^ 2 + ‖p.val.snd‖ ^ 2 = 1 := by
  have := WithLp.prod_norm_sq_eq_of_L2 p.val
  rw [p.norm_eq, one_pow, Real.norm_eq_abs, sq_abs] at this
  exact this.symm

variable (P : Poles k r h T x w D)

include P

theorem time_mem (p : UnitSphere (Axial n)) : time k p ∈ Icc 0 T := by
  have hk := Real.sqrt_pos.2 P.curved
  refine ⟨div_nonneg (Real.arccos_nonneg _) hk.le, ?_⟩
  rw [time, div_le_iff₀ hk, mul_comm, P.length]
  exact Real.arccos_le_pi _

theorem coords (p : UnitSphere (Axial n)) : p.val.fst = Real.cos (√k * time k p) ∧
    p.val.snd = Real.sin (√k * time k p) • direction u₀ p := by
  have hk := Real.sqrt_pos.2 P.curved
  have h1 : √k * time k p = Real.arccos p.val.fst := by rw [time]; field_simp
  have h2 := sq_add_sq p
  have h3 : p.val.fst ^ 2 ≤ 1 := by linarith [sq_nonneg ‖p.val.snd‖]
  obtain ⟨h4, h5⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h3)
  have h6 : Real.sin (Real.arccos p.val.fst) = ‖p.val.snd‖ := by
    rw [Real.sin_arccos, show 1 - p.val.fst ^ 2 = ‖p.val.snd‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, Real.cos_arccos h4 h5, h6, direction]
  refine ⟨rfl, ?_⟩
  split_ifs with h
  · rw [h, norm_zero, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem inner_eq (p q : UnitSphere (Axial n)) : inner ℝ p.val q.val =
    Real.cos (√k * time k p) * Real.cos (√k * time k q) + Real.sin (√k * time k p) * Real.sin (√k * time k q) *
      inner ℝ (direction u₀ p) (direction u₀ q) := by
  obtain ⟨h1, h2⟩ := P.coords (u₀ := u₀) p
  obtain ⟨h3, h4⟩ := P.coords (u₀ := u₀) q
  have : inner ℝ p.val q.val = inner ℝ p.val.fst q.val.fst + inner ℝ p.val.snd q.val.snd := rfl
  rw [this, h2, h4, real_inner_smul_left, real_inner_smul_right, h1, h3]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem time_eq {p : UnitSphere (Axial n)} {t : ℝ} (ht : t ∈ Icc 0 T) (h : p.val.fst = Real.cos (√k * t)) :
    time k p = t := by
  have hk := Real.sqrt_pos.2 P.curved
  rw [time, h, Real.arccos_cos (mul_nonneg hk.le ht.1) (by rw [← P.length]; exact mul_le_mul_of_nonneg_left ht.2 hk.le)]
  field_simp

/-- The sine vanishes only at the poles. -/
theorem sin_pos {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < Real.sin (√k * t) := by
  have hk := Real.sqrt_pos.2 P.curved
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hk ht.1) (by rw [← P.length]; exact mul_lt_mul_of_pos_left ht.2 hk)

theorem eq_end {t : ℝ} (ht : t ∈ Icc 0 T) (h : Real.sin (√k * t) = 0) : t = 0 ∨ t = T := by
  by_contra hne
  push Not at hne
  exact (P.sin_pos ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩).ne' h

theorem eq_of_end {t : ℝ} (h : t = 0 ∨ t = T) {u u' : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    D u t = D u' t := by
  rcases h with rfl | rfl
  · rw [P.zero u hu, P.zero u' hu']
  · rw [P.last u hu, P.last u' hu']

include hu₀

theorem dist_pole (p : UnitSphere (Axial n)) : dist x (polar k u₀ D p) = time k p := by
  have m := P.time_mem p
  have hu := norm_direction hu₀ p
  have := P.ray _ hu 0 ⟨le_rfl, m.1.trans m.2⟩ _ m
  rwa [P.zero _ hu, sub_zero, abs_of_nonneg m.1] at this

theorem injective : Function.Injective (polar k u₀ D) := fun p q h => by
  have ht : time k p = time k q := by rw [← P.dist_pole hu₀, ← P.dist_pole hu₀, h]
  obtain ⟨h1, h2⟩ := P.coords (u₀ := u₀) p
  obtain ⟨h3, h4⟩ := P.coords (u₀ := u₀) q
  have hfst : p.val.fst = q.val.fst := by rw [h1, h3, ht]
  have hsnd : p.val.snd = q.val.snd := by
    rw [h2, h4, ht]
    by_cases hs : Real.sin (√k * time k q) = 0
    · rw [hs, zero_smul, zero_smul]
    · have m := P.time_mem q
      have m' : time k q ∈ Ioo 0 T := by
        refine ⟨m.1.lt_of_ne fun e => hs (by rw [← e, mul_zero, Real.sin_zero]), m.2.lt_of_ne fun e => hs ?_⟩
        rw [e, P.length, Real.sin_pi]
      rw [polar, polar, ht] at h
      rw [P.inj _ (norm_direction hu₀ p) _ (norm_direction hu₀ q) _ m' h]
  exact UnitSphere.ext (WithLp.ofLp_injective 2 (Prod.ext hfst hsnd))

theorem surjective : Function.Surjective (polar k u₀ D) := fun y => by
  obtain ⟨h1, u, hu, h2⟩ := P.all y
  set t := dist x y
  have mt : t ∈ Icc 0 T := ⟨dist_nonneg, h1⟩
  let v : Axial n := WithLp.toLp 2 (Real.cos (√k * t), Real.sin (√k * t) • u)
  have hv : ‖v‖ = 1 := by
    have := WithLp.prod_norm_sq_eq_of_L2 v
    rw [show v.fst = Real.cos (√k * t) from rfl, show v.snd = Real.sin (√k * t) • u from rfl, norm_smul, hu, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  let p : UnitSphere (Axial n) := ⟨v, hv⟩
  have ht : time k p = t := P.time_eq mt rfl
  have hd := norm_direction hu₀ p
  refine ⟨p, ?_⟩
  rw [polar, ht]
  by_cases hs : Real.sin (√k * t) = 0
  · rw [P.eq_of_end (P.eq_end mt hs) hd hu, h2]
  · have h3 := (P.coords (u₀ := u₀) p).2
    rw [ht, show p.val.snd = Real.sin (√k * t) • u from rfl] at h3
    rw [← smul_right_injective _ hs h3, h2]

/-- Small distances are preserved, up to the factor `√k`. -/
theorem eventually_dist (p : UnitSphere (Axial n)) :
    ∀ᶠ q in 𝓝 p, dist p q = √k * dist (polar k u₀ D p) (polar k u₀ D q) := by
  have hk := Real.sqrt_pos.2 P.curved
  have mp := P.time_mem p
  have hp := norm_direction hu₀ p
  by_cases hs : p.val.snd = 0
  · -- a pole
    have hsin : Real.sin (√k * time k p) = 0 := by
      have := (P.coords (u₀ := u₀) p).2
      rw [hs] at this
      exact (smul_eq_zero.1 this.symm).resolve_right (norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero))
    refine .of_forall fun q => UnitSphere.dist_eq_of_cos (mul_nonneg hk.le dist_nonneg) (P.dist_le _ _) ?_
    rw [polar, polar, P.eq_of_end (P.eq_end mp hsin) hp (norm_direction hu₀ q),
      P.ray _ (norm_direction hu₀ q) _ mp _ (P.time_mem q), P.inner_eq (u₀ := u₀), hsin, zero_mul, zero_mul, add_zero,
      ← abs_of_pos hk, ← abs_mul, Real.cos_abs, abs_of_pos hk, mul_sub, Real.cos_sub, hsin, mul_zero, add_zero,
      mul_comm]
  · -- another point
    have c0 : Continuous fun q : UnitSphere (Axial n) => WithLp.ofLp q.val :=
      (WithLp.prod_continuous_ofLp 2 _ _).comp UnitSphere.continuous_val
    have c1 : Continuous fun q : UnitSphere (Axial n) => q.val.fst := continuous_fst.comp c0
    have c2 : Continuous fun q : UnitSphere (Axial n) => q.val.snd := continuous_snd.comp c0
    have c3 : ContinuousAt (time k) p := ((Real.continuous_arccos.comp c1).div_const _).continuousAt
    have c4 : ContinuousAt (direction u₀) p := by
      have h1 : ContinuousAt (fun q : UnitSphere (Axial n) => ‖q.val.snd‖⁻¹ • q.val.snd) p :=
        (c2.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hs)).smul c2.continuousAt
      refine h1.congr ?_
      filter_upwards [c2.continuousAt.eventually_ne hs] with q hq
      rw [direction, ite_eq_right hq]
    filter_upwards [c4.eventually (P.third _ hp), Metric.continuousAt_iff'.1 c3 h P.step.pos] with q h1 h2
    have h3 := h1 (norm_direction hu₀ q) _ mp _ (P.time_mem q) (by
      rw [abs_sub_comm, ← Real.dist_eq]; exact h2.le)
    refine UnitSphere.dist_eq_of_cos (mul_nonneg hk.le dist_nonneg) (P.dist_le _ _) ?_
    rw [P.inner_eq (u₀ := u₀), polar, polar, cos_of_third P.curved h3]

theorem similar (hX : ShortestPaths X) (hn : 1 ≤ n) : Similar X (UnitSphere (Axial n)) := by
  have hk := Real.sqrt_pos.2 P.curved
  have hloc := P.eventually_dist hu₀
  have hc : Continuous (polar k u₀ D) := continuous_iff_continuousAt.2 fun p => by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have h1 : Tendsto (fun q => dist p q / √k) (𝓝 p) (𝓝 0) :=
      (by fun_prop : Continuous fun q => dist p q / √k).tendsto' _ _ (by simp)
    refine h1.congr' ((hloc p).mono fun q hq => ?_)
    rw [hq, mul_div_cancel_left₀ _ hk.ne']; exact dist_comm _ _
  let E := Equiv.ofBijective _ ⟨P.injective hu₀, P.surjective hu₀⟩
  let Φ : UnitSphere (Axial n) ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := E) hc
  have hΦ : ∀ p, Φ p = polar k u₀ D p := fun p => rfl
  have hdim : Module.finrank ℝ (Axial n) = n + 1 := finrank_axial n
  have hV : ShortestPaths (UnitSphere (Axial n)) :=
    UnitSphere.shortestPaths fun v => UnitSphere.exists_orthogonal (by omega) v
  -- both directions
  have h1 : ∀ p q, dist (Φ p) (Φ q) ≤ (√k)⁻¹ * dist p q := dist_le_of_eventually hV fun p =>
    (hloc p).mono fun q hq => le_of_eq (by rw [hq, hΦ, hΦ, inv_mul_cancel_left₀ hk.ne'])
  have h2 : ∀ y z, dist (Φ.symm y) (Φ.symm z) ≤ √k * dist y z := dist_le_of_eventually hX fun y => by
    filter_upwards [(Φ.symm.continuous.tendsto y).eventually (hloc (Φ.symm y))] with z hz
    rw [hz, ← hΦ, ← hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply]
  refine ⟨√k, hk, Φ.symm.toEquiv, fun y z => (h2 y z).antisymm ?_⟩
  have h3 := h1 (Φ.symm y) (Φ.symm z)
  rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at h3
  calc √k * dist y z ≤ √k * ((√k)⁻¹ * dist (Φ.symm y) (Φ.symm z)) := mul_le_mul_of_nonneg_left h3 hk.le
    _ = dist (Φ.symm y) (Φ.symm z) := mul_inv_cancel_left₀ hk.ne' _

end Poles

theorem Similar.trans {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] (h : Similar X Y)
    (h' : Similar Y Z) : Similar X Z := by
  obtain ⟨c, hc, f, hf⟩ := h
  obtain ⟨c', hc', f', hf'⟩ := h'
  exact ⟨c' * c, mul_pos hc' hc, f.trans f', fun x y => by
    rw [Equiv.trans_apply, Equiv.trans_apply, hf', hf, mul_assoc]⟩

/-- A closed space of constant curvature for which one of the two alternatives holds is a round sphere. -/
theorem ConstantSpace.similar_sphere (H : ConstantSpace X k r e n) (hn : 2 ≤ n) {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) (h : (∃ x ∈ U, ∃ w ≠ x, ∀ y, dist x y + dist y w = dist x w) ∨ SumsHaveMaxima U) :
    Similar X (UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) := by
  obtain ⟨hk, x, w, hw, hall⟩ := H.exists_poles hn hU hne h
  obtain ⟨h, D, P⟩ := H.exists_directions hn hk hw hall
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (zero_le_one (α := ℝ))
  exact (P.similar hu₀ H.shortest (by omega)).trans
    (UnitSphere.similar ((finrank_axial n).trans finrank_euclideanSpace_fin.symm))

end PhysicalMemory
