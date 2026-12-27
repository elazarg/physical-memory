module

public import PhysicalMemory.Geometry.Poles
public import PhysicalMemory.Geometry.RoundCap

/-!
# A space with a round cap and a long collar has no constant curvature

Two great circles in the cap start at the same point and meet again at distance `π`. By the formula for two geodesics
from one point, a constant curvature is then at least one, and all distances are at most `π`. The points on the two
sides of a long collar have a larger distance.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

/-- The great circle from `a` in the direction `u`. -/
noncomputable def circle {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a u : V} (ha : ‖a‖ = 1)
    (hu : ‖u‖ = 1) (h : inner ℝ a u = 0) (t : ℝ) : UnitSphere V where
  val := Real.cos t • a + Real.sin t • u
  norm_eq := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h, norm_smul, norm_smul, ha, hu, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]

theorem dist_circle {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a u : V} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (h : inner ℝ a u = 0) {s t : ℝ} (hst : |t - s| ≤ Real.pi) :
    dist (circle ha hu h s) (circle ha hu h t) = |t - s| := by
  refine UnitSphere.dist_eq_of_cos (abs_nonneg _) hst ?_
  change inner ℝ (Real.cos s • a + Real.sin s • u) (Real.cos t • a + Real.sin t • u) = _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ha, hu, h, real_inner_comm a u]
  rw [Real.cos_abs, Real.cos_sub]; ring

namespace RoundCap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Type} [MetricSpace X] {s : ℝ} {Y : X → E}
  {Z : E → X} {m : E → ℝ} (H : RoundCap X s Y Z m)

include H

omit [InnerProductSpace ℝ E] in
theorem continuousAt_inv {y : E} (hy : y ∈ ball (0 : E) 3) : ContinuousAt Z y := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun a => 2 * (m y * ‖a - y‖))
    (.of_forall fun _ => dist_nonneg) ((H.near y hy 2 one_lt_two).mono fun a ha => (dist_comm _ _).trans_le ha.2) ?_)
  exact (by fun_prop : Continuous fun a => 2 * (m y * ‖a - y‖)).tendsto' y 0 (by simp)

/-- A great circle in the cap is a geodesic of the space. -/
theorem dist_circle (hs : 2 * Real.pi ≤ s) {a u : WithLp 2 (E × ℝ)} (ha : ‖a‖ = 1) (hu : ‖u‖ = 1)
    (h : inner ℝ a u = 0) (hcap : ∀ t, (circle ha hu h t).val.snd < 5 / 13) {t t' : ℝ} (ht : |t' - t| ≤ Real.pi) :
    dist (Z (stereo (circle ha hu h t))) (Z (stereo (circle ha hu h t'))) = |t' - t| := by
  wlog hle : t ≤ t' generalizing t t'
  · rw [dist_comm, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have h0 := PhysicalMemory.dist_circle ha hu h ht
  refine le_antisymm ?_ ?_
  · rw [← h0]
    rw [abs_of_nonneg (by linarith)] at h0 ht
    refine H.dist_le (c := fun x => circle ha hu h (t + x)) (by simp) (by rw [h0]; congr 1; ring)
      (fun x hx y hy => ?_) fun x _ => hcap _
    rw [h0] at hx hy
    rw [PhysicalMemory.dist_circle, add_sub_add_left_eq_sub]
    rw [add_sub_add_left_eq_sub]
    exact abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  · rw [← h0]
    have := H.le_dist hs (norm_stereo_lt (hcap t)) (norm_stereo_lt (hcap t'))
    rwa [sigma_stereo (by linarith [hcap t]), sigma_stereo (by linarith [hcap t'])] at this

/-- If the curvature is constant, then it is at least one. -/
theorem one_le_curvature (hs : 2 * Real.pi ≤ s) (j : ℂ →ₗᵢ[ℝ] E) {k r e : ℝ} {n : ℕ} (C : ConstantSpace X k r e n) :
    0 < k ∧ 1 ≤ √k := by
  have hpi := Real.pi_pos
  let N : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, 1)
  let a := equator j 1
  let b := equator j Complex.I
  have ha : ‖a‖ = 1 := by simp [a]
  have hb : ‖b‖ = 1 := by simp [b]
  have hN : ‖N‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((WithLp.prod_norm_sq_eq_of_L2 N).trans (by simp [N]))
  have hab : inner ℝ a b = 0 := (inner_plane_plane (equator j) 1 Complex.I).trans (by simp)
  have haN : inner ℝ a N = 0 := by simp [a, N, equator, WithLp.prod_inner_apply]
  have hbN : inner ℝ b N = 0 := by simp [b, N, equator, WithLp.prod_inner_apply]
  let u (η : ℝ) := Real.cos η • b + Real.sin η • N
  have hu : ∀ η, ‖u η‖ = 1 := fun η => (circle hb hN hbN η).norm_eq
  have hau : ∀ η, inner ℝ a (u η) = 0 := fun η => by
    simp only [u, inner_add_right, real_inner_smul_right, hab, haN]; ring
  have hsnd : ∀ η t, (circle ha (hu η) (hau η) t).val.snd = Real.sin t * Real.sin η := fun η t => by
    change Real.cos t * 0 + Real.sin t * (Real.cos η * 0 + Real.sin η * 1) = _
    ring
  let G (η t : ℝ) : X := Z (stereo (circle ha (hu η) (hau η) t))
  -- all these circles are in the cap
  have c1 : ∀ᶠ η in 𝓝 (0 : ℝ), |Real.sin η| < 5 / 13 :=
    (by fun_prop : Continuous fun η : ℝ => |Real.sin η|).continuousAt.eventually (gt_mem_nhds (by norm_num))
  have hcap : ∀ {η}, |Real.sin η| < 5 / 13 → ∀ t, (circle ha (hu η) (hau η) t).val.snd < 5 / 13 := fun {η} hη t => by
    rw [hsnd]
    calc _ ≤ |Real.sin t * Real.sin η| := le_abs_self _
      _ = |Real.sin t| * |Real.sin η| := abs_mul _ _
      _ ≤ 1 * |Real.sin η| := by gcongr; exact Real.abs_sin_le_one t
      _ < _ := by linarith
  have cap0 := hcap (η := 0) (by norm_num)
  -- and close to the first one
  have hcont : ∀ t, ContinuousAt (fun z : ℝ × ℝ => G z.1 z.2) (0, t) := fun t => by
    have k1 : Continuous fun z : ℝ × ℝ => Real.cos z.2 • a + Real.sin z.2 • u z.1 := by fun_prop
    have k2 : ContinuousAt (fun z : ℝ × ℝ => stereo (circle ha (hu z.1) (hau z.1) z.2)) (0, t) := by
      refine ((continuousAt_const.sub ((WithLp.continuous_snd _ _ _).comp k1).continuousAt).inv₀ ?_).smul
        ((WithLp.continuous_fst _ _ _).comp k1).continuousAt
      have := cap0 t
      change (1 : ℝ) - (circle ha (hu 0) (hau 0) t).val.snd ≠ 0
      linarith
    refine ContinuousAt.comp (g := Z) (H.continuousAt_inv ?_) k2
    rw [mem_ball_zero_iff]
    linarith [norm_stereo_lt (cap0 t)]
  have hr := C.short.1
  have c2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 Real.pi, dist (G η t) (G 0 t) < r / 4 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have k1 : ContinuousAt (fun z : ℝ × ℝ => dist (G z.1 z.2) (G 0 z.2)) (0, t) :=
      (hcont t).dist (ContinuousAt.comp (g := fun z : ℝ × ℝ => G z.1 z.2) (f := fun z : ℝ × ℝ => ((0 : ℝ), z.2))
        (hcont t) (by fun_prop))
    exact k1.eventually (gt_mem_nhds (by simp only [dist_self]; linarith))
  have c3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 Real.pi := Ioo_mem_nhdsGT hpi
  obtain ⟨η, h3, h1, h2⟩ := (c3.and ((c1.and c2).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h, hh, -, hle⟩ := C.exists_step hpi
  have ray : ∀ {η}, |Real.sin η| < 5 / 13 → LocalRay (G η) (2 * h) 0 Real.pi := fun hη t _ t' _ htt =>
    H.dist_circle hs ha (hu _) (hau _) (hcap hη) (htt.trans hle)
  obtain ⟨δ, hδ⟩ := exists_third C.law hh hpi hpi (ray h1) (ray (η := 0) (by norm_num))
    (by simp [G, circle]) fun t ht _ => h2 t ht
  have key : ∀ t ∈ Icc 0 Real.pi, vs k (dist (G η t) (G 0 t)) = (1 - δ) * sn k t ^ 2 := fun t ht => by
    rw [hδ t ht t ht (by simpa using hh.pos.le), third_self]
  -- they meet again
  have e1 := key Real.pi ⟨hpi.le, le_rfl⟩
  have e2 : G η Real.pi = G 0 Real.pi := by simp [G, circle]
  rw [e2, dist_self, vs_zero] at e1
  -- and are different in between
  have m2 : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have e3 := key _ m2
  have hne : 0 < dist (G η (Real.pi / 2)) (G 0 (Real.pi / 2)) := by
    refine lt_of_lt_of_le ?_ (H.le_dist hs (norm_stereo_lt (hcap h1 _)) (norm_stereo_lt (cap0 _)))
    rw [sigma_stereo (by linarith [hcap h1 (Real.pi / 2)]), sigma_stereo (by linarith [cap0 (Real.pi / 2)]), dist_pos]
    intro h4
    have h5 := congrArg (fun p : UnitSphere (WithLp 2 (E × ℝ)) => p.val.snd) h4
    simp only [hsnd, Real.sin_pi_div_two, Real.sin_zero, one_mul, mul_zero] at h5
    exact (Real.sin_pos_of_mem_Ioo h3).ne' h5
  have hvs := vs_pos (k := k) hne fun hk =>
    ((C.short.mono hne ((h2 _ m2).le.trans (by linarith))).2 hk).le
  rw [e3] at hvs
  have hδ1 : 1 - δ ≠ 0 := fun h => by rw [h, zero_mul] at hvs; exact hvs.false
  have hsn : sn k Real.pi = 0 := by
    rcases mul_eq_zero.1 e1.symm with h | h
    · exact absurd h hδ1
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
  by_contra hcon
  refine (sn_pos (k := k) ⟨hpi, fun hk => ?_⟩).ne' hsn
  have : √k < 1 := by
    by_contra! h
    exact hcon ⟨hk, h⟩
  calc √k * Real.pi < 1 * Real.pi := by gcongr
    _ = Real.pi := one_mul _

/-- If the collar is long, the curvature is not constant. -/
theorem not_constantSpace [Nontrivial E] (hs : 2 * Real.pi < s) (j : ℂ →ₗᵢ[ℝ] E) {k r e : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (C : ConstantSpace X k r e n) : False := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := H.one_le_curvature hs.le j C
  obtain ⟨x, z, h3⟩ := H.exists_far (by linarith)
  have h4 : dist x z ≤ √k * dist x z := le_mul_of_one_le_left dist_nonneg h2
  have h5 := (C.twoPaths_of_long hn h1 (by linarith)).1
  linarith

end RoundCap

end PhysicalMemory
