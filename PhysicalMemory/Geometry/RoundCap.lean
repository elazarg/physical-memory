module

public import PhysicalMemory.Geometry.Boost
public import PhysicalMemory.Geometry.Cut
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Spaces with a round cap behind an expensive collar

The coordinates of the stereographic projection describe the unit sphere without a pole by a conformal factor `rho`.
If a space has coordinates in which its metric has the factor `rho` for `‖y‖ < 3 / 2` and a large factor for
`2 ≤ ‖y‖`, then the distances of points of the sphere joined by a shortest path in the cap are the distances in the
space. By `exists_concentrated` every finite order over the round sphere occurs over such a space.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

/-- A path that is Lipschitz close to each time is Lipschitz. -/
theorem dist_le_of_path {B : Type} [MetricSpace B] {F : ℝ → B} {L κ : ℝ} (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (h : ∀ t ∈ Icc 0 L, ∀ᶠ s in 𝓝[Icc 0 L] t, dist (F t) (F s) ≤ κ * |s - t|) : dist (F 0) (F L) ≤ κ * L := by
  have hR : ShortestPaths ℝ := fun x y => by
    rcases le_total x y with h | h
    · refine ⟨fun t => x + t, by simp, ?_, fun s _ t _ => ?_⟩
      · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
      · rw [Real.dist_eq, abs_sub_comm]; congr 1; ring
    · refine ⟨fun t => x - t, by simp, ?_, fun s _ t _ => ?_⟩
      · rw [Real.dist_eq, abs_of_nonneg (by linarith)]; ring
      · rw [Real.dist_eq]; congr 1; ring
  let P (t : ℝ) : ℝ := max 0 (min L t)
  have hP : ∀ t, P t ∈ Icc 0 L := fun t => ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩
  have hP1 : ∀ s t, |P s - P t| ≤ |s - t| := fun s t =>
    (abs_max_sub_max_le_max 0 (min L s) 0 (min L t)).trans (by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      refine (abs_min_sub_min_le_max L s L t).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have hPc : Continuous P := by fun_prop
  have h1 := dist_le_of_eventually hR (f := fun t => F (P t)) (κ := κ) (fun t => by
    have h2 : Tendsto P (𝓝 t) (𝓝[Icc 0 L] (P t)) :=
      tendsto_nhdsWithin_iff.2 ⟨hPc.tendsto t, .of_forall hP⟩
    filter_upwards [h2.eventually (h _ (hP t))] with s hs
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hκ)
    rw [Real.dist_eq, abs_sub_comm t]; exact hP1 s t) 0 L
  have e0 : P 0 = 0 := by simp [P, hL]
  have e1 : P L = L := by simp [P, hL]
  simpa only [e0, e1, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hL] using h1

theorem le_of_forall_factor {a b : ℝ} (h : ∀ κ > 1, a ≤ κ * κ * b) : a ≤ b := by
  have h1 : Tendsto (fun κ : ℝ => κ * κ * b) (𝓝[>] 1) (𝓝 (1 * 1 * b)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with κ hκ using h κ hκ)
  simpa using this

/-- A great circle through two points that are not opposite. All its points between them are combinations of the two
points with bounded coefficients. -/
theorem UnitSphere.exists_path {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q : UnitSphere V}
    (h : 0 < Real.sin (dist p q)) : ∃ c : ℝ → UnitSphere V, c 0 = p ∧ c (dist p q) = q ∧
      (∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (c s) (c t) = |t - s|) ∧
      ∀ t ∈ Icc 0 (dist p q), ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ (Real.sin (dist p q))⁻¹ ∧
        b ≤ (Real.sin (dist p q))⁻¹ ∧ (c t).val = a • p.val + b • q.val := by
  have hL := UnitSphere.dist_le_pi p q
  have hpq := UnitSphere.cos_dist p q
  set L := dist p q
  have h0 : Real.sin L ≠ 0 := h.ne'
  let v (t : ℝ) : V := ((Real.sin L)⁻¹ * Real.sin (L - t)) • p.val + ((Real.sin L)⁻¹ * Real.sin t) • q.val
  have hin : ∀ s t, inner ℝ (v s) (v t) = Real.cos (t - s) := fun s t => by
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, p.norm_eq, q.norm_eq, real_inner_comm p.val q.val]
    rw [← hpq, Real.cos_sub, Real.sin_sub, Real.sin_sub]
    field_simp
    linear_combination (-Real.sin s * Real.sin t) * Real.sin_sq_add_cos_sq L
  have hn : ∀ t, ‖v t‖ = 1 := fun t => by
    have := hin t t
    rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hi := (inv_pos.2 h).le
  refine ⟨fun t => ⟨v t, hn t⟩, UnitSphere.ext (by simp [v, h0]), UnitSphere.ext (by simp [v, h0]), fun s hs t ht => ?_,
    fun t ht => ⟨_, _, ?_, ?_, ?_, ?_, rfl⟩⟩
  · refine UnitSphere.dist_eq_of_cos (abs_nonneg _) ?_ ((hin s t).trans (Real.cos_abs _).symm)
    exact abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  · exact mul_nonneg hi (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1]))
  · exact mul_nonneg hi (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
  · exact mul_le_of_le_one_right hi (Real.sin_le_one _)
  · exact mul_le_of_le_one_right hi (Real.sin_le_one _)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conformal factor of the sphere in the coordinates of the stereographic projection. -/
noncomputable def rho (y : E) : ℝ := 2 / (1 + ‖y‖ ^ 2)

omit [InnerProductSpace ℝ E] in
theorem rho_pos (y : E) : 0 < rho y := by unfold rho; positivity

omit [InnerProductSpace ℝ E] in
theorem rho_mul (y : E) : rho y * (1 + ‖y‖ ^ 2) = 2 := by
  unfold rho; field_simp

omit [InnerProductSpace ℝ E] in
theorem continuous_rho : Continuous (rho : E → ℝ) := by
  unfold rho
  exact continuous_const.div (by fun_prop) fun y => by positivity

theorem inner_sigma (a b : E) :
    inner ℝ (WithLp.toLp 2 (rho a • a, 1 - rho a)) (WithLp.toLp 2 (rho b • b, 1 - rho b)) =
      1 - rho a * rho b * ‖b - a‖ ^ 2 / 2 := by
  rw [WithLp.prod_inner_apply, norm_sub_sq_real, real_inner_comm a b]
  simp only [real_inner_smul_left, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  linear_combination rho b / 2 * rho_mul a + rho a / 2 * rho_mul b

/-- The inverse of the stereographic projection. -/
noncomputable def sigma (y : E) : UnitSphere (WithLp 2 (E × ℝ)) where
  val := WithLp.toLp 2 (rho y • y, 1 - rho y)
  norm_eq := by
    have := inner_sigma y y
    rw [real_inner_self_eq_norm_sq, sub_self, norm_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

theorem cos_dist_sigma (a b : E) : Real.cos (dist (sigma a) (sigma b)) = 1 - rho a * rho b * ‖b - a‖ ^ 2 / 2 :=
  (UnitSphere.cos_dist _ _).trans (inner_sigma a b)

/-- The stereographic projection. -/
noncomputable def stereo (p : UnitSphere (WithLp 2 (E × ℝ))) : E := (1 - p.val.snd)⁻¹ • p.val.fst

theorem norm_fst_sq (p : UnitSphere (WithLp 2 (E × ℝ))) : ‖p.val.fst‖ ^ 2 = 1 - p.val.snd ^ 2 := by
  have := WithLp.prod_norm_sq_eq_of_L2 p.val
  rw [p.norm_eq, Real.norm_eq_abs, sq_abs] at this
  linarith

theorem norm_stereo_sq {p : UnitSphere (WithLp 2 (E × ℝ))} (h : p.val.snd < 1) :
    ‖stereo p‖ ^ 2 = (1 + p.val.snd) / (1 - p.val.snd) := by
  have h1 : 1 - p.val.snd ≠ 0 := by linarith
  rw [stereo, norm_smul, mul_pow, norm_fst_sq, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  field_simp
  ring

theorem rho_stereo {p : UnitSphere (WithLp 2 (E × ℝ))} (h : p.val.snd < 1) : rho (stereo p) = 1 - p.val.snd := by
  have h1 : 1 - p.val.snd ≠ 0 := by linarith
  rw [rho, norm_stereo_sq h]
  field_simp
  ring

theorem sigma_stereo {p : UnitSphere (WithLp 2 (E × ℝ))} (h : p.val.snd < 1) : sigma (stereo p) = p := by
  have h1 : 1 - p.val.snd ≠ 0 := by linarith
  refine UnitSphere.ext ?_
  change WithLp.toLp 2 (rho (stereo p) • stereo p, 1 - rho (stereo p)) = p.val
  rw [rho_stereo h, stereo, smul_smul, mul_inv_cancel₀ h1, one_smul, sub_sub_cancel]
  rfl

theorem norm_stereo_lt {p : UnitSphere (WithLp 2 (E × ℝ))} (h : p.val.snd < 5 / 13) : ‖stereo p‖ < 3 / 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [norm_stereo_sq (by linarith), div_lt_iff₀ (by linarith)]
  linarith

theorem continuousAt_stereo {p : UnitSphere (WithLp 2 (E × ℝ))} (h : p.val.snd < 1) : ContinuousAt stereo p := by
  have h1 : Continuous fun p : UnitSphere (WithLp 2 (E × ℝ)) => p.val.snd :=
    (WithLp.continuous_snd _ _ _).comp UnitSphere.continuous_val
  have h2 : Continuous fun p : UnitSphere (WithLp 2 (E × ℝ)) => p.val.fst :=
    (WithLp.continuous_fst _ _ _).comp UnitSphere.continuous_val
  exact ((continuousAt_const.sub h1.continuousAt).inv₀ (by simp only [Pi.sub_apply]; linarith)).smul h2.continuousAt

/-- The factor `rho` describes the distances of the sphere close to a point. -/
theorem eventually_sigma (y : E) {κ : ℝ} (hκ : 1 < κ) : ∀ᶠ a in 𝓝 y,
    rho y * ‖a - y‖ ≤ κ * dist (sigma y) (sigma a) ∧ dist (sigma y) (sigma a) ≤ κ * (rho y * ‖a - y‖) := by
  have hρ := rho_pos y
  have hκ0 : 0 < κ := by linarith
  have e1 : ∀ a, dist (sigma y) (sigma a) = Real.arccos (1 - rho y * rho a * ‖a - y‖ ^ 2 / 2) := fun a => by
    rw [← cos_dist_sigma, Real.arccos_cos dist_nonneg (UnitSphere.dist_le_pi _ _)]
  have hc : Continuous fun a => dist (sigma y) (sigma a) := by
    simp_rw [e1]
    exact Real.continuous_arccos.comp (continuous_const.sub (((continuous_const.mul continuous_rho).mul
      (by fun_prop)).div_const 2))
  have h1 : ∀ᶠ a in 𝓝 y, rho y / κ ^ 2 < rho a :=
    continuous_rho.continuousAt.eventually (lt_mem_nhds (div_lt_self hρ (one_lt_pow₀ hκ two_ne_zero)))
  have h2 : ∀ᶠ a in 𝓝 y, rho a < κ * rho y :=
    continuous_rho.continuousAt.eventually (gt_mem_nhds (by nlinarith))
  have h3 : ∀ᶠ a in 𝓝 y, dist (sigma y) (sigma a) < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have h4 : ∀ᶠ a in 𝓝 y, 1 < κ * (1 - 5 / 48 * dist (sigma y) (sigma a) ^ 2) :=
    (show Continuous fun a => κ * (1 - 5 / 48 * dist (sigma y) (sigma a) ^ 2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hκ))
  filter_upwards [h1, h2, h3, h4] with a h1 h2 h3 h4
  have h5 := cos_dist_sigma y a
  set D := dist (sigma y) (sigma a)
  set n := ‖a - y‖
  have hD : 0 ≤ D := dist_nonneg
  have hn : 0 ≤ n := norm_nonneg _
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h6 := Real.one_sub_sq_div_two_le_cos (x := D)
    rw [h5] at h6
    have h7 : rho y ≤ κ ^ 2 * rho a := by rw [div_lt_iff₀ (by positivity)] at h1; linarith
    calc (rho y * n) ^ 2 = rho y * n ^ 2 * rho y := by ring
      _ ≤ rho y * n ^ 2 * (κ ^ 2 * rho a) := by gcongr
      _ = κ ^ 2 * (rho y * rho a * n ^ 2) := by ring
      _ ≤ κ ^ 2 * D ^ 2 := by gcongr; linarith
      _ = (κ * D) ^ 2 := by ring
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h6 := (abs_le.1 (Real.cos_bound (x := D) (by rw [abs_of_nonneg hD]; exact h3.le))).2
    rw [h5, abs_of_nonneg hD] at h6
    have h7 : D ^ 2 * (1 - 5 / 48 * D ^ 2) ≤ rho y * rho a * n ^ 2 := by nlinarith
    calc D ^ 2 = D ^ 2 * 1 := by ring
      _ ≤ D ^ 2 * (κ * (1 - 5 / 48 * D ^ 2)) := by gcongr
      _ = κ * (D ^ 2 * (1 - 5 / 48 * D ^ 2)) := by ring
      _ ≤ κ * (rho y * rho a * n ^ 2) := by gcongr
      _ ≤ κ * (rho y * (κ * rho y) * n ^ 2) := by gcongr
      _ = (κ * (rho y * n)) ^ 2 := by ring

/-- A plane in the plane of the equator. -/
noncomputable def equator (j : ℂ →ₗᵢ[ℝ] E) : ℂ →ₗᵢ[ℝ] WithLp 2 (E × ℝ) where
  toFun z := WithLp.toLp 2 (j z, 0)
  map_add' z w := by rw [map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c z := by rw [map_smul, RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    exact (WithLp.prod_norm_sq_eq_of_L2 _).trans (by simp)

/-- The space `X` has coordinates `Y`, with inverse `Z`, in which its metric has the conformal factor `m`. This is
the factor of the sphere for `‖y‖ < 3 / 2`, and it is at least `s` for `2 ≤ ‖y‖`. -/
structure RoundCap (X : Type) [MetricSpace X] (s : ℝ) (Y : X → E) (Z : E → X) (m : E → ℝ) : Prop where
  shortest : ShortestPaths X
  left_inv : ∀ y ∈ ball (0 : E) 3, Y (Z y) = y
  nhds : ∀ y ∈ ball (0 : E) 3, ∀ᶠ x in 𝓝 (Z y), Z (Y x) = x
  continuousAt : ∀ y ∈ ball (0 : E) 3, ContinuousAt Y (Z y)
  isClosed : IsClosed (Z '' closedBall 0 (5 / 2))
  near : ∀ y ∈ ball (0 : E) 3, ∀ κ > 1, ∀ᶠ a in 𝓝 y,
    m y * ‖a - y‖ ≤ κ * dist (Z y) (Z a) ∧ dist (Z y) (Z a) ≤ κ * (m y * ‖a - y‖)
  round : ∀ y, ‖y‖ < 3 / 2 → m y = rho y
  rho_le : ∀ y, rho y ≤ m y
  le : ∀ y, 2 ≤ ‖y‖ → s ≤ m y

namespace RoundCap

variable {X : Type} [MetricSpace X] {s : ℝ} {Y : X → E} {Z : E → X} {m : E → ℝ} (H : RoundCap X s Y Z m)

include H

omit [InnerProductSpace ℝ E] in
theorem tendsto {y : E} (hy : y ∈ ball (0 : E) 3) : Tendsto Y (𝓝 (Z y)) (𝓝 y) := by
  have := (H.continuousAt y hy).tendsto
  rwa [H.left_inv y hy] at this

/-- The distance is at most that of the sphere, for points with a shortest path in the cap. -/
theorem dist_le {p q : UnitSphere (WithLp 2 (E × ℝ))} {c : ℝ → UnitSphere (WithLp 2 (E × ℝ))} (h0 : c 0 = p)
    (h1 : c (dist p q) = q) (hc : ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (c s) (c t) = |t - s|)
    (hcap : ∀ t ∈ Icc 0 (dist p q), (c t).val.snd < 5 / 13) : dist (Z (stereo p)) (Z (stereo q)) ≤ dist p q := by
  refine le_of_forall_factor fun κ hκ => ?_
  have hκ0 : 0 < κ := by linarith
  have h2 := dist_le_of_path (F := fun t => Z (stereo (c t))) (κ := κ * κ) (dist_nonneg (x := p) (y := q))
    (by positivity) fun t ht => ?_
  · simpa only [h0, h1] using h2
  have k1 := hcap t ht
  have k2 := norm_stereo_lt k1
  have k3 : ContinuousWithinAt c (Icc 0 (dist p q)) t := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have : Tendsto (fun s : ℝ => |t - s|) (𝓝[Icc 0 (dist p q)] t) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => |t - s|).tendsto' t 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hc s hs t ht).symm)
  have k4 : Tendsto (fun s => stereo (c s)) (𝓝[Icc 0 (dist p q)] t) (𝓝 (stereo (c t))) :=
    (continuousAt_stereo (by linarith)).tendsto.comp k3
  filter_upwards [k4.eventually (H.near (stereo (c t)) (by rw [mem_ball_zero_iff]; linarith) κ hκ),
    k4.eventually (eventually_sigma (stereo (c t)) hκ), self_mem_nhdsWithin] with s h3 h4 hs
  rw [H.round _ k2] at h3
  rw [sigma_stereo (by linarith), sigma_stereo (by linarith [hcap s hs]), hc t ht s hs] at h4
  calc _ ≤ κ * (rho (stereo (c t)) * ‖stereo (c s) - stereo (c t)‖) := h3.2
    _ ≤ κ * (κ * |s - t|) := mul_le_mul_of_nonneg_left h4.1 hκ0.le
    _ = κ * κ * |s - t| := by ring

omit [InnerProductSpace ℝ E] in
/-- How far a point is on the way through the collar. -/
theorem exists_height (hs : 0 < s) : ∃ h : X → ℝ, (∀ x z, s * |h x - h z| ≤ dist x z) ∧
    (∀ y, ‖y‖ < 2 → h (Z y) = 0) ∧ ∀ x, (∀ y, ‖y‖ < 5 / 2 → Z y ≠ x) → h x = 1 / 2 := by
  classical
  let clip (r : ℝ) : ℝ := min (max r 2) (5 / 2) - 2
  have hclip : ∀ a b, |clip a - clip b| ≤ |a - b| := fun a b => by
    simp only [clip, sub_sub_sub_cancel_right]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact abs_max_sub_max_le_abs _ _ _
  have clip0 : ∀ r, r ≤ 2 → clip r = 0 := fun r hr => by simp only [clip, max_eq_right hr]; norm_num
  have clip1 : ∀ r, 5 / 2 ≤ r → clip r = 1 / 2 := fun r hr => by
    simp only [clip]; rw [max_eq_left (by linarith), min_eq_right hr]; norm_num
  let h (x : X) : ℝ := if x ∈ Z '' closedBall 0 (5 / 2) then clip ‖Y x‖ else 1 / 2
  have hZ : ∀ y ∈ ball (0 : E) 3, h (Z y) = clip ‖y‖ := fun y hy => by
    simp only [h, H.left_inv y hy]
    split_ifs with h1
    · rfl
    · refine (clip1 _ ?_).symm
      by_contra! h2
      exact h1 ⟨y, mem_closedBall_zero_iff.2 h2.le, rfl⟩
  refine ⟨h, fun x z => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · have key : ∀ κ > 1, |s * h x - s * h z| ≤ κ * dist x z := fun κ hκ => by
      refine dist_le_of_eventually H.shortest (f := fun x => s * h x) (κ := κ) (fun x => ?_) x z
      by_cases hx : x ∈ Z '' closedBall 0 (5 / 2)
      · obtain ⟨y, hy, rfl⟩ := hx
        have hy : ‖y‖ ≤ 5 / 2 := mem_closedBall_zero_iff.1 hy
        have hy3 : y ∈ ball (0 : E) 3 := by rw [mem_ball_zero_iff]; linarith
        have t1 := H.tendsto hy3
        rcases lt_or_ge ‖y‖ 2 with h2 | h2
        · filter_upwards [H.nhds y hy3, t1.eventually (isOpen_ball.mem_nhds hy3),
            (continuous_norm.tendsto y |>.comp t1).eventually (gt_mem_nhds h2)] with z h3 h4 h5
          change ‖Y z‖ < 2 at h5
          rw [← h3, hZ y hy3, hZ _ h4, clip0 _ h2.le, clip0 _ h5.le, dist_self]
          exact mul_nonneg (by linarith) dist_nonneg
        · filter_upwards [H.nhds y hy3, t1.eventually (isOpen_ball.mem_nhds hy3),
            t1.eventually (H.near y hy3 κ hκ)] with z h3 h4 h5
          rw [h3] at h5
          nth_rewrite 1 [← h3]
          rw [hZ y hy3, hZ _ h4, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs]
          calc s * |clip ‖y‖ - clip ‖Y z‖| ≤ s * ‖Y z - y‖ := by
                gcongr
                refine (hclip _ _).trans ?_
                rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
            _ ≤ m y * ‖Y z - y‖ := by gcongr; exact H.le y h2
            _ ≤ _ := h5.1
      · filter_upwards [H.isClosed.isOpen_compl.mem_nhds hx] with z hz
        simp only [h, ite_eq_right hx, ite_eq_right hz, dist_self]
        exact mul_nonneg (by linarith) dist_nonneg
    have h1 : |s * h x - s * h z| = s * |h x - h z| := by rw [← mul_sub, abs_mul, abs_of_pos hs]
    rw [← h1]
    refine le_of_forall_factor fun κ hκ => (key (κ * κ) (by nlinarith))
  · rw [hZ y (by rw [mem_ball_zero_iff]; linarith), clip0 _ hy.le]
  · by_cases h1 : x ∈ Z '' closedBall 0 (5 / 2)
    · obtain ⟨y, hy, rfl⟩ := h1
      have hy : ‖y‖ ≤ 5 / 2 := mem_closedBall_zero_iff.1 hy
      rw [hZ y (by rw [mem_ball_zero_iff]; linarith), clip1]
      by_contra! h2
      exact hx y h2 rfl
    · exact ite_eq_right h1

/-- The distance is at least that of the sphere, since the collar is long. -/
theorem le_dist (hs : 2 * Real.pi ≤ s) {y z : E} (hy : ‖y‖ < 3 / 2) (hz : ‖z‖ < 3 / 2) :
    dist (sigma y) (sigma z) ≤ dist (Z y) (Z z) := by
  have hs0 : 0 < s := by linarith [Real.pi_pos]
  obtain ⟨h, h1, h2, h3⟩ := H.exists_height hs0
  obtain ⟨c, c0, c1, hc⟩ := H.shortest (Z y) (Z z)
  set ℓ := dist (Z y) (Z z) with hℓ
  have hℓ0 : 0 ≤ ℓ := dist_nonneg
  by_cases hin : ∀ t ∈ Icc 0 ℓ, ∃ a, ‖a‖ < 5 / 2 ∧ Z a = c t
  · refine le_of_forall_factor fun κ hκ => ?_
    have hκ0 : 0 < κ := by linarith
    have h4 := dist_le_of_path (F := fun t => sigma (Y (c t))) (κ := κ * κ) hℓ0 (by positivity) fun t ht => ?_
    · simp only [c0, c1] at h4
      rwa [H.left_inv y (by rw [mem_ball_zero_iff]; linarith), H.left_inv z (by rw [mem_ball_zero_iff]; linarith)] at h4
    obtain ⟨a, ha, hat⟩ := hin t ht
    have ha3 : a ∈ ball (0 : E) 3 := by rw [mem_ball_zero_iff]; linarith
    have k3 : Tendsto c (𝓝[Icc 0 ℓ] t) (𝓝 (Z a)) := by
      rw [hat]
      refine tendsto_iff_dist_tendsto_zero.2 ?_
      have : Tendsto (fun s : ℝ => |t - s|) (𝓝[Icc 0 ℓ] t) (𝓝 0) :=
        ((by fun_prop : Continuous fun s : ℝ => |t - s|).tendsto' t 0 (by simp)).mono_left nhdsWithin_le_nhds
      exact this.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hc s hs t ht).symm)
    have k4 := (H.tendsto ha3).comp k3
    filter_upwards [k3.eventually (H.nhds a ha3), k4.eventually (H.near a ha3 κ hκ),
      k4.eventually (eventually_sigma a hκ), self_mem_nhdsWithin] with s h5 h6 h7 hs'
    simp only [Function.comp_apply] at h6 h7
    rw [h5, hat, hc t ht s hs'] at h6
    rw [← hat, H.left_inv a ha3]
    calc _ ≤ κ * (rho a * ‖Y (c s) - a‖) := h7.2
      _ ≤ κ * (m a * ‖Y (c s) - a‖) := by gcongr; exact H.rho_le a
      _ ≤ κ * (κ * |s - t|) := mul_le_mul_of_nonneg_left h6.1 hκ0.le
      _ = κ * κ * |s - t| := by ring
  · push Not at hin
    obtain ⟨t, ht, hout⟩ := hin
    have k1 := h1 (Z y) (c t)
    rw [h2 y (by linarith), h3 (c t) hout, zero_sub, abs_neg, abs_of_pos (by norm_num), ← c0,
      hc 0 ⟨le_rfl, hℓ0⟩ t ht, sub_zero, abs_of_nonneg ht.1] at k1
    linarith [UnitSphere.dist_le_pi (sigma y) (sigma z), ht.2]

/-- The distance is that of the sphere for points close to the equator that are not almost opposite. -/
theorem dist_eq (hs : 2 * Real.pi ≤ s) {p q : UnitSphere (WithLp 2 (E × ℝ))} (h0 : 0 < Real.sin (dist p q))
    (h : |p.val.snd| + |q.val.snd| < 5 / 13 * Real.sin (dist p q)) :
    dist (Z (stereo p)) (Z (stereo q)) = dist p q := by
  have h1 : 5 / 13 * Real.sin (dist p q) ≤ 5 / 13 := by linarith [Real.sin_le_one (dist p q)]
  have hp : p.val.snd < 5 / 13 := by linarith [le_abs_self p.val.snd, abs_nonneg q.val.snd]
  have hq : q.val.snd < 5 / 13 := by linarith [le_abs_self q.val.snd, abs_nonneg p.val.snd]
  refine le_antisymm ?_ ?_
  · obtain ⟨c, c0, c1, hc, hab⟩ := UnitSphere.exists_path h0
    refine H.dist_le c0 c1 hc fun t ht => ?_
    obtain ⟨a, b, ha, hb, ha', hb', e⟩ := hab t ht
    rw [e]
    change a * p.val.snd + b * q.val.snd < 5 / 13
    set S := Real.sin (dist p q)
    have k1 : a * p.val.snd ≤ S⁻¹ * |p.val.snd| := by
      calc a * p.val.snd ≤ a * |p.val.snd| := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    have k2 : b * q.val.snd ≤ S⁻¹ * |q.val.snd| := by
      calc b * q.val.snd ≤ b * |q.val.snd| := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    calc _ ≤ S⁻¹ * (|p.val.snd| + |q.val.snd|) := by linarith
      _ < S⁻¹ * (5 / 13 * S) := by gcongr
      _ = 5 / 13 := by field_simp
  · have := H.le_dist hs (norm_stereo_lt hp) (norm_stereo_lt hq)
    rwa [sigma_stereo (by linarith), sigma_stereo (by linarith)] at this

/-- Every finite order over the sphere occurs over the space. -/
theorem ordersSubset (hs : 2 * Real.pi ≤ s) (j : ℂ →ₗᵢ[ℝ] E) : OrdersSubset (UnitSphere (WithLp 2 (E × ℝ))) X := by
  intro F _ r _ h
  obtain ⟨t, x, h1, h2, h3⟩ := exists_concentrated (equator j) h (ε := 5 / 13) (by norm_num)
  have hN : ‖WithLp.toLp 2 ((0 : E), (1 : ℝ))‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((WithLp.prod_norm_sq_eq_of_L2 _).trans (by simp))
  have h5 : ∀ e, |(x e).val.snd| ≤ transverse (equator j) (x e).val := fun e => by
    simpa [WithLp.prod_inner_apply] using abs_inner_le_transverse (equator j) hN
      (fun z => by simp [equator, WithLp.prod_inner_apply]) (x e).val
  have h4 : ∀ e f, e ≠ f → dist (Z (stereo (x e))) (Z (stereo (x f))) = dist (x e) (x f) := fun e f hef => by
    exact H.dist_eq hs (h3 e f hef).1 ((add_le_add (h5 e) (h5 f)).trans_lt (h3 e f hef).2.1)
  refine ⟨t, fun e => Z (stereo (x e)), fun e f h => ?_, fun e f h h' h'' => ?_⟩
  · have hef : e ≠ f := fun h' => irrefl_of r f (h' ▸ h)
    rw [h4 e f hef]; exact h1 e f h hef
  · rw [h4 e f h]; exact h2 e f h h' h''

/-- Opposite points of the equator have distance `π`, and two shortest paths join them. -/
theorem exists_twoPaths (hs : 2 * Real.pi ≤ s) (j : ℂ →ₗᵢ[ℝ] E) : ∃ x w : X, TwoPaths x w ∧ dist x w = Real.pi := by
  let P (z : ℂ) (hz : ‖z‖ = 1) : UnitSphere (WithLp 2 (E × ℝ)) := ⟨equator j z, by rw [(equator j).norm_map, hz]⟩
  have hsnd : ∀ z hz, (P z hz).val.snd = 0 := fun z hz => rfl
  have hin : ∀ z hz w hw, inner ℝ (P z hz).val (P w hw).val = (z * (starRingEnd ℂ) w).re := fun z hz w hw =>
    inner_plane_plane (equator j) z w
  have quarter : ∀ z hz w hw, (z * (starRingEnd ℂ) w).re = 0 →
      dist (Z (stereo (P z hz))) (Z (stereo (P w hw))) = Real.pi / 2 := fun z hz w hw h => by
    have h1 : dist (P z hz) (P w hw) = Real.pi / 2 :=
      UnitSphere.dist_eq_of_cos (by positivity) (by linarith [Real.pi_pos])
        (by rw [hin z hz w hw, h, Real.cos_pi_div_two])
    rw [H.dist_eq hs (by rw [h1, Real.sin_pi_div_two]; exact one_pos)
      (by rw [h1, Real.sin_pi_div_two, hsnd z hz, hsnd w hw]; norm_num), h1]
  have opposite : ∀ z hz w hw, (z * (starRingEnd ℂ) w).re = -1 →
      Real.pi ≤ dist (Z (stereo (P z hz))) (Z (stereo (P w hw))) := fun z hz w hw h => by
    have h1 : dist (P z hz) (P w hw) = Real.pi :=
      UnitSphere.dist_eq_of_cos Real.pi_pos.le le_rfl (by rw [hin z hz w hw, h, Real.cos_pi])
    have h2 := H.le_dist hs (norm_stereo_lt (p := P z hz) (by rw [hsnd z hz]; norm_num))
      (norm_stereo_lt (p := P w hw) (by rw [hsnd w hw]; norm_num))
    rwa [sigma_stereo (by rw [hsnd z hz]; norm_num), sigma_stereo (by rw [hsnd w hw]; norm_num), h1] at h2
  have n1 : ‖(1 : ℂ)‖ = 1 := by simp
  have n2 : ‖(-1 : ℂ)‖ = 1 := by simp
  have n3 : ‖Complex.I‖ = 1 := by simp
  have n4 : ‖-Complex.I‖ = 1 := by simp
  have d1 := quarter 1 n1 Complex.I n3 (by simp)
  have d2 := quarter 1 n1 (-Complex.I) n4 (by simp)
  have d3 := quarter Complex.I n3 (-1) n2 (by simp)
  have d4 := quarter (-Complex.I) n4 (-1) n2 (by simp)
  have d5 := opposite 1 n1 (-1) n2 (by simp)
  have d6 := opposite Complex.I n3 (-Complex.I) n4 (by simp)
  have d7 := dist_triangle (Z (stereo (P 1 n1))) (Z (stereo (P Complex.I n3))) (Z (stereo (P (-1) n2)))
  have d8 : dist (Z (stereo (P 1 n1))) (Z (stereo (P (-1) n2))) = Real.pi := by linarith
  refine ⟨_, _, ⟨Z (stereo (P Complex.I n3)), Z (stereo (P (-Complex.I) n4)), fun h => ?_, by rw [d1, d2], ?_, ?_⟩, d8⟩
  · rw [h, dist_self] at d6; linarith [Real.pi_pos]
  · rw [d1, d3, d8]; ring
  · rw [d2, d4, d8]; ring

omit [InnerProductSpace ℝ E] in
/-- There are distant points on the two sides of the collar. -/
theorem exists_far [NormedSpace ℝ E] [Nontrivial E] (hs : 0 < s) : ∃ x z : X, s / 2 ≤ dist x z := by
  obtain ⟨h, h1, h2, h3⟩ := H.exists_height hs
  obtain ⟨y, hy⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 5 / 2 by norm_num)
  refine ⟨Z y, Z 0, ?_⟩
  have h4 := h1 (Z y) (Z 0)
  rw [h2 0 (by simp), h3 (Z y) fun a ha e => ?_] at h4
  · rw [sub_zero, abs_of_pos (by norm_num)] at h4; linarith
  · have := congrArg Y e
    rw [H.left_inv a (by rw [mem_ball_zero_iff]; linarith), H.left_inv y (by rw [mem_ball_zero_iff]; linarith)] at this
    rw [this] at ha; linarith

end RoundCap

end PhysicalMemory
