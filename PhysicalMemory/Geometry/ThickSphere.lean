module

public import PhysicalMemory.Geometry.CapCurvature

/-!
# A sphere that is thicker away from a great circle

The round metric is multiplied by the square of `1 + a q ^ 4`, where `q` is the distance from the plane of a great circle
in the ambient space. All finite orders over the round sphere occur over this space too, since they occur close to the
circle, where the change of the distances is smaller than the margins. The space is not similar to the round sphere:
opposite points of the circle are not poles.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : ℂ →ₗᵢ[ℝ] V)

/-- The conformal factor. -/
noncomputable def thickness (a : ℝ) (x : V) : ℝ := 1 + a * transverse J x ^ 4

theorem transverse_nonneg (x : V) : 0 ≤ transverse J x := norm_nonneg _

theorem transverse_combination (a b : ℝ) (x y : V) :
    transverse J (a • x + b • y) ≤ |a| * transverse J x + |b| * transverse J y := by
  have h : planar J (a • x + b • y) = a • planar J x + b • planar J y := by
    apply Complex.ext <;> simp [planar, inner_add_right, real_inner_smul_right]
  have h1 : a • x + b • y - J (planar J (a • x + b • y)) =
      a • (x - J (planar J x)) + b • (y - J (planar J y)) := by
    rw [h, map_add, J.map_smul, J.map_smul]; module
  rw [transverse, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]; rfl

/-- A great circle that meets the given one at a right angle. -/
theorem transverse_circle {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ (J z) N = 0) (z : ℂ)
    (s t : ℝ) : transverse J (s • J z + t • N) = |t| := by
  have h1 : planar J (s • J z + t • N) = s • z := by
    have k : planar J N = 0 := by apply Complex.ext <;> simp [planar, h]
    have k1 : planar J (s • J z + t • N) = s • planar J (J z) + t • planar J N := by
      apply Complex.ext <;> simp [planar, inner_add_right, real_inner_smul_right]
    rw [k1, k, planar_plane, smul_zero, add_zero]
  rw [transverse, h1, J.map_smul, add_sub_cancel_left, norm_smul, hN, mul_one, Real.norm_eq_abs]

/-- What is used of the space. The map `Y` to the round sphere multiplies small distances by the inverse of the
thickness. -/
structure ThickSphere (a : ℝ) (X : Type) [MetricSpace X] (Y : X ≃ UnitSphere V) : Prop where
  pos : 0 < a
  shortest : ShortestPaths X
  continuous : Continuous Y
  continuous_symm : Continuous Y.symm
  near : ∀ x, ∀ κ > 1, ∀ᶠ y in 𝓝 x, thickness J a (Y x).val * dist (Y x) (Y y) ≤ κ * dist x y ∧
    dist x y ≤ κ * (thickness J a (Y x).val * dist (Y x) (Y y))

/-- Two shortest paths on the round sphere join opposite points only. -/
theorem UnitSphere.dist_of_twoPaths {u v : UnitSphere V} (h : TwoPaths u v) : dist u v = Real.pi := by
  obtain ⟨z, z', hne, h1, h2, h3⟩ := h
  by_contra hL
  have hL' := (UnitSphere.dist_le_pi u v).lt_of_ne hL
  have h0 : 0 < dist u v := by
    by_contra! h0
    have a1 := dist_nonneg (x := u) (y := z)
    have a2 := dist_nonneg (x := z) (y := v)
    have a3 := dist_nonneg (x := z') (y := v)
    exact hne ((dist_eq_zero.1 (by linarith : dist u z = 0)).symm.trans
      (dist_eq_zero.1 (by linarith : dist u z' = 0)))
  have hs : 0 < Real.sin (dist u v) := Real.sin_pos_of_mem_Ioo ⟨h0, hL'⟩
  -- the point is determined by the two distances
  have key : ∀ w, dist u w + dist w v = dist u v →
      w.val = (Real.sin (dist u v))⁻¹ • (Real.sin (dist w v) • u.val + Real.sin (dist u w) • v.val) := fun w hw => by
    have e1 := UnitSphere.cos_dist u w
    have e2 := UnitSphere.cos_dist w v
    have e3 := UnitSphere.cos_dist u v
    rw [← hw] at e3 hs ⊢
    set α := dist u w
    set β := dist w v
    refine sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ?_))
    rw [← real_inner_self_eq_norm_sq]
    have self : ∀ p : UnitSphere V, inner ℝ p.val p.val = 1 := fun p => by
      rw [real_inner_self_eq_norm_sq, p.norm_eq, one_pow]
    have e1' : inner ℝ w.val u.val = Real.cos α := by rw [real_inner_comm, e1]
    have e2' : inner ℝ v.val w.val = Real.cos β := by rw [real_inner_comm, e2]
    have e3' : inner ℝ v.val u.val = Real.cos (α + β) := by rw [real_inner_comm, e3]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, self, e1', e2', e3', ← e1, ← e2, ← e3]
    have hs' := hs.ne'
    have p1 := Real.sin_sq_add_cos_sq α
    have p2 := Real.sin_sq_add_cos_sq β
    rw [Real.sin_add] at hs' ⊢
    rw [Real.cos_add]
    field_simp
    have q1 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
    have q2 : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := by linarith
    ring_nf
    simp only [q1, q2]
    ring
  exact hne (UnitSphere.ext ((key z h2).trans (by
    rw [key z' h3, h1, show dist z v = dist z' v by linarith])))

/-- Opposite points of the round sphere are poles. -/
theorem UnitSphere.add_eq_of_dist {u v : UnitSphere V} (h : dist u v = Real.pi) (w : UnitSphere V) :
    dist u w + dist w v = Real.pi := by
  have h1 : v.val = -u.val := by
    have := UnitSphere.cos_dist u v
    rw [h, Real.cos_pi] at this
    exact (neg_eq_iff_eq_neg.2 ((inner_eq_neg_one_iff_of_norm_eq_one u.norm_eq v.norm_eq).1 this.symm)).symm
  rw [dist_comm u w, UnitSphere.dist_eq, UnitSphere.dist_eq, h1, InnerProductGeometry.angle_neg_right]; ring

namespace ThickSphere

variable {J} {a : ℝ} {X : Type} [MetricSpace X] {Y : X ≃ UnitSphere V} (H : ThickSphere J a X Y)

include H

theorem one_le (x : V) : 1 ≤ thickness J a x := by
  have := H.pos
  have := transverse_nonneg J x
  unfold thickness; linarith [show 0 ≤ a * transverse J x ^ 4 by positivity]

/-- The distances are at least those of the round sphere. -/
theorem le_dist (x y : X) : dist (Y x) (Y y) ≤ dist x y := by
  refine le_of_forall_factor fun κ hκ => ?_
  have hκ0 : 0 < κ := by linarith
  have h1 := dist_le_of_eventually H.shortest (f := Y) (κ := κ) (fun x => (H.near x κ hκ).mono fun y hy =>
    (le_mul_of_one_le_left dist_nonneg (H.one_le _)).trans hy.1) x y
  refine h1.trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hκ.le

/-- The distances are not much larger if the points are joined by a path close to the circle. -/
theorem dist_le {c : ℝ → UnitSphere V} {L θ : ℝ} (hL : 0 ≤ L)
    (hc : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (c s) (c t) = |t - s|) (hθ : ∀ t ∈ Icc 0 L, transverse J (c t).val ≤ θ) :
    dist (Y.symm (c 0)) (Y.symm (c L)) ≤ (1 + a * θ ^ 4) * L := by
  have ha := H.pos
  have hθ0 : 0 ≤ θ := (transverse_nonneg J _).trans (hθ 0 ⟨le_rfl, hL⟩)
  refine le_of_forall_factor fun κ hκ => ?_
  have hκ0 : 0 < κ := by linarith
  have h1 := dist_le_of_path (F := fun t => Y.symm (c t)) (κ := κ * (1 + a * θ ^ 4)) hL (by positivity) fun t ht => by
    have h2 : Tendsto (fun s => Y.symm (c s)) (𝓝[Icc 0 L] t) (𝓝 (Y.symm (c t))) := by
      refine (H.continuous_symm.tendsto _).comp (tendsto_iff_dist_tendsto_zero.2 ?_)
      have k : Tendsto (fun s : ℝ => |t - s|) (𝓝[Icc 0 L] t) (𝓝 0) :=
        ((by fun_prop : Continuous fun s : ℝ => |t - s|).tendsto' t 0 (by simp)).mono_left nhdsWithin_le_nhds
      exact k.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hc s hs t ht).symm)
    filter_upwards [h2.eventually (H.near _ κ hκ), self_mem_nhdsWithin] with s h3 hs
    have h4 := h3.2
    rw [Y.apply_symm_apply, Y.apply_symm_apply, hc t ht s hs] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    have h5 : thickness J a (c t).val ≤ 1 + a * θ ^ 4 := by
      unfold thickness
      have := pow_le_pow_left₀ (transverse_nonneg J _) (hθ t ht) 4
      linarith [mul_le_mul_of_nonneg_left this ha.le]
    gcongr
  refine h1.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hκ.le) hκ0.le

/-- The same for two points that are not opposite. -/
theorem dist_le_of_sin {p q : UnitSphere V} (h : 0 < Real.sin (dist p q)) :
    dist (Y.symm p) (Y.symm q) ≤
      (1 + a * ((transverse J p.val + transverse J q.val) / Real.sin (dist p q)) ^ 4) * dist p q := by
  obtain ⟨c, c0, c1, h1, h2⟩ := UnitSphere.exists_path h
  have := H.dist_le (c := c) (θ := (transverse J p.val + transverse J q.val) / Real.sin (dist p q)) dist_nonneg h1
    fun t ht => by
      obtain ⟨α, β, k1, k2, k3, k4, k5⟩ := h2 t ht
      rw [k5]
      refine (transverse_combination J _ _ _ _).trans ?_
      rw [abs_of_nonneg k1, abs_of_nonneg k2, add_div, div_eq_inv_mul, div_eq_inv_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right k3 (transverse_nonneg J _))
        (mul_le_mul_of_nonneg_right k4 (transverse_nonneg J _))
  rwa [c0, c1] at this

/-- Every finite order over the round sphere occurs. -/
theorem ordersSubset : OrdersSubset (UnitSphere V) X := by
  intro F _ r _ h
  have ha := H.pos
  have hpi := Real.pi_pos
  obtain ⟨t, x, h1, h2, h3⟩ := exists_concentrated J h (ε := (a * Real.pi)⁻¹) (by positivity)
  have h4 : ∀ e f, e ≠ f → dist (Y.symm (x e)) (Y.symm (x f)) <
      dist (x e) (x f) + |(|t f - t e|) - dist (x e) (x f)| := fun e f hef => by
    obtain ⟨k1, -, k2⟩ := h3 e f hef
    have k3 := H.dist_le_of_sin k1
    set L := dist (x e) (x f)
    set T := transverse J (x e).val + transverse J (x f).val
    have hL : L ≤ Real.pi := UnitSphere.dist_le_pi _ _
    have k4 : |Real.cos L - Real.cos (t f - t e)| ≤ |(|t f - t e|) - L| := by
      rw [← Real.cos_abs (t f - t e), abs_sub_comm]; exact Real.abs_cos_sub_cos_le _ _
    have k5 : a * (T / Real.sin L) ^ 4 * L < |(|t f - t e|) - L| := by
      calc a * (T / Real.sin L) ^ 4 * L ≤ a * (T / Real.sin L) ^ 4 * Real.pi := by gcongr
        _ = a * Real.pi * (T ^ 4 / Real.sin L ^ 4) := by rw [div_pow]; ring
        _ < a * Real.pi * ((a * Real.pi)⁻¹ * |Real.cos L - Real.cos (t f - t e)|) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          rw [div_lt_iff₀ (by positivity)]
          exact k2.trans_eq (by ring)
        _ = |Real.cos L - Real.cos (t f - t e)| := mul_inv_cancel_left₀ (by positivity) _
        _ ≤ _ := k4
    linarith
  refine ⟨t, fun e => Y.symm (x e), fun e f h => ?_, fun e f h h' h'' => ?_⟩
  · have hef : e ≠ f := fun h' => irrefl_of r f (h' ▸ h)
    have k1 := h1 e f h hef
    have k2 := h4 e f hef
    have k3 : |t f - t e| = t f - t e := abs_of_pos (dist_nonneg.trans_lt k1)
    rw [k3, abs_of_pos (by linarith)] at k2
    linarith
  · have := H.le_dist (Y.symm (x e)) (Y.symm (x f))
    rw [Y.apply_symm_apply, Y.apply_symm_apply] at this
    exact (h2 e f h h' h'').trans_le this

/-- The given great circle is a geodesic of the space. -/
theorem dist_circle {s t : ℝ} (hst : |t - s| ≤ Real.pi) (h1 : ‖J 1‖ = 1) (h2 : ‖J Complex.I‖ = 1)
    (h3 : inner ℝ (J 1) (J Complex.I) = 0) :
    dist (Y.symm (circle h1 h2 h3 s)) (Y.symm (circle h1 h2 h3 t)) = |t - s| := by
  wlog hle : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have h0 := PhysicalMemory.dist_circle h1 h2 h3 hst
  have hz : ∀ t, transverse J (circle h1 h2 h3 t).val = 0 := fun t => by
    change transverse J (Real.cos t • J 1 + Real.sin t • J Complex.I) = 0
    rw [← J.map_smul, ← J.map_smul, ← map_add, transverse_plane]
  refine le_antisymm ?_ ?_
  · rw [abs_of_nonneg (by linarith)] at hst ⊢
    have := H.dist_le (c := fun x => circle h1 h2 h3 (s + x)) (L := t - s) (θ := 0) (by linarith) (fun x hx y hy => ?_)
      fun x _ => (hz _).le
    · simpa using this
    · rw [PhysicalMemory.dist_circle, add_sub_add_left_eq_sub]
      rw [add_sub_add_left_eq_sub]
      exact abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  · have := H.le_dist (Y.symm (circle h1 h2 h3 s)) (Y.symm (circle h1 h2 h3 t))
    rwa [Y.apply_symm_apply, Y.apply_symm_apply, h0] at this

/-- Opposite points of the circle are not poles. -/
theorem not_poles {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ (J z) N = 0) {x w : X} (hxw : dist x w = Real.pi)
    (hxw' : dist (Y x) (Y w) = Real.pi) (hx : inner ℝ (Y x).val N = 0) (hp : ∀ y, dist x y + dist y w = dist x w) :
    False := by
  have hpi := Real.pi_pos
  have ha := H.pos
  let n : UnitSphere V := ⟨N, hN⟩
  set y := Y.symm n
  have hy : Y y = n := Y.apply_symm_apply n
  have h1 : dist (Y x) (Y y) = Real.pi / 2 := by
    rw [hy]
    exact UnitSphere.dist_eq_of_cos (by positivity) (by linarith) (by rw [Real.cos_pi_div_two]; exact hx)
  have h2 : dist x y = Real.pi / 2 := by
    have k1 := UnitSphere.add_eq_of_dist hxw' (Y y)
    have k2 := H.le_dist x y
    have k3 := H.le_dist y w
    have k4 := hp y
    linarith
  have ht : thickness J a (Y y).val = 1 + a := by
    have := transverse_circle J hN h 0 0 1
    rw [zero_smul, one_smul, zero_add, abs_one] at this
    rw [hy, thickness, this]; ring
  -- a shortest path arrives at the pole of the circle
  obtain ⟨σ, σ0, σ1, hσ⟩ := H.shortest x y
  rw [h2] at σ1 hσ
  have m1 : Real.pi / 2 ∈ Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hlim : Tendsto σ (𝓝[Ioo 0 (Real.pi / 2)] (Real.pi / 2)) (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have k : Tendsto (fun s : ℝ => |Real.pi / 2 - s|) (𝓝[Ioo 0 (Real.pi / 2)] (Real.pi / 2)) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => |Real.pi / 2 - s|).tendsto' _ 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact k.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← hσ s (Ioo_subset_Icc_self hs) _ m1, σ1])
  have : (𝓝[Ioo 0 (Real.pi / 2)] (Real.pi / 2)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT (by positivity)]; infer_instance
  obtain ⟨t, k1, k2⟩ := ((hlim.eventually (H.near y (1 + a / 2) (by linarith))).and self_mem_nhdsWithin).exists
  have mt := Ioo_subset_Icc_self k2
  have k3 := k1.1
  rw [ht, dist_comm y, ← σ1, hσ t mt _ m1, σ1, abs_of_pos (by linarith [k2.2])] at k3
  have k4 : dist (Y x) (Y (σ t)) ≤ t := by
    have := H.le_dist x (σ t)
    nth_rewrite 2 [← σ0] at this
    rwa [hσ 0 m0 t mt, sub_zero, abs_of_pos k2.1] at this
  have k5 := dist_triangle (Y x) (Y (σ t)) (Y y)
  rw [h1, dist_comm (Y (σ t))] at k5
  have k6 : 0 < Real.pi / 2 - t := by linarith [k2.2]
  have k7 : (1 + a) * (Real.pi / 2 - t) ≤ (1 + a) * dist (Y y) (Y (σ t)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_pos ha k6]

/-- The space is not similar to the round sphere. -/
theorem not_similar {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ (J z) N = 0) : ¬ Similar X (UnitSphere V) := by
  rintro ⟨c, hc, f, hf⟩
  have hpi := Real.pi_pos
  have h1 : ‖J 1‖ = 1 := by simp
  have h2 : ‖J Complex.I‖ = 1 := by simp
  have h3 : inner ℝ (J 1) (J Complex.I) = 0 := (inner_plane_plane J 1 Complex.I).trans (by simp)
  let C (t : ℝ) : X := Y.symm (circle h1 h2 h3 t)
  have hC : ∀ {s t : ℝ}, |t - s| ≤ Real.pi → dist (C s) (C t) = |t - s| := fun hst => H.dist_circle hst h1 h2 h3
  have a1 : |Real.pi / 2 - 0| = Real.pi / 2 := by rw [sub_zero, abs_of_pos (by positivity)]
  have a2 : |-(Real.pi / 2) - 0| = Real.pi / 2 := by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]
  have a3 : |Real.pi - Real.pi / 2| = Real.pi / 2 := by rw [abs_of_pos (by linarith)]; ring
  have a4 : |-Real.pi - -(Real.pi / 2)| = Real.pi / 2 := by rw [abs_of_neg (by linarith)]; ring
  have a5 : |Real.pi - 0| = Real.pi := by rw [sub_zero, abs_of_pos hpi]
  have a6 : |Real.pi / 2 - -(Real.pi / 2)| = Real.pi := by rw [abs_of_pos (by linarith)]; ring
  have e : C (-Real.pi) = C Real.pi := by simp [C, circle]
  have d1 := hC (a1.trans_le (by linarith))
  have d2 := hC (a2.trans_le (by linarith))
  have d3 := hC (a3.trans_le (by linarith))
  have d4 := hC (a4.trans_le (by linarith))
  have d5 := hC a5.le
  have d6 := hC a6.le
  rw [a1] at d1
  rw [a2] at d2
  rw [a3] at d3
  rw [a4, e] at d4
  rw [a5] at d5
  rw [a6] at d6
  have two : TwoPaths (f (C 0)) (f (C Real.pi)) := by
    refine ⟨f (C (Real.pi / 2)), f (C (-(Real.pi / 2))), fun h => ?_, by rw [hf, hf, d1, d2], ?_, ?_⟩
    · rw [← f.injective h, dist_self] at d6; linarith
    · rw [hf, hf, hf, d1, d3, d5]; ring
    · rw [hf, hf, hf, d2, d4, d5]; ring
  have k1 := UnitSphere.dist_of_twoPaths two
  have hc1 : c = 1 := by
    rw [hf, d5] at k1
    exact mul_right_cancel₀ hpi.ne' (k1.trans (one_mul _).symm)
  have hd : dist (Y (C 0)) (Y (C Real.pi)) = Real.pi := by
    simp only [C, Y.apply_symm_apply]; rw [PhysicalMemory.dist_circle _ _ _ a5.le, a5]
  refine H.not_poles hN h d5 hd ?_ fun y => ?_
  · simp only [C, Y.apply_symm_apply, circle, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    exact h 1
  · have := UnitSphere.add_eq_of_dist k1 (f y)
    rw [hf, hf, hc1, one_mul, one_mul] at this
    rw [this, d5]

end ThickSphere

end PhysicalMemory
