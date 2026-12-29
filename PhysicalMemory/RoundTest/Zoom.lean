module

public import PhysicalMemory.Geometry.Sphere

/-!
# Small configurations in polar coordinates

At scale `t`, follow the ray for `x` up to radius `t * ‖x‖`. The law of
cosines on two rays gives the Euclidean squared distance in the limit.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Filter Topology Set

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {X : Type}

open Classical in
/-- At the origin the ray is immaterial. -/
noncomputable def zoomDirection (x : E) : E :=
  if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x

private theorem unit_direction (x : E) : ‖zoomDirection x‖ = 1 := by
  rw [zoomDirection]
  split_ifs with hx
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem recover (x : E) : ‖x‖ • zoomDirection x = x := by
  rw [zoomDirection]
  split_ifs with hx
  · simp [hx]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

/-- Send a Euclidean configuration into a polar chart at scale `t`. -/
noncomputable def zoom (D : E → ℝ → X) (t : ℝ) (x : E) : X :=
  D (zoomDirection x) (t * ‖x‖)

theorem zoom_unit (D : E → ℝ → X) (t : ℝ) (x : E) (hx : ‖x‖ = 1) :
    zoom D t x = D x t := by
  have he := recover x
  rw [hx, one_smul] at he
  rw [zoom, he, hx, mul_one]

variable [MetricSpace X] {k h : ℝ} {p : X} {D : E → ℝ → X}

theorem zoom_zero (H : Polar k p h D) (t : ℝ) : zoom D t 0 = p := by
  rw [zoom, norm_zero, mul_zero, H.zero _ (unit_direction _)]

/-- Recover the leading term of the distance from that of its versed sine.
The divided difference has value 1 at zero, including when the two points coincide. -/
private theorem dist_limit {d : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hd : ∀ t, 0 ≤ d t)
    (hd₀ : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun t => vs k (d t) / t^2) (𝓝[>] 0) (𝓝 (a^2 / 2))) :
    Tendsto (fun t => d t / t) (𝓝[>] 0) (𝓝 a) := by
  have hs : Tendsto (fun t => dslope (sn k) 0 (d t / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h₁ := hasDerivAt_sn (k := k) 0
    have h₂ := (continuousAt_dslope_same.mpr h₁.differentiableAt).tendsto
    rw [dslope_same, h₁.deriv, cs_zero] at h₂
    exact h₂.comp (by simpa using hd₀.div_const 2 : Tendsto (fun t => d t / 2) (𝓝[>] 0) (𝓝 0))
  have ht := (hv.const_mul 2).div (hs.pow 2) (by norm_num)
  rw [one_pow, div_one, mul_div_cancel₀ _ two_ne_zero] at ht
  have hsq : Tendsto (fun t => (d t / t)^2) (𝓝[>] 0) (𝓝 (a^2)) := by
    refine ht.congr' ?_
    filter_upwards [hs.eventually_ne one_ne_zero, self_mem_nhdsWithin] with t ht ht₀
    change 0 < t at ht₀
    have he := sub_smul_dslope (sn k) 0 (d t / 2)
    rw [sn_zero, sub_zero, sub_zero, smul_eq_mul] at he
    rw [Pi.div_apply, vs_eq_sq, ← he]
    field_simp
  have hlim := hsq.sqrt
  rw [Real.sqrt_sq ha] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_sq (div_nonneg (hd t) (le_of_lt ht))

/-- Shrinking a pair in polar coordinates recovers its Euclidean distance
after division by the same factor. -/
theorem zoom_dist (H : Polar k p h D) (hs : Short k h) (x y : E) :
    Tendsto (fun t : ℝ => dist (zoom D t x) (zoom D t y) / t) (𝓝[>] 0) (𝓝 (dist x y)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr (x : E) : Tendsto (fun t : ℝ => t * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const ‖x‖
  have hm (x : E) : ∀ᶠ t in 𝓝[>] (0:ℝ), t * ‖x‖ ∈ Icc 0 h := by
    filter_upwards [(hr x).eventually_lt_const hs.1, self_mem_nhdsWithin] with t h₁ h₂
    exact ⟨mul_nonneg (le_of_lt h₂) (norm_nonneg _), h₁.le⟩
  have hz (x : E) : Tendsto (fun t => zoom D t x) (𝓝[>] 0) (𝓝 p) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ((hr x).congr' ?_)
    filter_upwards [hm x] with t ht
    rw [zoom, dist_comm, ← H.zero _ (unit_direction x), H.ray _ (unit_direction x) 0
      ⟨neg_nonpos.mpr hs.1.le, hs.1.le⟩ _ ⟨(neg_nonpos.mpr hs.1.le).trans ht.1, ht.2⟩,
      sub_zero, abs_of_nonneg ht.1]
  refine dist_limit dist_nonneg (fun _ => dist_nonneg) (by simpa using (hz x).dist (hz y)) (k := k) ?_
  have hv (x : E) : Tendsto (fun t : ℝ => vs k (t * ‖x‖) / t^2) (𝓝[>] 0) (𝓝 (‖x‖^2 / 2)) := by
    refine tendsto_vs_div ((hm x).mono fun _ h => h.1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    field_simp
  have hsn (x : E) : Tendsto (fun t : ℝ => sn k (t * ‖x‖) / t) (𝓝[>] 0) (𝓝 ‖x‖) := by
    have h₁ := (hasDerivAt_sn (k := k) (0 * ‖x‖)).comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const ‖x‖)
    simpa [smul_eq_mul, inv_mul_eq_div] using h₁.tendsto_slope_zero_right
  have hv₀ : Tendsto (fun t : ℝ => vs k (t * ‖y‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((hasDerivAt_vs (k := k) 0).continuousAt.tendsto.comp (hr y))
  have he : inner ℝ (zoomDirection x) (zoomDirection y) * ‖x‖ * ‖y‖ = inner ℝ x y := by
    calc
      _ = inner ℝ (‖x‖ • zoomDirection x) (‖y‖ • zoomDirection y) := by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      _ = _ := by rw [recover, recover]
  have hlim := (((hv x).add (hv y)).sub (((hv x).const_mul k).mul hv₀)).sub
    (((hsn x).const_mul (inner ℝ (zoomDirection x) (zoomDirection y))).mul (hsn y))
  rw [he, mul_zero, sub_zero, show ‖x‖^2 / 2 + ‖y‖^2 / 2 - inner ℝ x y = dist x y ^ 2 / 2 by
    rw [dist_eq_norm, norm_sub_sq_real]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hm x, hm y] with t hx hy
  rw [zoom, zoom, H.third _ (unit_direction x) _ (unit_direction y) _ hx _ hy, third]
  ring

end PhysicalMemory.RoundTest
