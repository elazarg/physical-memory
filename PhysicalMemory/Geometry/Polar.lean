module

public import PhysicalMemory.Geometry.Distant

/-!
# Polar coordinates

The short rays from a point `x` of a Riemannian manifold correspond to the unit vectors of a Euclidean space. If the law
of cosines holds in small balls, the angle between two rays is the angle between these vectors.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

open scoped Manifold ContDiff

namespace PhysicalMemory

open Set Filter Topology Metric Bundle

variable {k r e h : ℝ}

theorem vs_eq_sq (t : ℝ) : vs k t = 2 * sn k (t / 2) ^ 2 := by
  have h1 := vs_add (k := k) (t / 2) (t / 2)
  have h2 := sq_sn (k := k) (t / 2)
  rw [add_halves] at h1
  rw [h1]; linear_combination -h2

/-- The versed sine of a distance that grows linearly. -/
theorem tendsto_vs_div {d : ℝ → ℝ} {c : ℝ} (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ d s)
    (hd : Tendsto (fun s => d s ^ 2 / s ^ 2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s => vs k (d s) / s ^ 2) (𝓝[>] 0) (𝓝 (c / 2)) := by
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have h1 : Tendsto (fun s => d s / s) (𝓝[>] 0) (𝓝 √c) := by
    refine ((Real.continuous_sqrt.tendsto c).comp hd).congr' ?_
    filter_upwards [h0, hpos] with s h1 h2
    rw [Function.comp_apply, ← div_pow, Real.sqrt_sq (by positivity)]
  have hc : 0 ≤ c := ge_of_tendsto hd (.of_forall fun s => by positivity)
  have h2 : Tendsto (fun s => d s / 2) (𝓝[>] 0) (𝓝 0) := by
    have := (h1.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (continuous_id.tendsto (0 : ℝ)))).div_const 2
    simp only [id, mul_zero, zero_div] at this
    refine this.congr' ?_
    filter_upwards [hpos] with s hs
    rw [div_mul_cancel₀ _ hs.ne']
  have h3 := (hasDerivAt_sn (k := k) 0).isLittleO
  simp only [sn_zero, sub_zero, cs_zero, smul_eq_mul, mul_one] at h3
  have h4 : Tendsto (fun s => sn k (d s / 2) / s) (𝓝[>] 0) (𝓝 (√c / 2)) := by
    have k1 : (fun s => sn k (d s / 2) - d s / 2) =o[𝓝[>] 0] fun s => d s / 2 := h3.comp_tendsto h2
    have k2 : (fun s => d s / 2) =O[𝓝[>] 0] fun s : ℝ => s :=
      (Asymptotics.isBigO_of_div_tendsto_nhds (by filter_upwards [hpos] with s hs h; exact absurd h hs.ne') _
        ((h1.div_const 2).congr fun s => by simp only [Pi.div_apply]; ring))
    have k3 := ((k1.trans_isBigO k2).tendsto_div_nhds_zero).add (h1.div_const 2)
    rw [zero_add] at k3
    refine k3.congr fun s => ?_
    ring
  have h5 := (h4.pow 2).const_mul 2
  have h6 : 2 * (√c / 2) ^ 2 = c / 2 := by rw [div_pow, Real.sq_sqrt hc]; ring
  rw [h6] at h5
  refine h5.congr fun s => ?_
  rw [vs_eq_sq]; ring

theorem tendsto_clm_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {l : Filter ι} {f : ι → E →L[ℝ] F} {g : ι → E} {f₀ : E →L[ℝ] F} {g₀ : E}
    (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) : Tendsto (fun i => f i (g i)) l (𝓝 (f₀ g₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)

/-- Rays from `x` of length `ρ` in all directions, for the unit vectors of `F`. -/
structure Polar {X : Type} [MetricSpace X] (k : ℝ) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : X)
    (ρ : ℝ) (D : F → ℝ → X) : Prop where
  pos : 0 < ρ
  ray : ∀ u, ‖u‖ = 1 → IsRay (D u) (-ρ) ρ
  zero : ∀ u, ‖u‖ = 1 → D u 0 = x
  surj : ∀ y, dist x y ≤ ρ → ∃ u, ‖u‖ = 1 ∧ D u (dist x y) = y
  third : ∀ u, ‖u‖ = 1 → ∀ u', ‖u'‖ = 1 → ∀ s ∈ Icc 0 ρ, ∀ t ∈ Icc 0 ρ,
    vs k (dist (D u s) (D u' t)) = third k (inner ℝ u u') s t

namespace RayChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type} [MetricSpace X]
  [ChartedSpace E X] {q : X} (C : RayChart E q)

/-- The distance between two rays from one point grows with the length of the difference of the velocities. -/
theorem tendsto_dist_sq {σ σ' : ℝ → X} {ρ : ℝ} (hρ : 0 < ρ) (hσ : IsRay σ (-ρ) ρ) (hσ' : IsRay σ' (-ρ) ρ)
    (hm : ∀ s ∈ Icc (-ρ) ρ, σ s ∈ ball q C.r) (hm' : ∀ s ∈ Icc (-ρ) ρ, σ' s ∈ ball q C.r) (h0 : σ 0 = q)
    (h0' : σ' 0 = q) : Tendsto (fun s => dist (σ s) (σ' s) ^ 2 / s ^ 2) (𝓝[>] 0)
      (𝓝 (C.g (C.coord q) (C.velocity σ' 0 - C.velocity σ 0) (C.velocity σ' 0 - C.velocity σ 0))) := by
  have m0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have d1 := C.hasDerivAt_ray hσ hm m0
  have d2 := C.hasDerivAt_ray hσ' hm' m0
  set v := C.velocity σ' 0 - C.velocity σ 0
  let a (s : ℝ) : E := C.coord (σ s)
  let b (s : ℝ) : E := C.coord (σ' s)
  have hab : a 0 = C.coord q ∧ b 0 = C.coord q := ⟨by simp only [a, h0], by simp only [b, h0']⟩
  have t1 : Tendsto (fun s => s⁻¹ • (b s - a s)) (𝓝[>] 0) (𝓝 v) := by
    have := (d2.sub d1).tendsto_slope_zero_right
    refine this.congr fun s => ?_
    simp only [zero_add, Pi.sub_apply, h0, h0', sub_self, sub_zero, a, b]
  have t2 : Tendsto a (𝓝[>] 0) (𝓝 (C.coord q)) := by
    have := d1.continuousAt.tendsto
    simp only [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hx : C.coord q ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R := (C.near q C.center_mem).2
  have t3 : Tendsto (fun s => C.g (a s)) (𝓝[>] 0) (𝓝 (C.g (C.coord q))) :=
    ((C.metric.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).tendsto).comp t2
  have t4 : Tendsto (fun s => C.g (a s) (s⁻¹ • (b s - a s)) (s⁻¹ • (b s - a s))) (𝓝[>] 0)
      (𝓝 (C.g (C.coord q) v v)) := tendsto_clm_apply (tendsto_clm_apply t3 t1) t1
  have t5 : Tendsto (fun s : ℝ => C.K * ‖s⁻¹ • (b s - a s)‖ ^ 3 * s) (𝓝[>] 0) (𝓝 0) := by
    have := ((t1.norm.pow 3).const_mul C.K).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (continuous_id.tendsto (0 : ℝ)))
    simpa using this
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  have t6 : Tendsto (fun s => dist (σ s) (σ' s) ^ 2 / s ^ 2 -
      C.g (a s) (s⁻¹ • (b s - a s)) (s⁻¹ • (b s - a s))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t5
    filter_upwards [hev] with s hs
    have ms : s ∈ Icc (-ρ) ρ := ⟨by linarith [hs.1], hs.2.le⟩
    have k1 := C.metric.near (a s) (C.near _ (hm s ms)).2 (b s) (C.near _ (hm' s ms)).2
    simp only [a, b, C.symm_coord (hm s ms), C.symm_coord (hm' s ms)] at k1
    have hs0 := hs.1
    simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, a, b]
    rw [abs_inv, abs_of_pos hs0, show dist (σ s) (σ' s) ^ 2 / s ^ 2 - s⁻¹ * (s⁻¹ * C.g (C.coord (σ s))
      (C.coord (σ' s) - C.coord (σ s)) (C.coord (σ' s) - C.coord (σ s))) = (dist (σ s) (σ' s) ^ 2 -
      C.g (C.coord (σ s)) (C.coord (σ' s) - C.coord (σ s)) (C.coord (σ' s) - C.coord (σ s))) / s ^ 2 by field_simp,
      abs_div, abs_of_pos (by positivity : 0 < s ^ 2), div_le_iff₀ (by positivity)]
    refine k1.trans (le_of_eq ?_)
    field_simp
  simpa using t6.add t4

/-- Polar coordinates at a point of a space with a law of cosines. -/
theorem exists_polar [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] (hg : IsForm q C.g)
    (H : Homogeneous X k r e) (hr : 0 < r) (hk : 0 < k → √k * r < Real.pi) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (hn0 : 0 < n) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ D : EuclideanSpace ℝ (Fin n) → ℝ → X, Polar k q ρ D := by
  obtain ⟨r₀, hr₀, h1⟩ := C.exists_ray
  have hx : C.coord q ∈ (extChartAt 𝓘(ℝ, E) q).target := C.subset (C.near q C.center_mem).2
  obtain ⟨A, hA⟩ := hg.frame (C.coord q) hx n hn
  -- the frame preserves scalar products
  have hA2 : ∀ u v, C.g (C.coord q) (A u) (A v) = inner ℝ u v := fun u v => by
    have k1 := hA (u + v)
    have k2 := hg.symm (C.coord q) (A u) (A v)
    rw [map_add, map_add, map_add, add_apply, add_apply, hA, hA, ← k2,
      norm_add_sq_real] at k1
    linarith
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu => by
    have := hA u
    rw [hu, map_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this.symm)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).1 hinj
  have he := H.pos
  refine ⟨min (min r₀ (e / 2)) (min (r / 16) (C.r / 2)), lt_min (lt_min hr₀ (by linarith))
    (lt_min (by linarith) (by linarith [C.r_pos])), fun ρ hρ hρ' => ?_⟩
  simp only [le_min_iff] at hρ'
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hρ'
  have unit : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → C.g (C.coord q) (A u) (A u) = 1 := fun u hu => by
    rw [hA, hu, one_pow]
  refine ⟨fun u => C.ray ρ (A u), hρ, fun u hu => (h1 ρ hρ b1 _ (unit u hu)).1,
    fun u hu => (h1 ρ hρ b1 _ (unit u hu)).2.2.1, fun y hy => ?_, fun u hu u' hu' => ?_⟩
  · rcases eq_or_ne q y with rfl | hne
    · have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      obtain ⟨u, hu⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (zero_le_one (α := ℝ))
      exact ⟨u, hu, by rw [dist_self]; exact (h1 ρ hρ b1 _ (unit u hu)).2.2.1⟩
    · obtain ⟨σ, hσ, σ0, σ1⟩ := H.extend q y hne (by linarith)
      have hσ : IsRay σ (0 - ρ) (0 + ρ) := hσ.mono (by linarith) (by linarith [dist_nonneg (x := q) (y := y)])
      have hm : ∀ s ∈ Icc (0 - ρ) (0 + ρ), σ s ∈ ball q C.r := fun s hs => by
        have k1 := hσ 0 ⟨by linarith, by linarith⟩ s hs
        have k2 : |s - 0| ≤ ρ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [σ0] at k1
        rw [mem_ball', k1]
        linarith [C.r_pos]
      obtain ⟨u, hu⟩ := hsurj (C.velocity σ 0)
      have k1 := C.speed_ray hσ hm (t := 0) ⟨by linarith, by linarith⟩
      have hu1 : ‖u‖ = 1 := by
        rw [σ0, ← hu, hA] at k1
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 k1
      obtain ⟨c1, c2, c3, c4, -⟩ := h1 ρ hρ b1 _ (unit u hu1)
      refine ⟨u, hu1, ?_⟩
      have k2 := C.eq_of_velocity_eq (τ := 0) (r := ρ) (by simpa using c1) hσ (by simpa using c2) hm (c3.trans σ0.symm)
        (c4.trans hu)
      exact (k2 ⟨by linarith [dist_nonneg (x := q) (y := y)], by linarith⟩).trans σ1
  · obtain ⟨c1, c2, c3, c4, -⟩ := h1 ρ hρ b1 _ (unit u hu)
    obtain ⟨c1', c2', c3', c4', -⟩ := h1 ρ hρ b1 _ (unit u' hu')
    have m0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ.le⟩
    have hs : Step k r ρ := ⟨hρ, by linarith, hr, hk⟩
    obtain ⟨δ, hδ⟩ := exists_third H.law hs hρ hρ (c1.mono (by linarith) le_rfl).localRay
      (c1'.mono (by linarith) le_rfl).localRay (c3.trans c3'.symm) fun s hs _ => by
        have ms : s ∈ Icc (-ρ) ρ := ⟨by linarith [hs.1], hs.2⟩
        have k1 := dist_triangle_left (C.ray ρ (A u) s) (C.ray ρ (A u') s) q
        have k2 := c1 0 m0 s ms
        have k3 := c1' 0 m0 s ms
        rw [c3, sub_zero, abs_of_nonneg hs.1] at k2
        rw [c3', sub_zero, abs_of_nonneg hs.1] at k3
        rw [k2, k3] at k1
        linarith [hs.2]
    -- compare the distances at small times
    have t1 := tendsto_vs_div (k := k) (.of_forall fun s => dist_nonneg) (C.tendsto_dist_sq hρ c1 c1' c2 c2' c3 c3')
    have t2 : Tendsto (fun s => vs k (dist (C.ray ρ (A u) s) (C.ray ρ (A u') s)) / s ^ 2) (𝓝[>] 0)
        (𝓝 ((1 - δ) * 1 ^ 2)) := by
      have k1 := (hasDerivAt_sn (k := k) 0).tendsto_slope_zero_right
      simp only [zero_add, sn_zero, sub_zero, cs_zero, smul_eq_mul] at k1
      refine ((k1.pow 2).const_mul (1 - δ)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
      rw [hδ s ⟨hs.1.le, hs.2.le⟩ s ⟨hs.1.le, hs.2.le⟩ (by simp [hρ.le]), third_self]
      ring
    have k1 := tendsto_nhds_unique t1 t2
    rw [c4, c4', ← map_sub, hA, norm_sub_sq_real, hu, hu', real_inner_comm] at k1
    have k2 : δ = inner ℝ u u' := by linarith
    intro s hs t ht
    rw [← k2]
    exact hδ s hs t ht (abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)

end RayChart

end PhysicalMemory
