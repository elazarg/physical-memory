module

public import PhysicalMemory.Geometry.Regular
public import PhysicalMemory.Topology.Domain

/-!
# Rays through two points

Two different points close to `q` lie on a ray that continues on both sides. The direction of its end determines the
points on it.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

/-- Invariance of domain for vector spaces. -/
theorem image_mem_nhds_of_injOn {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (h : finrank ℝ V = finrank ℝ W) {f : V → W}
    {s : Set V} {x : V} (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s) (hf : InjOn f s) : f '' s ∈ 𝓝 (f x) := by
  let n := finrank ℝ V
  let a : V ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let b : W ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n, h])
  -- a ball in coordinates
  let k (r : ℝ) (y : Fin n → ℝ) : V := x + a.symm (r • y)
  have hk : Tendsto (fun z : Fin n → ℝ => x + a.symm z) (𝓝 0) (𝓝 x) :=
    (by fun_prop : Continuous fun z : Fin n → ℝ => x + a.symm z).tendsto' 0 x (by simp)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hk hs)
  have hks : MapsTo (k r) (closedBall 0 1) s := fun y hy => hr' (by
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hy)
  have hkc : Continuous (k r) := by fun_prop
  have hki : Function.Injective (k r) := fun y y' e =>
    smul_right_injective _ hr.ne' (a.symm.injective (add_left_cancel e))
  have h1 := image_ball_mem_nhds (f := fun y => b (f (k r y)))
    (b.continuous.comp_continuousOn (hc.comp hkc.continuousOn hks))
    fun y hy y' hy' e => hki (hf (hks hy) (hks hy') (b.injective e))
  have h2 : k r 0 = x := by simp [k]
  rw [h2] at h1
  filter_upwards [b.continuous.continuousAt.preimage_mem_nhds h1] with w hw
  obtain ⟨y, hy, e⟩ := hw
  exact ⟨_, hks hy, b.injective e⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type} [MetricSpace X]
  [ChartedSpace E X] {q : X}

namespace RayChart

variable (C : RayChart E q)

/-- Two different points close to `q` lie on a ray that continues on both sides. -/
theorem exists_through : ∃ r₁ > 0, r₁ ≤ C.r ∧ ∀ x ∈ ball q r₁, ∀ y ∈ ball q r₁, x ≠ y → ∃ σ : ℝ → X,
    IsRay σ (-(2 * r₁)) (dist x y + 2 * r₁) ∧ (∀ s ∈ Icc (-(2 * r₁)) (dist x y + 2 * r₁), σ s ∈ ball q C.r) ∧
      σ 0 = x ∧ σ (dist x y) = y ∧ dist x y < 2 * r₁ := by
  obtain ⟨r₀, h0, hray⟩ := C.exists_rayFrom
  -- the middle depends continuously on the points
  have hcq : ContinuousAt C.coord q := continuousAt_extChartAt q
  have h2 : C.e.symm (C.coord q, C.coord q) = (C.coord q, 0) := by
    have := C.segments.apply_rest
    rw [show C.coord q = extChartAt 𝓘(ℝ, E) q q from rfl, ← this, C.e.left_inv C.segments.mem_source]
  have hc : ContinuousAt
      (fun z : X × X => (extChartAt 𝓘(ℝ, E) q).symm (C.e.symm (C.coord z.1, C.coord z.2)).1) (q, q) := by
    have k1 : ContinuousAt (fun z : X × X => C.e.symm (C.coord z.1, C.coord z.2)) (q, q) := by
      refine ContinuousAt.comp (g := C.e.symm) (f := fun z : X × X => (C.coord z.1, C.coord z.2))
        (C.e.continuousAt_symm (C.near₂ _ C.center_mem _ C.center_mem)) ?_
      exact (ContinuousAt.comp (g := C.coord) (f := Prod.fst) (x := (q, q)) hcq continuousAt_fst).prodMk
        (ContinuousAt.comp (g := C.coord) (f := Prod.snd) (x := (q, q)) hcq continuousAt_snd)
    refine ContinuousAt.comp (g := (extChartAt 𝓘(ℝ, E) q).symm)
      (f := fun z : X × X => (C.e.symm (C.coord z.1, C.coord z.2)).1) ?_ k1.fst
    rw [h2]
    exact continuousAt_extChartAt_symm q
  have hq0 : (extChartAt 𝓘(ℝ, E) q).symm (C.e.symm (C.coord q, C.coord q)).1 = q := by
    rw [h2]; exact C.symm_coord C.center_mem
  have hev := hc.eventually_mem (isOpen_ball.mem_nhds (by rw [hq0]; exact mem_ball_self h0) : ball q r₀ ∈ _)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (min (r₀ / 3) C.r) ε, lt_min (lt_min (by linarith) C.r_pos) hε,
    (min_le_left _ _).trans (min_le_right _ _), fun x hx y hy hxy => ?_⟩
  set r₁ := min (min (r₀ / 3) C.r) ε
  have hr₁0 : r₁ ≤ r₀ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hxC : x ∈ ball q C.r := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hyC : y ∈ ball q C.r := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy
  have hT := C.near₂ x hxC y hyC
  change (C.coord x, C.coord y) ∈ C.e.target at hT
  have hD : dist x y < 2 * r₁ := by
    have := dist_triangle_right x y q
    rw [mem_ball] at hx hy
    linarith
  have hD0 := dist_pos.2 hxy
  set z := C.e.symm (C.coord x, C.coord y)
  have hz : z ∈ C.e.source := C.e.map_target hT
  have hez : C.e z = (C.coord x, C.coord y) := C.e.right_inv hT
  have hne : (C.e z).1 ≠ (C.e z).2 := by rw [hez]; exact fun k => hxy (C.coord_inj hxC hyC k)
  obtain ⟨γ, p, k1, k2, k3, k4⟩ := C.segments.path z hz hne
  rw [hez] at k1 k4
  simp only [C.symm_coord hxC, C.symm_coord hyC] at k1 k4
  have a0 : γ 0 = C.coord x := by
    have e1 := (k4 (-1) ⟨le_rfl, by norm_num⟩).1
    have e2 := congrArg Prod.fst (C.segments.apply z hz)
    rw [hez] at e2
    rw [← show position C.S z (-1) = C.coord x from e2.symm, e1]; congr 1; ring
  have a1 : γ (dist x y) = C.coord y := by
    have e1 := (k4 1 ⟨by norm_num, le_rfl⟩).1
    have e2 := congrArg Prod.snd (C.segments.apply z hz)
    rw [hez] at e2
    rw [← show position C.S z 1 = C.coord y from e2.symm, e1]; congr 1; ring
  obtain ⟨b1, -⟩ := C.segments.unique k1 k2 k3 (by rw [a0, a1]; exact hT)
  rw [a0, a1] at b1
  have hmid : dist x y / 2 ∈ Icc 0 (dist x y) := ⟨by linarith, by linarith⟩
  -- the middle as a point
  set m := (extChartAt 𝓘(ℝ, E) q).symm (γ (dist x y / 2))
  have hm : C.coord m = γ (dist x y / 2) := (extChartAt 𝓘(ℝ, E) q).right_inv (C.subset (k1.mem _ hmid))
  have hm0 : m ∈ ball q r₀ := by
    have := hε' (y := (x, y)) (by
      rw [Prod.dist_eq]
      exact max_lt ((mem_ball.1 hx).trans_le (min_le_right _ _)) ((mem_ball.1 hy).trans_le (min_le_right _ _)))
    simp only [b1] at this
    exact this
  have hv : C.g (C.coord m) (p (dist x y / 2)) (p (dist x y / 2)) = 1 := by
    rw [hm]; exact C.metric.speed k1 k2 k3 hmid
  obtain ⟨c1, c2, c3, c4, -⟩ := hray m hm0 r₀ h0 le_rfl _ hv
  set ρ := C.rayFrom m r₀ (p (dist x y / 2))
  have hsub : ∀ s ∈ Icc (0 - dist x y / 2) (0 + dist x y / 2), s ∈ Icc (-r₀) r₀ := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨d1, d2⟩ := C.symm_middle (σ := ρ) (τ := 0) (half_pos hD0) (c1.mono (by linarith) (by linarith))
    fun s hs => c2 s (hsub s hs)
  rw [c3, c4, hm, ← b1] at d2
  have d3 := congrArg C.e d2
  rw [C.e.right_inv d1, hez] at d3
  have l1 : ρ (0 - dist x y / 2) = x :=
    C.coord_inj (c2 _ (hsub _ ⟨le_rfl, by linarith⟩)) hxC (congrArg Prod.fst d3)
  have l2 : ρ (0 + dist x y / 2) = y :=
    C.coord_inj (c2 _ (hsub _ ⟨by linarith, le_rfl⟩)) hyC (congrArg Prod.snd d3)
  have hsub' : ∀ s ∈ Icc (-(2 * r₁)) (dist x y + 2 * r₁), s - dist x y / 2 ∈ Icc (-r₀) r₀ := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun s => ρ (s - dist x y / 2), fun s hs t ht => ?_, fun s hs => c2 _ (hsub' s hs), l1, ?_, hD⟩
  · exact (c1 _ (hsub' s hs) _ (hsub' t ht)).trans (congrArg _ (by ring))
  · have k : dist x y - dist x y / 2 = 0 + dist x y / 2 := by ring
    exact (congrArg ρ k).trans l2

end RayChart

end PhysicalMemory
