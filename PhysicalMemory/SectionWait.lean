module

public import PhysicalMemory.BoundedWait
public import PhysicalMemory.NormalExpansion

/-!
# Wait bounds from the curvature of one normal disk

Use the endpoints of perpendicular diameters in normal coordinates.
All four sides have the same fourth-order coefficient in their squared
length. A strict comparison of the coefficients works at every sufficiently
small scale, without any symmetry assumption on the metric.
-/

@[expose] public section

namespace PhysicalMemory.FourPoint

open Filter Topology

variable {X : Type} [MetricSpace X] {F : PlaneCoord → X} {K k : ℝ}

private theorem diameters (H : NormalDisk F) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (F (t,0)) (F (-t,0)) = 2*t ∧
      dist (F (0,t)) (F (0,-t)) = 2*t := by
  have hx : Tendsto (fun t : ℝ => (((t,0),(-t,0)) : PlaneCoord × PlaneCoord)) (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous (fun t : ℝ => (((t,0),(-t,0)) : PlaneCoord × PlaneCoord)) by
      fun_prop).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun t : ℝ => (((0,t),(0,-t)) : PlaneCoord × PlaneCoord)) (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous (fun t : ℝ => (((0,t),(0,-t)) : PlaneCoord × PlaneCoord)) by
      fun_prop).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hx.eventually H.radial, hy.eventually H.radial, self_mem_nhdsWithin]
    with t x y ht
  have tx := x (by simp [PlaneCoord.det])
  have ty := y (by simp [PlaneCoord.det])
  have tp : 0 < t := ht
  simp [excess, PlaneCoord.sq] at tx ty
  constructor <;> apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp <;> linarith

private theorem side_lt (H : NormalDisk F) (hK : Section F K) (hk : k < K)
    {s : ℝ → ℝ} (hs : Tendsto (fun t : ℝ => ((s t)^2 - 2*t^2) / t^4)
      (𝓝[>] 0) (𝓝 (-k/3))) (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (F (a*t,0)) (F (0,b*t))^2 < (s t)^2 := by
  obtain ⟨c, hc, hc₀, he⟩ := H.expand hK
  let z : ℝ → (ℝ × ℝ) × ℝ × ℝ := fun t => ((0,0),a*t,b*t)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 0) :=
    ((show Continuous z by unfold z; fun_prop).tendsto' 0 0
      (by simp [z])).mono_left nhdsWithin_le_nhds
  have lt := (hc.tendsto.comp hz).eventually_lt hs (by rw [hc₀]; linarith)
  filter_upwards [hz.eventually he, lt, self_mem_nhdsWithin] with t ht hlt ht'
  have tp : 0 < t := ht'
  have ht₄ := (lt_div_iff₀ (by positivity : 0 < t^4)).mp hlt
  simp [z, excess, PlaneCoord.sq, mul_pow, ha, hb] at ht
  simp only [Function.comp_apply, z] at ht₄
  linarith only [ht, ht₄]

/-- A section of curvature K permits the wait corresponding to any
strictly smaller comparison curvature k, for all sufficiently small t. -/
theorem section_wait [Nonempty X] (H : NormalDisk F) (hK : Section F K) (hk : k < K)
    {s : ℝ → ℝ} (hs : Tendsto (fun t : ℝ => ((s t)^2 - 2*t^2) / t^4)
      (𝓝[>] 0) (𝓝 (-k/3)))
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ s t ∧ s t ≤ 2*t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Bounded X (2*t) (4*t-2*s t) := by
  have side := side_lt H hK hk hs
  filter_upwards [diameters H, hp, side 1 1 (by norm_num) (by norm_num),
    side (-1) (-1) (by norm_num) (by norm_num), side 1 (-1) (by norm_num) (by norm_num),
    side (-1) 1 (by norm_num) (by norm_num)] with t hd h ac bx ax bc
  simp only [one_mul, neg_one_mul, sq_lt_sq₀ dist_nonneg h.1] at ac bx ax bc
  refine (bounded_iff (by linarith [h.2])).2 ⟨F (t,0), F (-t,0), F (0,t), F (0,-t),
    hd.1.le, hd.2.le, ?_, ?_⟩
  · linarith only [hd.1, hd.2, ac, bx]
  · linarith only [hd.1, hd.2, ax, bc]

end PhysicalMemory.FourPoint
