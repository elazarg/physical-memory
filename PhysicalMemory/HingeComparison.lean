module

public import PhysicalMemory.BendWeighted
public import PhysicalMemory.LoopSeventeenComplete
public import PhysicalMemory.Geometry.Rays

/-!
# Nonnegative comparison and the weighted obstruction

Divide the three segments from o by the same small factor. Alexandrov
comparison shrinks no side by more than this factor. In one chart, the
squared lengths differ from a single Euclidean model by at most a cubic
error. The weighted comparison follows after dividing by the square of
the factor and taking the limit.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Bundle Manifold
open scoped ContDiff

/-- Alexandrov comparison from below with curvature zero. Every point m
dividing a shortest path from a to c is at least as far from u as the
corresponding point of the Euclidean comparison triangle. -/
def CBBZeroComparison (X : Type) [MetricSpace X] : Prop :=
  ∀ a c : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ m : X, Divides a c t m → ∀ u : X,
    (1-t) * dist a u ^ 2 + t * dist c u ^ 2 - t*(1-t) * dist a c ^ 2 ≤ dist m u ^ 2

variable {X : Type} [MetricSpace X]

/-- Compare two segments after shortening them in the same proportion. -/
theorem CBBZeroComparison.radial (hc : CBBZeroComparison X) {o A B a b : X}
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : Divides o A t a) (hb : Divides o B t b) :
    t^2 * dist A B ^ 2 ≤ dist a b ^ 2 := by
  have h₁ := hc o B t ht ht' b hb A
  have h₂ := hc o A t ht ht' a ha b
  rw [dist_comm B A, dist_comm b A] at h₁
  rw [hb.1] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ ht, h₂]

namespace Bend

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  {o : X} (C : RayChart E o)

/-- Use the form frozen at the centre throughout the ball. The size of
the error is uniform in both endpoints. -/
private theorem chart_error {s : ℝ} (hs : 0 < s) (hr : s < C.r)
    {x y : X} (hx : dist o x ≤ s) (hy : dist o y ≤ s) :
    |dist x y ^ 2 - C.g (C.coord o) (C.coord y - C.coord x) (C.coord y - C.coord x)| ≤
      128 * C.K^4 * s^3 := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.metric.one_le
  have close (z : X) (hz : dist o z ≤ s) : z ∈ ball o C.r := mem_ball'.mpr (hz.trans_lt hr)
  have bound (u v : X) (hu : dist o u ≤ s) (hv : dist o v ≤ s) :
      ‖C.coord v - C.coord u‖ ≤ 4 * C.K * s := by
    have hd := C.metric.norm_le (C.near u (close u hu)).2 (C.near v (close v hv)).2 dist_nonneg
    change ‖C.coord v - C.coord u‖ ≤ 2 * C.K * dist
      ((extChartAt 𝓘(ℝ, E) o).symm (C.coord u)) ((extChartAt 𝓘(ℝ, E) o).symm (C.coord v)) at hd
    rw [C.symm_coord (close u hu), C.symm_coord (close v hv)] at hd
    refine hd.trans ?_
    have h₁ := (dist_triangle_left u v o).trans (add_le_add hu hv)
    linarith only [mul_le_mul_of_nonneg_left h₁ hK]
  have hxy := bound x y hx hy
  have h₁ := C.metric.near (C.coord x) (C.near _ (close x hx)).2 (C.coord y) (C.near _ (close y hy)).2
  rw [C.symm_coord (close x hx), C.symm_coord (close y hy)] at h₁
  have h₂ := C.metric.norm_sub_le (x := C.coord x) (y := C.coord o)
    (C.near _ (close x hx)).2 (C.near _ C.center_mem).2
  have h₃ := abs_apply_le_of_le
    (h₂.trans (mul_le_mul_of_nonneg_left (bound o x (by simpa using hs.le) hx) hK)) hxy hxy
  simp only [sub_apply] at h₃
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 3) hK)
  exact (abs_sub_le _ (C.g (C.coord x) (C.coord y - C.coord x) (C.coord y - C.coord x)) _).trans
    ((add_le_add h₄ h₃).trans_eq (by ring))

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

private theorem chart_weighted (hg : IsForm o C.g) {s : ℝ} (hs : 0 < s) (hr : s < C.r)
    {a b c : X} (ha : dist o a ≤ s) (hb : dist o b ≤ s) (hc : dist o c ≤ s) :
    4*dist a b^2 + 4*dist b c^2 + 16*dist c a^2 ≤
      9*(4*dist o a^2 + dist o b^2 + 4*dist o c^2) + 105 * (128 * C.K^4 * s^3) := by
  let f (x : X) := chartDeriv o (C.coord o) (C.coord x)
  have err {x y : X} (hx : dist o x ≤ s) (hy : dist o y ≤ s) :
      |dist x y ^ 2 - dist (f x) (f y) ^ 2| ≤ 128 * C.K^4 * s^3 := by
    have h := chart_error C hs hr hx hy
    have heq : chartDeriv o (C.coord o) (C.coord y - C.coord x) = f y - f x :=
      (chartDeriv o (C.coord o)).map_sub (C.coord y) (C.coord x)
    rw [hg.eq_inner, real_inner_self_eq_norm_sq, heq] at h
    rw [dist_comm (f x), dist_eq_norm]
    exact h
  have ho : dist o o ≤ s := by simpa using hs.le
  have h := weighted_inner _ (f o) (f a) (f b) (f c)
  rw [dist_comm (f a) (f o), dist_comm (f b) (f o), dist_comm (f c) (f o)] at h
  linarith only [h, (abs_le.mp (err ha hb)).2, (abs_le.mp (err hb hc)).2,
    (abs_le.mp (err hc ha)).2, (abs_le.mp (err ho ha)).1, (abs_le.mp (err ho hb)).1,
    (abs_le.mp (err ho hc)).1]

end Chart

/-- On a complete Riemannian manifold with Alexandrov comparison from
below at curvature zero, the 55-operation test faces the weighted obstruction. -/
theorem weighted_of_cbb {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    (hX : IsCompleteRiemannian d X) (hc : CBBZeroComparison X) : Weighted X := by
  have := hX.complete
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  intro o A B C
  obtain ⟨D, hg⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) o
  let M := dist o A + dist o B + dist o C + 1
  have hM : 0 < M := by unfold M; positivity
  have hA : dist o A ≤ M := by unfold M; linarith [dist_nonneg (x := o) (y := B), dist_nonneg (x := o) (y := C)]
  have hB : dist o B ≤ M := by unfold M; linarith [dist_nonneg (x := o) (y := A), dist_nonneg (x := o) (y := C)]
  have hC : dist o C ≤ M := by unfold M; linarith [dist_nonneg (x := o) (y := A), dist_nonneg (x := o) (y := B)]
  rw [dist_comm A o, dist_comm B o, dist_comm C o]
  let W := 9*(4*dist o A^2 + dist o B^2 + 4*dist o C ^ 2)
  have lim : Tendsto (fun t : ℝ => W + 105 * 128 * D.K^4 * M^3 * t) (𝓝[>] 0) (𝓝 W) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.const_mul (105 * 128 * D.K^4 * M^3)).const_add W
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min 1 (D.r / M) from
    lt_min one_pos (div_pos D.r_pos hM))] with t ht
  obtain ⟨ht, hlt⟩ := ht
  obtain ⟨ht', hr⟩ := lt_min_iff.mp hlt
  have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, ht'.le⟩
  obtain ⟨a, ha⟩ := hX.shortestPaths.exists_divides o A hmem
  obtain ⟨b, hb⟩ := hX.shortestPaths.exists_divides o B hmem
  obtain ⟨c, hc'⟩ := hX.shortestPaths.exists_divides o C hmem
  have h := chart_weighted D hg (mul_pos ht hM) ((lt_div_iff₀ hM).mp hr)
    (ha.1.trans_le (mul_le_mul_of_nonneg_left hA ht.le))
    (hb.1.trans_le (mul_le_mul_of_nonneg_left hB ht.le))
    (hc'.1.trans_le (mul_le_mul_of_nonneg_left hC ht.le))
  rw [ha.1, hb.1, hc'.1] at h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  unfold W
  linarith only [h, hc.radial ht.le ht'.le ha hb, hc.radial ht.le ht'.le hb hc',
    hc.radial ht.le ht'.le hc' ha]

end Bend

end PhysicalMemory
