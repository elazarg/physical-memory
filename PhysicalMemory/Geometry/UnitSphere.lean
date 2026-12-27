module

public import PhysicalMemory.Free
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The round sphere

The unit sphere of a Euclidean space, with the angle between two vectors as their distance. This is the length of the
shortest arc between them, and so it is the distance of the round metric.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric InnerProductGeometry

/-- The unit vectors of `V`, with their angles as distances. -/
@[ext] structure UnitSphere (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  val : V
  norm_eq : ‖val‖ = 1

/-- A map is Lipschitz if it is so at each point, for points close to it, and its domain has shortest paths. -/
theorem dist_le_of_eventually {A B : Type} [MetricSpace A] [MetricSpace B] (hA : ShortestPaths A) {f : A → B} {κ : ℝ}
    (h : ∀ a, ∀ᶠ z in 𝓝 a, dist (f a) (f z) ≤ κ * dist a z) (a b : A) :
    dist (f a) (f b) ≤ κ * dist a b := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun a => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((h a).mono fun z hz => by rwa [dist_comm]) (g := fun z => κ * dist a z) ?_)
    exact (by fun_prop : Continuous fun z => κ * dist a z).tendsto' _ _ (by simp)
  obtain ⟨γ, γ0, γ1, hγ⟩ := hA a b
  set ℓ := dist a b with hℓ
  have hℓ0 : 0 ≤ ℓ := dist_nonneg
  have hc : ContinuousOn γ (Icc 0 ℓ) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
    rw [hγ s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
  let S : Set ℝ := {t | dist (f a) (f (γ t)) ≤ κ * t}
  have hS : IsClosed (S ∩ Icc 0 ℓ) := by
    have h1 : ContinuousOn (fun t => dist (f a) (f (γ t)) - κ * t) (Icc 0 ℓ) :=
      (((by fun_prop : Continuous fun z => dist (f a) (f z))).comp_continuousOn hc).sub (by fun_prop)
    have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic (t := Iic 0)
    convert h2 using 1
    ext t
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
    exact and_comm
  have key := hS.Icc_subset_of_forall_exists_gt (by simp [S, γ0]) fun x hx y hy => by
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (h (γ x))
    let s := min y (min ℓ (x + ε / 2))
    have s1 : x < s := lt_min hy (lt_min hx3 (by linarith))
    have s2 : s ≤ y := min_le_left _ _
    have s3 : s ≤ ℓ := (min_le_right _ _).trans (min_le_left _ _)
    have s4 : s ≤ x + ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have d1 : dist (γ x) (γ s) = s - x := by
      rw [hγ x ⟨hx2, hx3.le⟩ s ⟨by linarith, s3⟩, abs_of_pos (by linarith)]
    refine ⟨s, ?_, s1, s2⟩
    have k1 := hε' (y := γ s) (by rw [dist_comm, d1]; linarith)
    rw [d1] at k1
    have k2 := dist_triangle (f a) (f (γ x)) (f (γ s))
    have k3 : dist (f a) (f (γ x)) ≤ κ * x := hx1
    change dist (f a) (f (γ s)) ≤ κ * s
    linarith
  have := key ⟨hℓ0, le_rfl⟩
  simpa only [S, mem_ofPred_eq, γ1] using this

namespace UnitSphere

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem ne_zero (p : UnitSphere V) : p.val ≠ 0 := norm_ne_zero_iff.1 (by rw [p.norm_eq]; exact one_ne_zero)

theorem cos_angle (p q : UnitSphere V) : Real.cos (angle p.val q.val) = inner ℝ p.val q.val := by
  rw [InnerProductGeometry.cos_angle, p.norm_eq, q.norm_eq, mul_one, div_one]

noncomputable instance : MetricSpace (UnitSphere V) where
  dist p q := angle p.val q.val
  dist_self p := angle_self p.ne_zero
  dist_comm p q := angle_comm _ _
  dist_triangle p q r := angle_le_angle_add_angle _ _ _
  eq_of_dist_eq_zero := fun {p q} h => by
    have h1 := p.cos_angle q
    rw [show angle p.val q.val = 0 from h, Real.cos_zero] at h1
    exact UnitSphere.ext ((inner_eq_one_iff_of_norm_eq_one p.norm_eq q.norm_eq).1 h1.symm)

theorem dist_eq (p q : UnitSphere V) : dist p q = angle p.val q.val := rfl

theorem cos_dist (p q : UnitSphere V) : Real.cos (dist p q) = inner ℝ p.val q.val := p.cos_angle q

theorem dist_le_pi (p q : UnitSphere V) : dist p q ≤ Real.pi := angle_le_pi _ _

theorem dist_eq_of_cos {p q : UnitSphere V} {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ Real.pi)
    (h : inner ℝ p.val q.val = Real.cos t) : dist p q = t :=
  Real.injOn_cos ⟨dist_nonneg, dist_le_pi p q⟩ ⟨h0, ht⟩ ((cos_dist p q).trans h)

/-- Great circles are shortest paths. -/
theorem shortestPaths (hV : ∀ v : V, ∃ e : V, ‖e‖ = 1 ∧ inner ℝ v e = 0) : ShortestPaths (UnitSphere V) := by
  intro p q
  set θ := dist p q with hθ
  have h0 : 0 ≤ θ := dist_nonneg
  have h1 : θ ≤ Real.pi := dist_le_pi p q
  have hpq : inner ℝ p.val q.val = Real.cos θ := (cos_dist p q).symm
  -- the direction of the great circle
  obtain ⟨e, he, hpe, hq⟩ : ∃ e : V, ‖e‖ = 1 ∧ inner ℝ p.val e = 0 ∧
      q.val = Real.cos θ • p.val + Real.sin θ • e := by
    have hw : ‖q.val - Real.cos θ • p.val‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hpq, p.norm_eq, q.norm_eq, mul_one,
        Real.norm_eq_abs, sq_abs, Real.sin_sq]
      ring
    by_cases hs : Real.sin θ = 0
    · obtain ⟨e, he, hpe⟩ := hV p.val
      refine ⟨e, he, hpe, ?_⟩
      rw [hs, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hw
      rw [hs, zero_smul, add_zero]; exact hw
    · have hs' : 0 < Real.sin θ := (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1).lt_of_ne' hs
      refine ⟨(Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val), ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hs'.le, (sq_eq_sq₀ (norm_nonneg _) hs'.le).1 hw,
          inv_mul_cancel₀ hs]
      · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hpq, real_inner_self_eq_norm_sq, p.norm_eq]
        ring
      · rw [smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel]
  have hin : ∀ s t, inner ℝ (Real.cos s • p.val + Real.sin s • e) (Real.cos t • p.val + Real.sin t • e) =
      Real.cos (t - s) := fun s t => by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      p.norm_eq, he, hpe, real_inner_comm p.val e]
    rw [Real.cos_sub]; ring
  have hn : ∀ t, ‖Real.cos t • p.val + Real.sin t • e‖ = 1 := fun t => by
    have := hin t t
    rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨fun t => ⟨_, hn t⟩, UnitSphere.ext (by simp), UnitSphere.ext hq.symm, fun s hs t ht => ?_⟩
  refine dist_eq_of_cos (abs_nonneg _) ?_ ((hin s t).trans (Real.cos_abs _).symm)
  exact abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩

theorem exists_orthogonal [FiniteDimensional ℝ V] (hV : 2 ≤ Module.finrank ℝ V) (v : V) :
    ∃ e : V, ‖e‖ = 1 ∧ inner ℝ v e = 0 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have h2 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({v} : Set V)
  have h3 : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by omega
  obtain ⟨⟨e, he⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).1 h3
  have hne : e ≠ 0 := fun h => hne (Subtype.ext h)
  refine ⟨‖e‖⁻¹ • e, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)], ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 he, mul_zero]

theorem continuous_val : Continuous (val : UnitSphere V → V) := continuous_iff_continuousAt.2 fun p => by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun q : UnitSphere V => √(2 - 2 * Real.cos (dist q p)) := by fun_prop
  refine (h1.tendsto' p 0 (by simp)).congr fun q => ?_
  rw [cos_dist, ← Real.sqrt_sq (norm_nonneg (q.val - p.val)), norm_sub_sq_real, q.norm_eq, p.norm_eq]
  congr 1; ring

instance [FiniteDimensional ℝ V] : CompactSpace (UnitSphere V) := by
  have := FiniteDimensional.proper ℝ V
  let f : sphere (0 : V) 1 → UnitSphere V := fun v => ⟨v, mem_sphere_zero_iff_norm.1 v.2⟩
  have hf : Continuous f := continuous_iff_continuousAt.2 fun v => by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have hv : (v : V) ≠ 0 := (f v).ne_zero
    have h1 : ContinuousAt (fun w : sphere (0 : V) 1 => angle (w : V) (v : V)) v :=
      ContinuousAt.comp (g := fun y : V × V => angle y.1 y.2) (f := fun w : sphere (0 : V) 1 => ((w : V), (v : V)))
        (continuousAt_angle hv hv) (by fun_prop)
    have h2 := h1.tendsto
    rwa [angle_self hv] at h2
  exact Function.Surjective.compactSpace (f := f) hf fun p => ⟨⟨p.val, mem_sphere_zero_iff_norm.2 p.norm_eq⟩, rfl⟩

/-- Spheres of Euclidean spaces of the same dimension are isometric. -/
theorem similar [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (h : Module.finrank ℝ V = Module.finrank ℝ W) :
    Similar (UnitSphere V) (UnitSphere W) := by
  let L : V ≃ₗᵢ[ℝ] W := (stdOrthonormalBasis ℝ V).repr.trans
    (((stdOrthonormalBasis ℝ W).reindex (finCongr h.symm)).repr.symm)
  refine ⟨1, one_pos, ⟨fun p => ⟨L p.val, by rw [L.norm_map, p.norm_eq]⟩, fun p =>
    ⟨L.symm p.val, by rw [L.symm.norm_map, p.norm_eq]⟩, fun p => UnitSphere.ext (L.symm_apply_apply _),
    fun p => UnitSphere.ext (L.apply_symm_apply _)⟩, fun p q => ?_⟩
  rw [one_mul]
  exact L.toLinearIsometry.angle_map _ _

end UnitSphere

end PhysicalMemory
