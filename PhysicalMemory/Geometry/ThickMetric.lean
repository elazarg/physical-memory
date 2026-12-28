module

public import PhysicalMemory.Geometry.Exception
public import PhysicalMemory.Geometry.ThickCurvature

/-!
# Metrics close to the round one

The second part of Theorem 1.3 of the geometry paper. The metric `(1 + a q ^ 4) ^ 2 h` on the sphere, where `h` is the
round metric, is real analytic and has the properties of `ThickSphere`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle Metric Filter
open scoped ContDiff Topology

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

theorem thickSphere_of_metric {J : ℂ →ₗᵢ[ℝ] V} {a : ℝ} (ha : 0 < a) (hX : IsClosedRiemannian d X)
    {Y : X ≃ UnitSphere V} (hY : MDifferentiable (𝓡 d) 𝓘(ℝ, V) fun x => (Y x).val)
    (hinj : ∀ x, Function.Injective (derivTo (d := d) (fun x => (Y x).val) x))
    (h : ∀ x (v : TangentSpace (𝓡 d) x),
      ‖v‖ = thickness J a (Y x).val * ‖derivTo (d := d) (fun x => (Y x).val) x v‖) : ThickSphere J a X Y := by
  have hc : Continuous Y := UnitSphere.continuous_iff.2 hY.continuous
  refine ⟨ha, hX.shortestPaths, hc, continuous_symm_of_closed hX hc, fun x κ hκ =>
    near_unitSphere hX hY hinj (m := fun x => thickness J a (Y x).val) (fun x => ?_) h x hκ⟩
  have := transverse_nonneg J (Y x).val
  unfold thickness; positivity

theorem ThickSphere.not_hasConstantCurvature {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 2))) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 2)) x)]
    (hX : IsClosedRiemannian (d + 2) X) {J : ℂ →ₗᵢ[ℝ] V} {a : ℝ} {Y : X ≃ UnitSphere V} (H : ThickSphere J a X Y)
    {N : V} (hN : ‖N‖ = 1) (h : ∀ z, inner ℝ (J z) N = 0) (k : ℝ) :
    ¬ HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2))) X k := fun hk => by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  obtain ⟨r, hr, hlaw⟩ := exists_lawOfCosines (EuclideanSpace ℝ (Fin (d + 2))) (X := X) (k := k) fun q => by
    obtain ⟨C, hC⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin (d + 2))) q
    exact ⟨C, hC, hk q (mem_univ q) C.g hC.eq_inner⟩
  obtain ⟨r', e, C⟩ := hlaw.exists_constantSpace (d := d + 1) (by omega) hX hr
  exact H.not_constantSpace (by omega) C hN h

theorem transverse_sq (J : ℂ →ₗᵢ[ℝ] V) (x : V) :
    transverse J x ^ 2 = ‖x‖ ^ 2 - inner ℝ (J 1) x ^ 2 - inner ℝ (J Complex.I) x ^ 2 := by
  have h1 := inner_plane J (planar J x) x
  rw [Complex.mul_conj, Complex.ofReal_re, real_inner_comm] at h1
  have h2 : Complex.normSq (planar J x) = inner ℝ (J 1) x ^ 2 + inner ℝ (J Complex.I) x ^ 2 := by
    rw [Complex.normSq_apply]; simp only [planar]; ring
  rw [transverse, norm_sub_sq_real, J.norm_map, h1, Complex.sq_norm, h2]; ring

theorem exists_normal (J : ℂ →ₗᵢ[ℝ] V) [FiniteDimensional ℝ V] (hV : 3 ≤ Module.finrank ℝ V) :
    ∃ N : V, ‖N‖ = 1 ∧ ∀ z, inner ℝ (J z) N = 0 := by
  let K := J.toLinearMap.range
  have h1 : K ≠ ⊤ := fun h => by
    have h2 := LinearMap.finrank_range_le J.toLinearMap
    rw [show J.toLinearMap.range = ⊤ from h, finrank_top,
      Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 fun h => h1 (Submodule.orthogonal_eq_bot_iff.1 h)
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv0], fun z => ?_⟩
  rw [real_inner_smul_right, (Submodule.mem_orthogonal K v).1 hv (J z) ⟨z, rfl⟩, mul_zero]

/-- The second part of Theorem 1.3 of the geometry paper. For small `a` the metrics `(1 + a f) ^ 2 h` are close to the
round metric `h`. They are real analytic, their curvature is not constant, and all finite orders over the round sphere
occur, and other ones. -/
theorem exists_analytic_ordersSubset {d : ℕ} :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 → ℝ,
      ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, ℝ) ω f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ a > 0,
      ∃ g : ContMDiffRiemannianMetric (𝓡 (d + 2)) ω (EuclideanSpace ℝ (Fin (d + 2)))
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x),
        (∀ x v w, g.inner x v w = (1 + a * f x) ^ 2 *
          inner ℝ (derivTo (d := d + 2) Subtype.val x v) (derivTo (d := d + 2) Subtype.val x w)) ∧
        haveI := connectedSpace_sphere (d := d + 2) (by omega)
        letI : RiemannianBundle
            (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1 => TangentSpace (𝓡 (d + 2)) x) :=
          ⟨(smoothOfAnalytic g).toRiemannianMetric⟩
        letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) := metricSpaceOf (smoothOfAnalytic g)
        (¬ ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin (d + 2)))
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) k) ∧
        OrdersSubset (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1) ∧
        ¬ OrdersSubset (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)
          (UnitSphere (EuclideanSpace ℝ (Fin (d + 3)))) := by
  let V := EuclideanSpace ℝ (Fin (d + 3))
  let S := sphere (0 : V) 1
  have : Fact (Module.finrank ℝ V = (d + 2) + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := connectedSpace_sphere (d := d + 2) (by omega)
  obtain ⟨J⟩ := exists_plane (d := d + 1)
  obtain ⟨N, hN, hJN⟩ := exists_normal (V := V) J (by rw [finrank_euclideanSpace_fin]; omega)
  have hι : ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, V) ω (Subtype.val : S → V) := contMDiff_coe_sphere
  have hinj : ∀ x : S, Function.Injective (derivTo (d := d + 2) (Subtype.val : S → V) x) :=
    injective_mvfderiv_subtypeVal_sphere
  have hdiff : MDifferentiable (𝓡 (d + 2)) 𝓘(ℝ, V) (Subtype.val : S → V) := hι.mdifferentiable (by simp)
  let f (x : S) : ℝ := transverse J x.1 ^ 4
  have hf : ContMDiff (𝓡 (d + 2)) 𝓘(ℝ, ℝ) ω f := by
    have h1 : ContDiff ℝ ω fun x : V => (‖x‖ ^ 2 - inner ℝ (J 1) x ^ 2 - inner ℝ (J Complex.I) x ^ 2) ^ 2 :=
      (((contDiff_norm_sq ℝ).sub ((contDiff_const.inner ℝ contDiff_id).pow 2)).sub
        ((contDiff_const.inner ℝ contDiff_id).pow 2)).pow 2
    refine (h1.contMDiff.comp hι).congr fun x => ?_
    simp only [f, Function.comp, ← transverse_sq]; ring
  have hf1 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => by
    have h1 := transverse_sq J x.1
    rw [norm_eq_of_mem_sphere] at h1
    have h2 : transverse J x.1 ^ 2 ≤ 1 := by
      linarith [sq_nonneg (inner ℝ (J 1) x.1), sq_nonneg (inner ℝ (J Complex.I) x.1)]
    refine ⟨by positivity, ?_⟩
    calc f x = (transverse J x.1 ^ 2) ^ 2 := by simp only [f]; ring
      _ ≤ 1 := pow_le_one₀ (sq_nonneg _) h2
  refine ⟨f, hf, hf1, fun a ha => ?_⟩
  have hpos : ∀ x, 0 < 1 + a * f x := fun x => by have := (hf1 x).1; positivity
  obtain ⟨g, hg⟩ := exists_inducedMetric hι hinj (c := fun x => (1 + a * f x) ^ 2)
    ((((contDiff_const.add (contDiff_const.mul contDiff_id)).pow 2 :
      ContDiff ℝ ω fun t : ℝ => (1 + a * t) ^ 2)).contMDiff.comp hf) fun x => pow_pos (hpos x) 2
  refine ⟨g, hg, ?_⟩
  let g' := smoothOfAnalytic g
  have cl' : @IsClosedRiemannian (d + 2) S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩ :=
    isClosedRiemannian_of_metric g'
  have H : @ThickSphere V _ _ J a S (metricSpaceOf g') toUnitSphere :=
    @thickSphere_of_metric V _ _ (d + 2) S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩ J a ha cl' toUnitSphere hdiff
      hinj fun x v => by
        let : RiemannianBundle (fun x : S => TangentSpace (𝓡 (d + 2)) x) := ⟨g'.toRiemannianMetric⟩
        exact norm_eq_of_inner (ι := (Subtype.val : S → V)) (hpos x).le v (hg x v v)
  have i := @ThickSphere.ordersSubset V _ _ J a S (metricSpaceOf g') toUnitSphere H
  refine ⟨fun ⟨k, hk⟩ => @ThickSphere.not_hasConstantCurvature V _ _ d S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩
    cl' J a toUnitSphere H N hN hJN k hk, i, fun i' => ?_⟩
  exact @ThickSphere.not_similar V _ _ J a S (metricSpaceOf g') toUnitSphere H N hN hJN
    (@IsClosedRiemannian.similar_unitSphere d S (metricSpaceOf g') _ ⟨g'.toRiemannianMetric⟩ cl' i i')

end Sphere

end PhysicalMemory
