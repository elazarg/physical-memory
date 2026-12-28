module

public import PhysicalMemory.Torus
public import PhysicalMemory.Geometry.Flat
public import PhysicalMemory.Geometry.RoundMetric
public import Mathlib.Geometry.Manifold.ContMDiffTransitions
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Flat tori are closed Riemannian manifolds

Let `p` be a homomorphism from `ℝ^d` onto a normed group `X` that preserves the norm of small vectors, and such that
every element of `X` is the image of a vector with the same norm. The local inverses of `p` are charts of `X`. Two of
them differ by a translation, so the inner product of `ℝ^d` is a Riemannian metric on `X`, and the distance of `X` is
its distance. This applies to the flat tori of Corollary 7.5 of the memory paper.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle Metric Filter
open scoped ContDiff Topology

/-- Two distances agree if each point has neighborhoods in which they almost agree, and both have shortest paths. -/
theorem dist_eq_of_eventually {A B : Type} [MetricSpace A] [MetricSpace B] (hA : ShortestPaths A) (hB : ShortestPaths B)
    (f : A ≃ B) (h : ∀ κ > 1, ∀ a, ∀ᶠ z in 𝓝 a, dist (f a) (f z) ≤ κ * dist a z)
    (h' : ∀ κ > 1, ∀ b, ∀ᶠ z in 𝓝 b, dist (f.symm b) (f.symm z) ≤ κ * dist b z) (x y : A) :
    dist (f x) (f y) = dist x y := by
  have key : ∀ {a b : ℝ}, 0 ≤ b → (∀ κ > 1, a ≤ κ * b) → a ≤ b := fun hb h => le_of_forall_factor fun κ hκ =>
    (h κ hκ).trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg (by linarith) hb) (le_of_lt hκ))
  refine le_antisymm (key dist_nonneg fun κ hκ => dist_le_of_eventually hA (h κ hκ) x y)
    (key dist_nonneg fun κ hκ => ?_)
  simpa using dist_le_of_eventually hB (h' κ hκ) (f x) (f y)

section Cover

variable {d : ℕ} {X : Type} [NormedAddCommGroup X]

/-- The homomorphism `p` onto `X` is an isometry on small balls. -/
structure FlatCover (p : EuclideanSpace ℝ (Fin d) →+ X) : Prop where
  norm_le : ∀ v, ‖p v‖ ≤ ‖v‖
  lift : ∀ x, ∃ v, p v = x ∧ ‖v‖ = ‖x‖
  small : ∃ ε > 0, ∀ v, ‖v‖ < ε → ‖p v‖ = ‖v‖
  bounded : ∃ R, ∀ x : X, ‖x‖ ≤ R

namespace FlatCover

variable {p : EuclideanSpace ℝ (Fin d) →+ X} (hp : FlatCover p)

include hp

theorem continuous : Continuous p :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]; exact hp.norm_le _).continuous

theorem compactSpace : CompactSpace X := by
  obtain ⟨R, hR⟩ := hp.bounded
  refine ⟨((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).image hp.continuous).of_isClosed_subset isClosed_univ
    fun x _ => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hp.lift x
  exact ⟨v, by rw [mem_closedBall_zero_iff, hv']; exact hR x, hv⟩

theorem connectedSpace : ConnectedSpace X :=
  Function.Surjective.connectedSpace (fun x => let ⟨v, h, _⟩ := hp.lift x; ⟨v, h⟩) hp.continuous

theorem shortestPaths : ShortestPaths X := by
  intro x y
  obtain ⟨v, hv, hv'⟩ := hp.lift (y - x)
  rw [← dist_eq_norm, dist_comm] at hv'
  set L := dist x y with hL
  rcases eq_or_ne L 0 with h0 | h0
  · have hxy : x = y := dist_eq_zero.1 (hL ▸ h0)
    refine ⟨fun _ => x, rfl, hxy, fun s hs t ht => ?_⟩
    rw [h0, Icc_self] at hs ht
    rw [mem_singleton_iff.1 hs, mem_singleton_iff.1 ht]; simp
  have hL0 : 0 < L := lt_of_le_of_ne dist_nonneg h0.symm
  let γ : ℝ → X := fun s => x + p ((s / L) • v)
  have h1 : ∀ s t, dist (γ s) (γ t) ≤ |t - s| := fun s t => by
    change dist (x + _) (x + _) ≤ _
    rw [dist_add_left, dist_comm, dist_eq_norm, ← map_sub, ← sub_smul, ← sub_div]
    refine (hp.norm_le _).trans_eq ?_
    rw [norm_smul, hv', norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL0, div_mul_cancel₀ _ h0]
  have g0 : γ 0 = x := by simp [γ]
  have g1 : γ L = y := by simp [γ, h0, hv]
  have h2 : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → dist (γ s) (γ t) = |t - s| := fun s hs t ht hst => by
    refine le_antisymm (h1 s t) ?_
    have h3 := h1 0 s
    have h4 := h1 t L
    rw [abs_of_nonneg (by linarith [hs.1])] at h3
    rw [abs_of_nonneg (by linarith [ht.2])] at h4
    rw [abs_of_nonneg (by linarith)]
    have h5 := dist_triangle4 (γ 0) (γ s) (γ t) (γ L)
    rw [g0, g1, ← hL] at h5
    rw [g0] at h3
    rw [g1] at h4
    linarith
  refine ⟨γ, g0, g1, fun s hs t ht => ?_⟩
  rcases le_total s t with h | h
  · exact h2 s hs t ht h
  · rw [dist_comm, abs_sub_comm]; exact h2 t ht s hs h

theorem isLocalHomeomorph : IsLocalHomeomorph p := by
  obtain ⟨ε, hε, h⟩ := hp.small
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun u => ⟨ball u (ε / 2), ball_mem_nhds u (half_pos hε), ?_⟩
  have h1 : Isometry ((ball u (ε / 2)).domRestrict p) := Isometry.of_dist_eq fun v w => by
    change dist (p v) (p w) = dist (v : EuclideanSpace ℝ (Fin d)) w
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    refine h _ ?_
    rw [← dist_eq_norm]
    have h2 := mem_ball.1 v.2
    have h3 := mem_ball'.1 w.2
    have h4 := dist_triangle (v : EuclideanSpace ℝ (Fin d)) u w
    linarith
  refine ⟨h1.isEmbedding, ?_⟩
  have h2 : range ((ball u (ε / 2)).domRestrict p) = ball (p u) (ε / 2) := by
    rw [range_domRestrict]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_ball, dist_eq_norm, ← map_sub]
      exact (hp.norm_le _).trans_lt (by rw [← dist_eq_norm]; exact hv)
    · obtain ⟨v, hv, hv'⟩ := hp.lift (y - p u)
      refine ⟨u + v, ?_, by rw [map_add, hv, add_sub_cancel]⟩
      rw [mem_ball, dist_self_add_left, hv', ← dist_eq_norm]; exact hy
  rw [h2]; exact isOpen_ball

/-- The charts are local inverses of `p`. -/
theorem exists_chartedSpace : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) X, IsManifold (𝓡 d) ∞ X ∧
    ∀ q, ∀ v ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q).target,
      (chartAt (EuclideanSpace ℝ (Fin d)) q).symm v = p v := by
  choose g hg _ using hp.lift
  refine ⟨hp.isLocalHomeomorph.chartedSpaceOfRightInverse hg,
    hp.isLocalHomeomorph.isManifold_of_rightInverse hg fun {x y} hxy =>
      ⟨fun z => z + (y - x), add_sub_cancel x y, ?_, ?_⟩, ?_⟩
  · exact (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  · exact .of_forall fun z => by simp [hxy]
  · intro q v hv
    exact congrFun (hp.isLocalHomeomorph.localInverseAt_symm (g q)) v

end FlatCover

variable {p : EuclideanSpace ℝ (Fin d) →+ X} (hp : FlatCover p) [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]

include hp

/-- The coordinates of a tangent vector do not depend on the chart. -/
theorem FlatCover.coord_eq (hc : ∀ q : X, ∀ v ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q).target,
      (chartAt (EuclideanSpace ℝ (Fin d)) q).symm v = p v) [IsManifold (𝓡 d) ∞ X] {q y : X}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q).source) (v : TangentSpace (𝓡 d) y) :
    coord (d := d) q y v = v := by
  obtain ⟨ε, hε, hs⟩ := hp.small
  have : IsManifold (𝓡 d) 1 X := .of_le (n := ∞) (by simp)
  let F := EuclideanSpace ℝ (Fin d)
  let φ := chartAt F q
  let ψ := chartAt F y
  have h1 : coord (d := d) q y = tangentCoordChange (𝓡 d) y q y :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy
  have hy' : y ∈ ψ.source := mem_chart_source F y
  -- the change of the charts is a translation close to the image of `y`
  have h2 : ∀ᶠ z in 𝓝 (ψ y), φ (ψ.symm z) = z + (φ y - ψ y) := by
    have k1 : ∀ᶠ z in 𝓝 (ψ y), z ∈ ψ.target := ψ.open_target.mem_nhds (ψ.map_source hy')
    have k2 : ContinuousAt ψ.symm (ψ y) := ψ.symm.continuousAt (ψ.map_source hy')
    have k3 : ∀ᶠ z in 𝓝 (ψ y), ψ.symm z ∈ φ.source :=
      k2.preimage_mem_nhds (φ.open_source.mem_nhds (by rw [ψ.left_inv hy']; exact hy))
    have k4 : ContinuousAt (fun z => φ (ψ.symm z) - (z + (φ y - ψ y))) (ψ y) := by
      refine ContinuousAt.sub (ContinuousAt.comp (g := φ) (f := ψ.symm) ?_ k2) (by fun_prop)
      rw [ψ.left_inv hy']; exact φ.continuousAt hy
    have k5 : ∀ᶠ z in 𝓝 (ψ y), ‖φ (ψ.symm z) - (z + (φ y - ψ y))‖ < ε := by
      refine k4.norm.eventually_lt continuousAt_const ?_
      rw [ψ.left_inv hy', add_sub_cancel, sub_self, norm_zero]; exact hε
    have k6 : ∀ x ∈ φ.source, p (φ x) = x := fun x hx => by rw [← hc q _ (φ.map_source hx), φ.left_inv hx]
    have k7 : p (ψ y) = y := by rw [← hc y _ (ψ.map_source hy'), ψ.left_inv hy']
    filter_upwards [k1, k3, k5] with z h1 h3 h5
    refine sub_eq_zero.1 (norm_eq_zero.1 ((hs _ h5).symm.trans ?_))
    rw [map_sub, map_add, map_sub, k6 _ h3, k6 _ hy, k7, hc y z h1, sub_self, add_zero, sub_self, norm_zero]
  have h3 : HasFDerivAt (φ ∘ ψ.symm) (ContinuousLinearMap.id ℝ F) (ψ y) :=
    ((hasFDerivAt_id (ψ y)).add_const (φ y - ψ y)).congr_of_eventuallyEq h2
  rw [h1, tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact congrArg (fun A : F →L[ℝ] F => A v) h3.fderiv

/-- The inner product of `ℝ^d` on every tangent space, in the coordinates of the chart at the point. -/
theorem FlatCover.exists_metric (hc : ∀ q : X, ∀ v ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q).target,
      (chartAt (EuclideanSpace ℝ (Fin d)) q).symm v = p v) [IsManifold (𝓡 d) ∞ X] :
    ∃ g : SmoothMetric d X, ∀ y (v w : EuclideanSpace ℝ (Fin d)), g.inner y v w = inner ℝ v w := by
  let F := EuclideanSpace ℝ (Fin d)
  let B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  let s (y : X) : TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y →L[ℝ] ℝ := B
  have hpos : ∀ v : F, v ≠ 0 → 0 < B v v := fun v hv => real_inner_self_pos.2 hv
  refine ⟨⟨s, fun y v w => real_inner_comm (F := F) w v, fun y v hv => hpos v hv,
    fun y => isVonNBounded_of_pos (E := F) B hpos, fun q => ?_⟩, fun y v w => rfl⟩
  obtain ⟨s', h1, -, h3⟩ := exists_localForm (d := d) q (c := fun _ : X => (1 : ℝ)) contMDiffOn_const fun _ => one_pos
  have h4 : (chartAt F q).source ∈ 𝓝 q := (chartAt F q).open_source.mem_nhds (mem_chart_source F q)
  refine ((h3 q (mem_chart_source F q)).contMDiffAt h4).congr_of_eventuallyEq ?_
  filter_upwards [h4] with y hy
  have : s y = s' y := by
    ext v w
    rw [h1, hp.coord_eq hc hy, hp.coord_eq hc hy, one_mul]; rfl
  rw [this]

/-- With the charts and the metric above, `X` is a closed Riemannian manifold, and its distance is the given one. -/
theorem FlatCover.isClosedRiemannian (hc : ∀ q : X, ∀ v ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q).target,
      (chartAt (EuclideanSpace ℝ (Fin d)) q).symm v = p v) [IsManifold (𝓡 d) ∞ X] (g : SmoothMetric d X)
    (hg : ∀ y (v w : EuclideanSpace ℝ (Fin d)), g.inner y v w = inner ℝ v w) :
    letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
    IsClosedRiemannian d X := by
  have := hp.compactSpace
  have := hp.connectedSpace
  let : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
  let F := EuclideanSpace ℝ (Fin d)
  have hG := isClosedRiemannian_of_metric g
  obtain ⟨ε, hε, hs⟩ := hp.small
  have h1 : ∀ x : X, ∀ᶠ y in 𝓝 x, ‖chartAt F x y - chartAt F x x‖ = dist x y := fun x => by
    have hx := mem_chart_source F x
    have k1 : ∀ᶠ y in 𝓝 x, y ∈ (chartAt F x).source := (chartAt F x).open_source.mem_nhds hx
    have k2 : ∀ᶠ y in 𝓝 x, ‖chartAt F x y - chartAt F x x‖ < ε := by
      refine (((chartAt F x).continuousAt hx).sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
      change ‖chartAt F x x - chartAt F x x‖ < ε
      rw [sub_self, norm_zero]; exact hε
    have k3 : ∀ z ∈ (chartAt F x).source, p (chartAt F x z) = z := fun z hz => by
      rw [← hc x _ ((chartAt F x).map_source hz), (chartAt F x).left_inv hz]
    filter_upwards [k1, k2] with y h1 h2
    rw [← hs _ h2, map_sub, k3 y h1, k3 x hx, dist_comm, dist_eq_norm]
  have h2 : ∀ x : X, ∀ κ > 1, ∀ᶠ y in 𝓝 x, dist x y ≤ κ * (metricSpaceOf g).dist x y ∧
      (metricSpaceOf g).dist x y ≤ κ * dist x y := fun x κ hκ => by
    have : IsManifold (𝓡 d) 1 X := .of_le (n := ∞) (by simp)
    have hid : derivTo (d := d) (chartAt F x) x = ContinuousLinearMap.id ℝ F := by
      refine (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 d) (mem_chart_source F x)).trans ?_
      ext1 v
      exact tangentCoordChange_self (I := 𝓡 d) (mem_extChartAt_source (I := 𝓡 d) x)
    have h3 := @near_of_metric d F _ _ X (metricSpaceOf g) _ ⟨g.toRiemannianMetric⟩ hG (chartAt F x) x
      (mdifferentiableAt_atlas (I := 𝓡 d) (chart_mem_atlas F x) (mem_chart_source F x))
      (by rw [hid]; exact fun _ _ h => h) 1 one_pos (fun v => by
        rw [hid, one_mul]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact hg x v v) κ hκ
    filter_upwards [h1 x, h3] with y k1 k3
    rwa [one_mul, k1] at k3
  have h3 : ∀ x y, (metricSpaceOf g).dist x y = dist x y := fun x y =>
    (@dist_eq_of_eventually X X (metricSpaceOf g) _ (@IsClosedRiemannian.shortestPaths d X (metricSpaceOf g) _
      ⟨g.toRiemannianMetric⟩ hG) hp.shortestPaths (Equiv.refl X) (fun κ hκ x => (h2 x κ hκ).mono fun _ h => h.1)
      (fun κ hκ x => (h2 x κ hκ).mono fun _ h => h.2) x y).symm
  refine ⟨inferInstance, @IsClosedRiemannian.smooth d X (metricSpaceOf g) _ ⟨g.toRiemannianMetric⟩ hG,
    ⟨fun x y => ?_⟩, inferInstance, inferInstance⟩
  rw [edist_dist, ← h3]
  exact (@edist_dist X (metricSpaceOf g).toPseudoMetricSpace x y).symm.trans ((@IsClosedRiemannian.distance d X
    (metricSpaceOf g) _ ⟨g.toRiemannianMetric⟩ hG).out x y)

end Cover

/-! ### The flat tori -/

namespace FlatTorus

variable {a : ℝ}

/-- The plane covers the torus. -/
noncomputable def cover (a : ℝ) : EuclideanSpace ℝ (Fin 2) →+ FlatTorus a where
  toFun v := WithLp.toLp 2 ((v 0 : AddCircle (1 : ℝ)), (v 1 : AddCircle a))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem norm_cover_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖cover a v‖ ^ 2 = ‖(v 0 : AddCircle (1 : ℝ))‖ ^ 2 + ‖(v 1 : AddCircle a)‖ ^ 2 := norm_sq _

theorem norm_plane_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl

theorem flatCover (ha : 1 ≤ a) : FlatCover (cover a) where
  norm_le v := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_cover_sq, norm_plane_sq]
    have h : ∀ (b r : ℝ), ‖(r : AddCircle b)‖ ≤ |r| := fun b r => QuotientAddGroup.norm_mk_le_norm
    gcongr <;> exact h _ _
  lift x := by
    obtain ⟨r, hr, hr'⟩ := AddCircle.exists_coe_eq_abs x.fst
    obtain ⟨s, hs, hs'⟩ := AddCircle.exists_coe_eq_abs x.snd
    refine ⟨!₂[r, s], ?_, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
    · change WithLp.toLp 2 ((r : AddCircle (1 : ℝ)), (s : AddCircle a)) = x
      rw [hr, hs]; rfl
    · rw [norm_plane_sq, norm_sq, ← hr', ← hs']; rfl
  small := by
    refine ⟨1 / 2, by norm_num, fun v hv => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
    have h1 := norm_plane_sq v
    have h2 : |v 0| ≤ ‖v‖ := abs_le_of_sq_le_sq (by rw [h1, sq_abs]; nlinarith [sq_nonneg |v 1|]) (norm_nonneg v)
    have h3 : |v 1| ≤ ‖v‖ := abs_le_of_sq_le_sq (by rw [h1, sq_abs (v 1)]; nlinarith [sq_nonneg |v 0|]) (norm_nonneg v)
    rw [norm_cover_sq, h1, AddCircle.norm_coe_of_le le_rfl (h2.trans hv.le),
      AddCircle.norm_coe_of_le ha (h3.trans hv.le)]
  bounded := by
    refine ⟨√((1 + a ^ 2) / 4), fun x => Real.le_sqrt_of_sq_le ?_⟩
    have := dist_sq_le ha x 0
    rwa [dist_zero_right] at this

theorem exists_isClosedRiemannian (ha : 1 ≤ a) : ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (FlatTorus a))
    (_ : RiemannianBundle (fun x : FlatTorus a => TangentSpace (𝓡 2) x)), IsClosedRiemannian 2 (FlatTorus a) := by
  have hp := flatCover ha
  obtain ⟨c, hM, hc⟩ := hp.exists_chartedSpace
  obtain ⟨g, hg⟩ := hp.exists_metric hc
  exact ⟨c, ⟨g.toRiemannianMetric⟩, hp.isClosedRiemannian hc g hg⟩

end FlatTorus

/-- Corollary 7.5. -/
theorem exists_closed_tori (n : ℕ) : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (FlatTorus a))
      (_ : RiemannianBundle (fun x : FlatTorus a => TangentSpace (𝓡 2) x)), IsClosedRiemannian 2 (FlatTorus a)) ∧
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (FlatTorus b))
      (_ : RiemannianBundle (fun x : FlatTorus b => TangentSpace (𝓡 2) x)), IsClosedRiemannian 2 (FlatTorus b)) ∧
    ¬ Similar (FlatTorus a) (FlatTorus b) ∧ ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n →
      (Possible (World.moving (FlatTorus a)) P v ↔ Possible (World.moving (FlatTorus b)) P v) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_tori n
  exact ⟨a, b, ha, hb, FlatTorus.exists_isClosedRiemannian ha, FlatTorus.exists_isClosedRiemannian hb, h⟩

end PhysicalMemory
