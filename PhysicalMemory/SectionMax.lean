module

public import PhysicalMemory.SectionChange

/-!
# The largest sectional curvature on a closed manifold

In a single geodesic chart, pairs of orthonormal vectors over a compact
set form a compact set. Sectional curvature is continuous on those pairs
and chart transitions preserve its values. A finite collection of smaller
closed balls therefore captures the whole range of sectional curvatures.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.IsClosedRiemannian

open Set Metric Manifold Bundle
open scoped ContDiff

section Chart

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace X] [ChartedSpace E X] {p q : X}

private def valueIn (C : RayChart E p) (x : X) (K : ℝ) : Prop :=
  ∃ u v, C.g (C.coord x) u u = 1 ∧ C.g (C.coord x) v v = 1 ∧
    C.g (C.coord x) u v = 0 ∧
    C.g (C.coord x) (curv (christoffel C.g) (C.coord x) u v v) u = K

/-- Unit vectors for the local metric lie in one bounded coordinate ball. -/
private theorem unit_bound (C : RayChart E p) {x : X} (hx : x ∈ ball p C.r)
    {u : E} (hu : C.g (C.coord x) u u = 1) : u ∈ closedBall (0 : E) C.K := by
  have h := C.metric.lower (C.coord x) (C.near x hx).2 u
  rw [hu, mul_one] at h
  rw [mem_closedBall, dist_zero_right]
  linarith only [h, C.metric.one_le, sq_nonneg (‖u‖ - 1)]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The metric pulls back and the curvature tensor intertwines under the
derivative of the transition map. -/
private theorem transfer [IsManifold 𝓘(ℝ, E) ∞ X]
    (C : RayChart E p) (D : RayChart E q) (hg : IsForm p C.g) (hG : IsForm q D.g)
    {x : X} (hx : x ∈ ball p C.r) (hy : x ∈ ball q D.r) {K : ℝ} :
    valueIn C x K → valueIn D x K := by
  rintro ⟨u, v, hu, hv, huv, hK⟩
  simp only [(C.toChart_pullback D hx hy).self_of_nhds, C.toChart_curv D hg hG hx hy,
    C.toChart_coord D hx] at hu hv huv hK
  exact ⟨_, _, hu, hv, huv, hK⟩

private theorem compact_values (C : RayChart E p) (hg : IsForm p C.g)
    {S : Set X} (hS : IsCompact S) (hs : S ⊆ ball p C.r) :
    IsCompact {K : ℝ | ∃ x ∈ S, valueIn C x K} := by
  let B := closedBall (0 : E) C.K
  let T := S ×ˢ B ×ˢ B
  let a (z : X × E × E) := C.coord z.1
  let u (z : X × E × E) := z.2.1
  let v (z : X × E × E) := z.2.2
  have hB : IsCompact B := isCompact_closedBall _ _
  have hT : IsCompact T := hS.prod (hB.prod hB)
  have ha : ContinuousOn a T := C.continuousOn_coord.comp continuousOn_fst (fun _ hz => hs hz.1)
  have hu : ContinuousOn u T := continuous_snd.fst.continuousOn
  have hv : ContinuousOn v T := continuous_snd.snd.continuousOn
  have ht : MapsTo a T (extChartAt 𝓘(ℝ, E) p).target := fun _ hz => C.coord_target (hs hz.1)
  have hm := hg.contDiffOn.continuousOn.comp ha ht
  -- Impose orthonormality by taking the preimage of one Gram matrix.
  let gram (z : X × E × E) :=
    (C.g (a z) (u z) (u z), C.g (a z) (v z) (v z), C.g (a z) (u z) (v z))
  have hgram : ContinuousOn gram T :=
    ((hm.clm_apply hu).clm_apply hu).prodMk
      (((hm.clm_apply hv).clm_apply hv).prodMk ((hm.clm_apply hu).clm_apply hv))
  let P := {z ∈ T | gram z = (1,1,0)}
  have hPT : P ⊆ T := fun _ hz => hz.1
  have hP : IsCompact P := hT.of_isClosed_subset
    (hT.isClosed.isClosed_eq hgram continuousOn_const) hPT
  -- Both the connection and its derivative are continuous on this chart.
  have hU : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hΓ := contDiffOn_christoffel hU hg.contDiffOn hg.pos
  have g := hΓ.continuousOn.comp ha ht
  have dg := (hΓ.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.comp ha ht
  let f (z : X × E × E) :=
    C.g (a z) (curv (christoffel C.g) (a z) (u z) (v z) (v z)) (u z)
  have hf : ContinuousOn f T := by
    have h₁ := ((dg.clm_apply hu).clm_apply hv).clm_apply hv
    have h₂ := ((dg.clm_apply hv).clm_apply hu).clm_apply hv
    have h₃ := (g.clm_apply hu).clm_apply ((g.clm_apply hv).clm_apply hv)
    have h₄ := (g.clm_apply hv).clm_apply ((g.clm_apply hu).clm_apply hv)
    exact (hm.clm_apply (((h₁.sub h₂).add h₃).sub h₄)).clm_apply hu
  have he : {K : ℝ | ∃ x ∈ S, valueIn C x K} = f '' P := by
    ext K
    constructor
    · rintro ⟨x, hx, u', v', h₁, h₂, h₃, h₄⟩
      exact ⟨(x, u', v'), ⟨⟨hx, unit_bound C (hs hx) h₁, unit_bound C (hs hx) h₂⟩,
        Prod.ext h₁ (Prod.ext h₂ h₃)⟩, h₄⟩
    · rintro ⟨z, ⟨hz, eq⟩, hK⟩
      exact ⟨z.1, hz.1, u z, v z, congrArg Prod.fst eq, congrArg (fun w => w.2.1) eq,
        congrArg (fun w => w.2.2) eq, hK⟩
  rw [he]
  exact hP.image_of_continuousOn (hf.mono hPT)

end Chart

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]

/-- The entire set of sectional curvatures is compact. -/
theorem compact_sections (hX : IsClosedRiemannian d X) :
    IsCompact {K : ℝ | ∃ x : X, SectionalCurvature d x K} := by
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  have := hX.compact
  choose C hg using fun p : X => exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  have center (x : X) (K : ℝ) : SectionalCurvature d x K ↔ valueIn (C x) x K := by
    constructor
    · rintro ⟨g, he, h⟩
      have h' : g = (C x).g := by
        ext a u v
        rw [he, (hg x).eq_inner]
      subst g
      exact h
    · exact fun h => ⟨_, (hg x).eq_inner, h⟩
  let S (p : X) := closedBall p ((C p).r / 2)
  have sub (p) : S p ⊆ ball p (C p).r := closedBall_subset_ball (half_lt_self (C p).r_pos)
  let V (p : X) := {K : ℝ | ∃ x ∈ S p, valueIn (C p) x K}
  have hV (p) : IsCompact (V p) :=
    compact_values (C p) (hg p) (isCompact_closedBall _ _) (sub p)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X => ball p ((C p).r / 2)) (fun _ => isOpen_ball)
    (fun p _ => mem_iUnion.mpr ⟨p, mem_ball_self (half_pos (C p).r_pos)⟩)
  have he : {K : ℝ | ∃ x : X, SectionalCurvature d x K} = ⋃ p ∈ t, V p := by
    ext K
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      have hs : x ∈ S p := ball_subset_closedBall hxp
      exact mem_iUnion₂.mpr ⟨p, hp, x, hs, transfer (C x) (C p) (hg x) (hg p)
        (C x).center_mem (sub p hs) ((center x K).mp hx)⟩
    · intro hK
      obtain ⟨p, _, x, hx, hk⟩ := mem_iUnion₂.mp hK
      exact ⟨x, (center x K).mpr (transfer (C p) (C x) (hg p) (hg x)
        (sub p hx) (C x).center_mem hk)⟩
  rw [he]
  exact t.isCompact_biUnion (fun p _ => hV p)

/-- In dimension at least two a tangent plane realizes the global
maximum of sectional curvature. -/
theorem max_section [Nonempty X] (hX : IsClosedRiemannian d X) (hd : 2 ≤ d) :
    ∃ p : X, ∃ K : ℝ, SectionalCurvature d p K ∧
      ∀ q : X, ∀ k, SectionalCurvature d q k → k ≤ K := by
  have := hX.manifold
  have := hX.smooth
  obtain ⟨q⟩ : Nonempty X := inferInstance
  obtain ⟨k, hk⟩ := SectionalCurvature.exists hd q
  obtain ⟨K, ⟨p, hp⟩, hK⟩ := hX.compact_sections.exists_isGreatest ⟨k, q, hk⟩
  exact ⟨p, K, hp, fun x t ht => hK ⟨x, ht⟩⟩

end PhysicalMemory.IsClosedRiemannian
