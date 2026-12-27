module

public import PhysicalMemory.Geometry.Between
public import PhysicalMemory.Geometry.Probes
public import PhysicalMemory.Geometry.NullLine
public import PhysicalMemory.Geometry.Riemannian

/-!
# The coordinates close to all geodesics of a closed manifold

A closed manifold has one number `β` such that every sequence of pairs of events with a time difference of at most
`β / 2` and with a Lorentzian distance that tends to zero has a subsequence with the coordinates of `Magnify.lean`. The
geodesic passes through the places of the two events and is counted from the point in the middle, so that the events
have the coordinates `(-1/2, -1/2, 0)` and `(1/2, 1/2, 0)`.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff Bundle

theorem exists_pos_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) : ∃ β > 0, ∀ i ∈ s, β ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i s _ ih =>
    obtain ⟨β, h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine ⟨min β (f i), lt_min h1 (hf i (Finset.mem_insert_self _ _)), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 j hj)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X}

namespace RayChart

variable (C : RayChart E q)

omit [FiniteDimensional ℝ E] in
theorem norm_le_of_unit {a v : E} (ha : a ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) (hv : C.g a v v = 1) : ‖v‖ ≤ C.K := by
  have hK := C.metric.one_le
  have h1 := C.metric.lower _ ha v
  rw [hv, mul_one] at h1
  exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2

/-- Two points close to `q` are on a geodesic, at the same distance from the point at the time `0`. -/
theorem exists_direction (hX : ShortestPaths X) : ∃ r > 0, ∀ x ∈ ball q r, ∀ y ∈ ball q r, x ≠ y → ∃ c v,
    dist x c ≤ dist x y ∧ C.g (C.coord c) v v = 1 ∧ C.axis (C.coord c, v) (dist x y / 2) = C.coord y ∧
    C.axis (C.coord c, v) (-(dist x y / 2)) = C.coord x := by
  refine ⟨C.r / 3, by linarith [C.r_pos], fun x hx y hy hne => ?_⟩
  obtain ⟨γ, h0, h1, hγ⟩ := hX x y
  set δ := dist x y
  have hδ : 0 < δ := dist_pos.2 hne
  have hδr : δ < 2 * (C.r / 3) := by
    have := dist_triangle_right x y q
    linarith [mem_ball.1 hx, mem_ball.1 hy]
  let σ (s : ℝ) : X := γ (s + δ / 2)
  have hI : ∀ s ∈ Icc (0 - δ / 2) (0 + δ / 2), s + δ / 2 ∈ Icc 0 δ := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hσ : IsRay σ (0 - δ / 2) (0 + δ / 2) := fun s hs t ht => by
    rw [hγ _ (hI s hs) _ (hI t ht)]; congr 1; ring
  have hm : ∀ s ∈ Icc (0 - δ / 2) (0 + δ / 2), σ s ∈ ball q C.r := fun s hs => by
    have k1 := hγ 0 ⟨le_rfl, hδ.le⟩ _ (hI s hs)
    rw [h0, sub_zero, abs_of_nonneg (hI s hs).1] at k1
    have k2 := dist_triangle_left (σ s) q x
    rw [mem_ball]
    change dist x (σ s) = _ at k1
    linarith [(hI s hs).2, mem_ball.1 hx]
  have hσ' : IsRay (fun s => σ (-s)) (0 - δ / 2) (0 + δ / 2) := fun s hs t ht => by
    rw [hσ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_sub_comm]
    congr 1; ring
  obtain ⟨a1, a2⟩ := C.symm_middle (half_pos hδ) hσ hm
  obtain ⟨b1, b2⟩ := C.symm_middle (half_pos hδ) hσ' fun s hs =>
    hm _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have e1 : σ (0 - δ / 2) = x := by simp only [σ]; rw [sub_add_cancel]; exact h0
  have e2 : σ (0 + δ / 2) = y := by simp only [σ]; rw [zero_add, add_halves]; exact h1
  have e3 : C.velocity (fun s => σ (-s)) 0 = -C.velocity σ 0 := by
    have := deriv_comp_neg (fun s => C.coord (σ s)) 0
    rwa [neg_zero] at this
  refine ⟨σ 0, C.velocity σ 0, ?_, C.speed_ray hσ hm ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [← e1, hσ _ ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, by linarith⟩, abs_of_nonneg (by linarith)]
    linarith
  · rw [axis, ← a2, C.e.right_inv a1, e2]
  · have k1 : -(δ / 2) • C.velocity σ 0 = (δ / 2) • C.velocity (fun s => σ (-s)) 0 := by
      rw [e3, smul_neg, neg_smul]
    have k2 : C.coord (σ 0) = C.coord ((fun s => σ (-s)) 0) := by simp
    rw [axis]
    simp only
    rw [k1, k2, ← b2, C.e.right_inv b1]
    simp only
    rw [← e1]; congr 2; ring

include C in
/-- Shortest paths between points close to `q` can be extended. -/
theorem exists_extension_point (hX : ShortestPaths X) : ∃ r > 0, ∀ x ∈ ball q r, ∀ y ∈ ball q r, x ≠ y → ∀ δ, 0 ≤ δ →
    δ < r → ∃ z, dist y z = δ ∧ dist x z = dist x y + δ := by
  obtain ⟨r₁, hr₁, h1⟩ := C.exists_direction hX
  obtain ⟨r₂, hr₂, h2⟩ := C.exists_axis
  set r := min (min r₁ (r₂ / 4)) (C.r / 2)
  have hr : 0 < r := lt_min (lt_min hr₁ (by linarith)) (by linarith [C.r_pos])
  have k1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : r ≤ r₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : r ≤ C.r / 2 := min_le_right _ _
  refine ⟨r, hr, fun x hx y hy hne δ hδ hδr => ?_⟩
  obtain ⟨c, v, hc, hv, hy', hx'⟩ := h1 x (ball_subset_ball k1 hx) y (ball_subset_ball k1 hy) hne
  set D := dist x y
  have hD : 0 < D := dist_pos.2 hne
  have hDr : D < 2 * r := by
    have := dist_triangle_right x y q
    linarith [mem_ball.1 hx, mem_ball.1 hy]
  have hcq : c ∈ ball q r₂ := by
    have := dist_triangle_left c q x
    rw [mem_ball]; linarith [mem_ball.1 hx]
  have h3 := (h2 c hcq v hv).2
  have ex : (extChartAt 𝓘(ℝ, E) q).symm (C.axis (C.coord c, v) (-(D / 2))) = x := by
    rw [hx', C.symm_coord (ball_subset_ball (by linarith [C.r_pos]) hx)]
  have ey : (extChartAt 𝓘(ℝ, E) q).symm (C.axis (C.coord c, v) (D / 2)) = y := by
    rw [hy', C.symm_coord (ball_subset_ball (by linarith [C.r_pos]) hy)]
  have m1 : -(D / 2) ∈ Ioo (-r₂) r₂ := ⟨by linarith, by linarith⟩
  have m2 : D / 2 ∈ Ioo (-r₂) r₂ := ⟨by linarith, by linarith⟩
  have m3 : D / 2 + δ ∈ Ioo (-r₂) r₂ := ⟨by linarith, by linarith⟩
  refine ⟨(extChartAt 𝓘(ℝ, E) q).symm (C.axis (C.coord c, v) (D / 2 + δ)), ?_, ?_⟩
  · have k := (h3 _ m2 _ m3).1
    simp only [sqDist, ey] at k
    exact (sq_eq_sq₀ dist_nonneg hδ).1 (k.trans (by ring))
  · have k := (h3 _ m1 _ m3).1
    simp only [sqDist, ex] at k
    exact (sq_eq_sq₀ dist_nonneg (by linarith)).1 (k.trans (by ring))

end RayChart

variable [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  {m : ℕ}

/-- The part of the assumptions of `Magnified` that belongs to one geodesic. -/
structure Admissible (C : RayChart E q) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (v₀ : E) (ρ K β : ℝ) (θ : E × E) :
    Prop where
  good : C.Good A v₀ ρ K
  mem : θ ∈ ball (extChartAt 𝓘(ℝ, E) q q, v₀) ρ
  le : β ≤ ρ
  cover : ∀ᶠ θ' in 𝓝 θ, C.g θ'.1 θ'.2 θ'.2 = 1 → ∀ x : X, dist ((extChartAt 𝓘(ℝ, E) q).symm (C.axis θ' 0)) x < 2 * β →
    ∃ s z, |s| < ρ ∧ ‖z‖ < ρ ∧ (extChartAt 𝓘(ℝ, E) q).symm (C.point A θ' s z) = x

omit [FiniteDimensional ℝ E] [CompactSpace X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)] in
theorem Admissible.mono {C : RayChart E q} {A : EuclideanSpace ℝ (Fin m) →L[ℝ] E} {v₀ : E} {ρ K β β' : ℝ} {θ : E × E}
    (h : Admissible C A v₀ ρ K β θ) (hβ : β' ≤ β) : Admissible C A v₀ ρ K β' θ where
  good := h.good
  mem := h.mem
  le := hβ.trans h.le
  cover := h.cover.mono fun _ k hu x hx => k hu x (hx.trans_le (by linarith))

/-- Close to every point there is a common `β` for all directions. -/
theorem exists_admissible (hm : Module.finrank ℝ E = m + 1) (q : X) : ∃ C : RayChart E q, ∃ r > 0, ∃ β > 0,
    ∀ x ∈ ball q r, ∀ v, C.g (C.coord x) v v = 1 → ∃ (A : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (v₀ : E) (ρ K : ℝ),
      Admissible C A v₀ ρ K β (C.coord x, v) := by
  obtain ⟨C, hg⟩ := exists_rayChart (E := E) q
  refine ⟨C, ?_⟩
  set o := extChartAt 𝓘(ℝ, E) q q
  have hgc : ContinuousAt C.g o := (C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).continuousAt
  -- the data for one direction at `q`
  have h1 : ∀ v₀ : E, C.g o v₀ v₀ = 1 → ∃ (A : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (ρ K η : ℝ), C.Good A v₀ ρ K ∧ 0 < η ∧
      η ≤ ρ ∧ ∀ θ ∈ ball (o, v₀) η, ∀ a ∈ ball o η, ∃ s z, |s| < ρ ∧ ‖z‖ < ρ ∧ C.point A θ s z = a := fun v₀ hv₀ => by
    obtain ⟨A, hA⟩ := RayChart.exists_isFrame hg hm hv₀
    obtain ⟨ρ, K, G⟩ := hA.exists_good
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff_ball.1 (hA.exists_coordinates (by rw [hm]; simp) G.pos)
    refine ⟨A, ρ, K, min η ρ, G, lt_min hη G.pos, min_le_right _ _, fun θ hθ a ha => h (θ, a) ?_⟩
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (hθ.trans_le (min_le_left _ _)) (ha.trans_le (min_le_left _ _))
  choose! A ρ K η hG hη hηρ hcov using h1
  -- finitely many directions are enough
  let S : Set E := {v | C.g o v v = 1}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : E) C.K).of_isClosed_subset ?_ fun v hv =>
      mem_closedBall_zero_iff.2 (C.norm_le_of_unit C.center_mem_ball hv)
    exact isClosed_eq (by fun_prop) continuous_const
  obtain ⟨T, hT⟩ := hS.elim_nhds_subcover' (fun v _ => ball v (η v)) fun v hv => ball_mem_nhds _ (hη v hv)
  have hO : ∀ᶠ a in 𝓝 o, ∀ v ∈ closedBall (0 : E) C.K, C.g a v v = 1 → ∃ v₀ ∈ T, (a, v) ∈ ball (o, v₀.1) (η v₀) := by
    refine (isCompact_closedBall (0 : E) C.K).eventually_forall_of_forall_eventually fun v _ => ?_
    by_cases hv : C.g o v v = 1
    · obtain ⟨v₀, k1, k2⟩ := mem_iUnion₂.1 (hT (show v ∈ S from hv))
      have k3 : (o, v) ∈ ball (o, v₀.1) (η v₀) := by
        rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt (hη _ v₀.2) k2
      filter_upwards [isOpen_ball.mem_nhds k3] with y hy _ using ⟨v₀, k1, hy⟩
    · have k1 : ContinuousAt (fun y : E × E => C.g y.1 y.2 y.2) (o, v) :=
        ((ContinuousAt.comp (g := C.g) (f := Prod.fst) (x := (o, v)) hgc continuousAt_fst).clm_apply
          continuousAt_snd).clm_apply continuousAt_snd
      filter_upwards [k1.eventually_ne hv] with y hy hy' using absurd hy' hy
  obtain ⟨β₁, hβ₁, hβT⟩ := exists_pos_le T (fun v => η v) fun v _ => hη _ v.2
  -- the points that are close enough to `q`
  have hc : Tendsto C.coord (𝓝 q) (𝓝 o) := continuousAt_extChartAt (I := 𝓘(ℝ, E)) q
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually hO).and
    ((hc.eventually_mem (ball_mem_nhds o hβ₁)).and ((hc.eventually_mem (ball_mem_nhds o C.R_pos)).and
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q))))
  obtain ⟨r₃, hr₃, h3⟩ := C.exists_axis
  let r := min (r₂ / 2) r₃
  have hr : 0 < r := lt_min (half_pos hr₂) hr₃
  refine ⟨r, hr, min β₁ (r₂ / 4), lt_min hβ₁ (by linarith), fun x hx v hv => ?_⟩
  have hx2 : x ∈ ball q r₂ := hx.trans_le ((min_le_left _ _).trans (half_le_self hr₂.le))
  obtain ⟨a1, -, a3, a4⟩ := h2 x hx2
  obtain ⟨v₀, b1, b2⟩ := a1 v (mem_closedBall_zero_iff.2 (C.norm_le_of_unit a3 hv)) hv
  refine ⟨A v₀, v₀, ρ v₀, K v₀, hG _ v₀.2, b2.trans_le (hηρ _ v₀.2),
    (min_le_left _ _).trans ((hβT _ b1).trans (hηρ _ v₀.2)), ?_⟩
  -- the cover
  have e1 : (extChartAt 𝓘(ℝ, E) q).symm (C.coord x) = x := (extChartAt 𝓘(ℝ, E) q).left_inv a4
  have hxt : C.coord x ∈ (extChartAt 𝓘(ℝ, E) q).target := (extChartAt 𝓘(ℝ, E) q).map_source a4
  have c1 : Tendsto (fun θ' : E × E => (extChartAt 𝓘(ℝ, E) q).symm θ'.1) (𝓝 (C.coord x, v)) (𝓝 x) := by
    have k := (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) q).continuousAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hxt)
    have k1 := k.tendsto
    rw [e1] at k1
    exact k1.comp continuousAt_fst.tendsto
  have c2 : ∀ᶠ θ' : E × E in 𝓝 (C.coord x, v), θ'.1 ∈ (extChartAt 𝓘(ℝ, E) q).target :=
    continuousAt_fst.eventually_mem ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) q).mem_nhds hxt)
  filter_upwards [c1.eventually_mem (isOpen_ball.mem_nhds hx), c2, isOpen_ball.mem_nhds b2] with θ' d1 d2 d3 hu y hy
  have f1 : C.coord ((extChartAt 𝓘(ℝ, E) q).symm θ'.1) = θ'.1 := (extChartAt 𝓘(ℝ, E) q).right_inv d2
  have f2 : C.axis θ' 0 = θ'.1 := by
    have := (h3 _ (ball_subset_ball (min_le_right _ _) d1) θ'.2 (by rwa [f1])).1.1
    rwa [f1] at this
  rw [f2] at hy
  have f3 : y ∈ ball q r₂ := by
    have k1 := dist_triangle_left y q ((extChartAt 𝓘(ℝ, E) q).symm θ'.1)
    have k2 : min β₁ (r₂ / 4) ≤ r₂ / 4 := min_le_right _ _
    have k3 : dist ((extChartAt 𝓘(ℝ, E) q).symm θ'.1) q < r₂ / 2 := d1.trans_le (min_le_left _ _)
    rw [mem_ball]; linarith
  obtain ⟨-, g2, -, g4⟩ := h2 y f3
  obtain ⟨s, z, k1, k2, k3⟩ := hcov _ v₀.2 θ' d3 (C.coord y) (g2.trans_le (hβT _ b1))
  exact ⟨s, z, k1, k2, by rw [k3]; exact (extChartAt 𝓘(ℝ, E) q).left_inv g4⟩

/-- Every sequence of pairs of events whose Lorentzian distance tends to zero has a subsequence with coordinates. The
number `β` can be chosen as small as we like. -/
theorem exists_magnified (hm : Module.finrank ℝ E = m + 1) (hX : ShortestPaths X) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ β > 0, β ≤ β₀ ∧ ∀ p p' : ℕ → ℝ × X,
    (∀ n, Before (p n) (p' n)) → (∀ n, (p' n).1 - (p n).1 ≤ β / 2) →
    Tendsto (fun n => ((p' n).1 - (p n).1) ^ 2 - dist (p n).2 (p' n).2 ^ 2) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (q : X) (C : RayChart E q) (A : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (v₀ : E) (ρ K : ℝ)
      (N : Magnified C A v₀ ρ K) (τ : ℕ → ℝ), N.β = β ∧ ∀ n,
        p (φ n) = (τ n + (N.event n (-1 / 2, -1 / 2, 0)).1, (N.event n (-1 / 2, -1 / 2, 0)).2) ∧
        p' (φ n) = (τ n + (N.event n (1 / 2, 1 / 2, 0)).1, (N.event n (1 / 2, 1 / 2, 0)).2) := by
  classical
  have hE : 0 < Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  choose C r hr b hb hadm using fun q : X => exists_admissible (E := E) (m := m) hm q
  choose r' hr' hdir using fun q => (C q).exists_direction hX
  choose r₃ hr₃ hax using fun q => (C q).exists_axis
  let R (q : X) : ℝ := min (min (r q) (r' q)) (min (r₃ q) (C q).r) / 2
  have hR : ∀ q, 0 < R q := fun q =>
    half_pos (lt_min (lt_min (hr q) (hr' q)) (lt_min (hr₃ q) (C q).r_pos))
  have hR2 : ∀ q, 2 * R q ≤ r q ∧ 2 * R q ≤ r' q ∧ 2 * R q ≤ r₃ q ∧ 2 * R q ≤ (C q).r := fun q => by
    have k : 2 * R q = min (min (r q) (r' q)) (min (r₃ q) (C q).r) := by simp only [R]; ring
    rw [k]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun q : X => ball q (R q)) fun q _ => ball_mem_nhds _ (hR q)
  obtain ⟨β₁, hβ₁, hβT⟩ := exists_pos_le T (fun q => min (b q) (R q)) fun q _ => lt_min (hb q) (hR q)
  set β := min β₁ β₀
  have hβ : 0 < β := lt_min hβ₁ hβ₀
  have hβT := fun i hi => (min_le_left β₁ β₀).trans (hβT i hi)
  refine ⟨β, hβ, min_le_right _ _, fun p p' hpp hle hlim => ?_⟩
  -- the places of the first events
  obtain ⟨x₀, -, φ₁, hφ₁, hx₀⟩ := isCompact_univ.tendsto_subseq (x := fun n => (p n).2) fun n => mem_univ _
  obtain ⟨q, hqT, hq⟩ := mem_iUnion₂.1 (hT (mem_univ x₀))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hx₀.eventually_mem (isOpen_ball.mem_nhds hq))
  let φ₂ (n : ℕ) : ℕ := φ₁ (n + n₀)
  have hφ₂ : StrictMono φ₂ := fun i j hij => hφ₁ (by omega)
  have hxq : ∀ n, (p (φ₂ n)).2 ∈ ball q (R q) := fun n => hn₀ (n + n₀) (by omega)
  have hβR : β ≤ R q := (hβT q hqT).trans (min_le_right _ _)
  have hd : ∀ n, dist (p n).2 (p' n).2 ≤ β / 2 := fun n => (hpp n).le.trans (hle n)
  have hyq : ∀ n, (p' (φ₂ n)).2 ∈ ball q (2 * R q) := fun n => by
    have k1 := dist_triangle_left (p' (φ₂ n)).2 q (p (φ₂ n)).2
    rw [mem_ball]; linarith [hd (φ₂ n), mem_ball.1 (hxq n), hR q]
  obtain ⟨g1, g2, g3, g4⟩ := hR2 q
  have hxq2 : ∀ n, (p (φ₂ n)).2 ∈ ball q (2 * R q) := fun n => ball_subset_ball (by linarith [hR q]) (hxq n)
  -- the directions
  have h1 : ∀ n, ∃ c v, dist (p (φ₂ n)).2 c ≤ β / 2 ∧ (C q).g ((C q).coord c) v v = 1 ∧
      (C q).axis ((C q).coord c, v) (dist (p (φ₂ n)).2 (p' (φ₂ n)).2 / 2) = (C q).coord (p' (φ₂ n)).2 ∧
      (C q).axis ((C q).coord c, v) (-(dist (p (φ₂ n)).2 (p' (φ₂ n)).2 / 2)) = (C q).coord (p (φ₂ n)).2 := fun n => by
    rcases eq_or_ne (p (φ₂ n)).2 (p' (φ₂ n)).2 with h | h
    · set x := (p (φ₂ n)).2
      obtain ⟨w, hw⟩ := exists_ne (0 : E)
      have k1 := (C q).metric.lower _ ((C q).near x (ball_subset_ball g4 (hxq2 n))).2 w
      have k2 : 0 < (C q).g ((C q).coord x) w w := by
        have := (C q).metric.one_le
        have k3 : 0 < ‖w‖ ^ 2 := by positivity
        exact pos_of_mul_pos_right (k3.trans_le k1) (by linarith)
      let c := (√((C q).g ((C q).coord x) w w))⁻¹
      have k4 : (C q).g ((C q).coord x) (c • w) (c • w) = 1 := by
        simp only [map_smul, smul_apply, smul_eq_mul, c]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt k2.le, inv_mul_cancel₀ k2.ne']
      have k5 := (hax q x (ball_subset_ball g3 (hxq2 n)) (c • w) k4).1.1
      refine ⟨x, c • w, by rw [dist_self]; linarith, k4, ?_, ?_⟩
      · rw [← h, dist_self, zero_div, k5]
      · rw [← h, dist_self, zero_div, neg_zero, k5]
    · obtain ⟨c, v, k1, k2, k3, k4⟩ := hdir q _ (ball_subset_ball g2 (hxq2 n)) _ (ball_subset_ball g2 (hyq n)) h
      exact ⟨c, v, k1.trans (hd _), k2, k3, k4⟩
  choose c v hc hu hy hx using h1
  have hcq : ∀ n, c n ∈ closedBall q (3 / 2 * R q) := fun n => by
    have k1 := dist_triangle_left (c n) q (p (φ₂ n)).2
    rw [mem_closedBall]; linarith [hc n, mem_ball.1 (hxq n)]
  have hsub : closedBall q (3 / 2 * R q) ⊆ ball q (2 * R q) := closedBall_subset_ball (by linarith [hR q])
  have hcR : ∀ x ∈ ball q (2 * R q), (C q).coord x ∈ ball (extChartAt 𝓘(ℝ, E) q q) (C q).R := fun x hx =>
    ((C q).near x (ball_subset_ball g4 hx)).2
  let ν (n : ℕ) : ℝ := (p' n).1 - (p n).1 + dist (p n).2 (p' n).2
  let μ (n : ℕ) : ℝ := (p' n).1 - (p n).1 - dist (p n).2 (p' n).2
  have hν : ∀ n, ν n ∈ Icc 0 β := fun n =>
    ⟨by have := hpp n; have := dist_nonneg (x := (p n).2) (y := (p' n).2); simp only [Before, ν] at *; linarith,
      by simp only [ν]; linarith [hle n, hd n]⟩
  -- a common subsequence of the directions
  obtain ⟨⟨c₀, w₀, ν₀⟩, ⟨hc₀, hw₀, hν₀⟩, φ₃, hφ₃, hlim₃⟩ :=
    ((isCompact_closedBall q (3 / 2 * R q)).prod ((isCompact_closedBall (0 : E) (C q).K).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := β)))).tendsto_subseq (x := fun n => (c n, v n, ν (φ₂ n))) fun n =>
        ⟨hcq n, mem_closedBall_zero_iff.2 ((C q).norm_le_of_unit (hcR _ (hsub (hcq n))) (hu n)), hν _⟩
  have hc₀' := hsub hc₀
  have l1 : Tendsto (fun n => c (φ₃ n)) atTop (𝓝 c₀) := hlim₃.fst_nhds
  have l2 : Tendsto (fun n => v (φ₃ n)) atTop (𝓝 w₀) := hlim₃.snd_nhds.fst_nhds
  have l3 : Tendsto (fun n => ν (φ₂ (φ₃ n))) atTop (𝓝 ν₀) := hlim₃.snd_nhds.snd_nhds
  have l4 : Tendsto (fun n => (C q).coord (c (φ₃ n))) atTop (𝓝 ((C q).coord c₀)) :=
    ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) q).continuousAt ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) q).mem_nhds
      ((C q).near _ (ball_subset_ball g4 hc₀')).1)).tendsto.comp l1
  have hu₀ : (C q).g ((C q).coord c₀) w₀ w₀ = 1 := by
    have k1 := ((C q).contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hcR _ hc₀'))).continuousAt.tendsto.comp l4
    have k3 : Continuous fun x : (E →L[ℝ] E →L[ℝ] ℝ) × E => x.1 x.2 x.2 :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    have k4 := (k3.tendsto _).comp (k1.prodMk_nhds l2)
    exact tendsto_nhds_unique k4 (tendsto_const_nhds.congr fun n => (hu (φ₃ n)).symm)
  obtain ⟨A, v₀, ρ, K, hA⟩ := hadm q c₀ (ball_subset_ball g1 hc₀') w₀ hu₀
  have hA' := hA.mono ((hβT q hqT).trans (min_le_left _ _))
  have hφ : StrictMono fun n => φ₂ (φ₃ n) := hφ₂.comp hφ₃
  have hμpos : ∀ n, 0 < μ n := fun n => sub_pos.2 (hpp n)
  have hμν : ∀ n, μ n ≤ ν n := fun n => by
    have := dist_nonneg (x := (p n).2) (y := (p' n).2); simp only [μ, ν]; linarith
  have hμ0 : Tendsto μ atTop (𝓝 0) := by
    have k1 := hlim.sqrt
    rw [Real.sqrt_zero] at k1
    refine squeeze_zero (fun n => (hμpos n).le) (fun n => Real.le_sqrt_of_sq_le ?_) k1
    have k2 : ((p' n).1 - (p n).1) ^ 2 - dist (p n).2 (p' n).2 ^ 2 = μ n * ν n := by simp only [μ, ν]; ring
    rw [k2, sq]
    exact mul_le_mul_of_nonneg_left (hμν n) (hμpos n).le
  have l5 : Tendsto (fun n => ((C q).coord (c (φ₃ n)), v (φ₃ n))) atTop (𝓝 ((C q).coord c₀, w₀)) := l4.prodMk_nhds l2
  let N : Magnified (C q) A v₀ ρ K :=
    { good := hA'.good
      θ := fun n => ((C q).coord (c (φ₃ n)), v (φ₃ n))
      θ₀ := ((C q).coord c₀, w₀)
      μ := fun n => μ (φ₂ (φ₃ n))
      ν := fun n => ν (φ₂ (φ₃ n))
      ν₀ := ν₀
      β := β
      tendsto_θ := l5
      unit := fun n => hu _
      unit₀ := hu₀
      mem₀ := hA'.mem
      μ_pos := fun n => hμpos _
      μ_le := fun n => hμν _
      tendsto_μ := hμ0.comp hφ.tendsto_atTop
      tendsto_ν := l3
      β_pos := hβ
      β_le := hA'.le
      cover := (l5.eventually hA'.cover).mono fun n k => k (hu _) }
  refine ⟨_, hφ, q, C q, A, v₀, ρ, K, N, fun n => ((p (φ₂ (φ₃ n))).1 + (p' (φ₂ (φ₃ n))).1) / 2, rfl, fun n => ?_⟩
  have s1 : N.s n ((-1 / 2, -1 / 2, 0) : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) =
      -(dist (p (φ₂ (φ₃ n))).2 (p' (φ₂ (φ₃ n))).2 / 2) := by simp only [Magnified.s, N, μ, ν]; ring
  have s2 : N.s n ((1 / 2, 1 / 2, 0) : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) =
      dist (p (φ₂ (φ₃ n))).2 (p' (φ₂ (φ₃ n))).2 / 2 := by simp only [Magnified.s, N, μ, ν]; ring
  have t1 : N.t n ((-1 / 2, -1 / 2, 0) : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) =
      -(((p' (φ₂ (φ₃ n))).1 - (p (φ₂ (φ₃ n))).1) / 2) := by simp only [Magnified.t, N, μ, ν]; ring
  have t2 : N.t n ((1 / 2, 1 / 2, 0) : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) =
      ((p' (φ₂ (φ₃ n))).1 - (p (φ₂ (φ₃ n))).1) / 2 := by simp only [Magnified.t, N, μ, ν]; ring
  simp only [Magnified.event, s1, s2, t1, t2, smul_zero, RayChart.point_zero]
  constructor
  · refine Prod.ext (by simp only; ring) ?_
    exact ((congrArg _ (hx (φ₃ n))).trans ((C q).symm_coord (ball_subset_ball g4 (hxq2 _)))).symm
  · refine Prod.ext (by simp only; ring) ?_
    exact ((congrArg _ (hy (φ₃ n))).trans ((C q).symm_coord (ball_subset_ball g4 (hyq _)))).symm

/-- Lemma 7.1 without the coordinates of `Magnified`. The function `χ n` is the inverse of the coordinates. -/
theorem IsClosedRiemannian.exists_limit_order {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)] (hX : IsClosedRiemannian (d + 1) X) :
    ∃ β > 0, ∀ p p' : ℕ → ℝ × X, (∀ n, Before (p n) (p' n)) → (∀ n, (p' n).1 - (p n).1 ≤ β / 2) →
      Tendsto (fun n => ((p' n).1 - (p n).1) ^ 2 - dist (p n).2 (p' n).2 ^ 2) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (m : WaveForm (EuclideanSpace ℝ (Fin d))) (𝒞 : CausalOrder m.Point)
        (χ : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ × X) (P₀ Q₀ : m.Point),
        (∀ P Q, 𝒞.before P Q ↔ P.1.2.1 < Q.1.2.1 ∧ 0 < m.sep P Q) ∧
        (∀ P Q, 𝒞.le P Q ↔ P.1.2.1 ≤ Q.1.2.1 ∧ 0 ≤ m.sep P Q ∧ (P.1.2.1 = Q.1.2.1 → P.1.1 ≤ Q.1.1)) ∧
        (∀ A B C C' : m.Point, A ≠ B → m.Null A B → m.Null A C → m.Null B C → m.Null A C' → m.Null B C' →
          m.Null C C') ∧
        P₀.1 = (-1 / 2, -1 / 2, 0) ∧ Q₀.1 = (1 / 2, 1 / 2, 0) ∧
        (∀ n, χ n P₀ = p (φ n) ∧ χ n Q₀ = p' (φ n)) ∧
        (∃ K : Set m.Point, IsCompact K ∧ ∀ᶠ n in atTop, ∀ y : ℝ × X, Causal (p (φ n)) y → Causal y (p' (φ n)) →
          ∃ D ∈ K, χ n D.1 = y) ∧
        ∀ (P Q : m.Point) (a b : ℕ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)), Tendsto a atTop (𝓝 P.1) →
          Tendsto b atTop (𝓝 Q.1) →
          Tendsto (fun n => (((χ n (b n)).1 - (χ n (a n)).1) ^ 2 - dist (χ n (a n)).2 (χ n (b n)).2 ^ 2) /
            (((p' (φ n)).1 - (p (φ n)).1) ^ 2 - dist (p (φ n)).2 (p' (φ n)).2 ^ 2)) atTop (𝓝 (m.sep P Q)) ∧
          (𝒞.before P Q → ∀ᶠ n in atTop, Before (χ n (a n)) (χ n (b n))) ∧
          ((∃ᶠ n in atTop, Causal (χ n (a n)) (χ n (b n))) → 𝒞.le P Q) := by
  have := hX.compact
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  obtain ⟨β, hβ, -, h⟩ := exists_magnified (E := EuclideanSpace ℝ (Fin (d + 1))) (X := X) (m := d)
    finrank_euclideanSpace_fin hX.shortestPaths one_pos
  refine ⟨β, hβ, fun p p' h1 h2 h3 => ?_⟩
  obtain ⟨φ, hφ, q, C, A, v₀, ρ, K, N, τ, hN, hτ⟩ := h p p' h1 h2 h3
  -- the number `ν₀` is at most `β`, so the two ends are in the domain
  have hν : N.ν₀ ≤ β := by
    refine le_of_tendsto N.tendsto_ν (Eventually.of_forall fun n => ?_)
    obtain ⟨k1, k2⟩ := hτ n
    have k3 : (p' (φ n)).1 - (p (φ n)).1 = (N.μ n + N.ν n) / 2 := by
      rw [k1, k2]; simp only [Magnified.event, Magnified.t]; ring
    linarith [h2 (φ n), N.μ_pos n]
  have hdom : ∀ {v : ℝ}, |v| = 1 / 2 → v ∈ N.dom := fun {v} hv => by
    change |N.ν₀ * v| < N.β
    rw [abs_mul, abs_of_nonneg N.ν₀_nonneg, hv, hN]; linarith
  let χ (n : ℕ) (P : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × X := (τ n + (N.event n P).1, (N.event n P).2)
  have hB : ∀ n P Q, Before (χ n P) (χ n Q) ↔ Before (N.event n P) (N.event n Q) := fun n P Q => by
    simp only [Before, χ, add_sub_add_left_eq_sub]
  have hC : ∀ n P Q, Causal (χ n P) (χ n Q) ↔ Causal (N.event n P) (N.event n Q) := fun n P Q => by
    simp only [Causal, χ, add_sub_add_left_eq_sub]
  have hμν : ∀ᶠ n in atTop,
      ((p' (φ n)).1 - (p (φ n)).1) ^ 2 - dist (p (φ n)).2 (p' (φ n)).2 ^ 2 = N.a n ^ 2 := by
    filter_upwards [N.eventually_mem le_rfl (tendsto_const_nhds (x := (-1 / 2, -1 / 2, 0)))
      (tendsto_const_nhds (x := (1 / 2, 1 / 2, 0))) (hdom (by norm_num [abs_div])) (hdom (by norm_num))] with n k
    have k1 := N.sq_sub_sq k
    have k2 : N.val n (-1 / 2, -1 / 2, 0) (1 / 2, 1 / 2, 0) = 0 :=
      (map_zero (C.form A (N.args n (-1 / 2, -1 / 2, 0) (1 / 2, 1 / 2, 0)) (0, 0)))
    rw [k2] at k1
    rw [(hτ n).1, (hτ n).2]
    simp only [add_sub_add_left_eq_sub]
    refine k1.trans ?_
    norm_num
  obtain ⟨S, hS, hcov⟩ : ∃ S : Set N.wave.Point, IsCompact S ∧ ∀ᶠ n in atTop, ∀ y : ℝ × X, Causal (p (φ n)) y →
      Causal y (p' (φ n)) → ∃ D ∈ S, χ n D.1 = y := by
    obtain ⟨S, hS, h⟩ := N.exists_compact (P := (-1 / 2, -1 / 2, 0)) (Q := (1 / 2, 1 / 2, 0))
      (hdom (by norm_num [abs_div])) (hdom (by norm_num))
    refine ⟨S, hS, h.mono fun n h y h1 h2 => ?_⟩
    rw [(hτ n).1] at h1
    rw [(hτ n).2] at h2
    obtain ⟨D, hD, hDy⟩ := h (y.1 - τ n, y.2) (by simp only [Causal] at h1 ⊢; linarith)
      (by simp only [Causal] at h2 ⊢; linarith)
    refine ⟨D, hD, ?_⟩
    simp only [χ, hDy, add_sub_cancel]
  refine ⟨φ, hφ, N.wave, N.order hX.shortestPaths, χ, ⟨(-1 / 2, -1 / 2, 0), hdom (by norm_num [abs_div])⟩,
    ⟨(1 / 2, 1 / 2, 0), hdom (by norm_num)⟩, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun A B C D k => WaveForm.Null.trans (N.isOrder hX.shortestPaths) A.2 B.2 C.2 D.2 fun e => k (Subtype.ext e),
    rfl, rfl, fun n => ⟨(hτ n).1.symm, (hτ n).2.symm⟩, ⟨S, hS, hcov⟩,
    fun P Q a b ha hb => ⟨?_, fun k => ?_, fun k => ?_⟩⟩
  · have k1 := ((hb.fst_nhds.sub ha.fst_nhds).mul (hb.snd_nhds.fst_nhds.sub ha.snd_nhds.fst_nhds)).sub
      (N.tendsto_val le_rfl ha hb P.2 Q.2)
    refine k1.congr' (((N.eventually_mem le_rfl ha hb P.2 Q.2).and hμν).mono fun n ⟨k, k4⟩ => ?_)
    have k2 := N.sq_sub_sq k
    have k3 : (χ n (b n)).1 - (χ n (a n)).1 = N.t n (b n) - N.t n (a n) := add_sub_add_left_eq_sub _ _ _
    simp only [k4, k3]
    change _ = ((N.t n (b n) - N.t n (a n)) ^ 2 - dist (N.event n (a n)).2 (N.event n (b n)).2 ^ 2) / _
    rw [k2, mul_div_cancel_left₀ _ (pow_pos (N.a_pos n) 2).ne']
  · exact (N.eventually_before le_rfl ha hb P.2 Q.2 k).mono fun n k => (hB n _ _).2 k
  · obtain ⟨ψ, hψ, k1⟩ := extraction_of_frequently_atTop k
    have : (map ψ atTop).NeBot := inferInstance
    exact N.le_of_causal (l := map ψ atTop) hψ.tendsto_atTop (ha.mono_left hψ.tendsto_atTop)
      (hb.mono_left hψ.tendsto_atTop) P.2 Q.2 (eventually_map.2 (Eventually.of_forall fun n => (hC _ _ _).1 (k1 n)))

theorem IsClosedRiemannian.locallyExtendable {d : ℕ} {X : Type} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
    (hX : IsClosedRiemannian d X) : LocallyExtendable X := fun q =>
  have := hX.compact
  have := hX.manifold
  have := hX.distance
  have := hX.smooth
  let ⟨C, _⟩ := exists_rayChart (E := EuclideanSpace ℝ (Fin d)) q
  RayChart.exists_extension_point C hX.shortestPaths

end PhysicalMemory
