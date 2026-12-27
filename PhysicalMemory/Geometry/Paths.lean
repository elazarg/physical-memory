module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Geometry.Manifold.ChartedSpace
public import PhysicalMemory.Free
public import PhysicalMemory.Geometry.Extension

/-!
# Consequences of shortest paths that do not branch

If any two points of a space are joined by a shortest path, shortest paths do not branch, and small spheres have at
least three points, then the space is `Wide`. A circle has shortest paths that do not branch, and its small spheres
have two points. In a manifold of dimension at least two, small spheres are uncountable. That shortest paths do not
branch is a local property.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- Around every point there are arbitrarily small spheres with three points. In a manifold this says that the dimension
is at least two. -/
def ThreePoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∀ ρ > 0, ∃ ε > 0, ε < ρ ∧ ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist x a = ε ∧ dist x b = ε ∧ dist x c = ε

variable {X : Type} [MetricSpace X]

/-- A shortest path from the center of a sphere to one of its points, seen from two other points. -/
theorem NonBranching.isSide (hX : NonBranching X) {x a b c : X} {σ : ℝ → X} {ε δ ρ : ℝ} (hερ : ε < ρ) (hδ : δ ≤ ε)
    (h0 : σ 0 = x) (h1 : σ ε = a) (hσ : ∀ s ∈ Icc 0 ε, ∀ t ∈ Icc 0 ε, dist (σ s) (σ t) = |t - s|)
    (hb : dist x b = ε) (hc : dist x c = ε) (hab : 2 * δ ≤ dist a b) (hac : 2 * δ ≤ dist a c)
    (hbc : 2 * δ ≤ dist b c) : IsSide x ρ δ σ := by
  have m : ∀ {r}, r ∈ Ioo 0 δ → r ∈ Icc 0 ε := fun h => ⟨h.1.le, h.2.le.trans hδ⟩
  have hd : ∀ r ∈ Ioo 0 δ, dist x (σ r) = r := fun r hr => by
    rw [← h0, hσ 0 ⟨le_rfl, (m hr).1.trans (m hr).2⟩ r (m hr), sub_zero, abs_of_pos hr.1]
  have ha : ∀ r ∈ Ioo 0 δ, dist (σ r) a = ε - r := fun r hr => by
    rw [← h1, hσ r (m hr) ε ⟨(m hr).1.trans (m hr).2, le_rfl⟩, abs_of_nonneg (sub_nonneg.2 (m hr).2)]
  -- the distance of a point of the path from a point of the sphere
  have hy : ∀ {y}, dist x y = ε → ∀ r ∈ Ioo 0 δ, ε - r ≤ dist (σ r) y ∧ dist (σ r) y ≤ ε + r := fun {y} hy r hr => by
    have h2 := dist_triangle x (σ r) y
    have h3 := dist_triangle_left (σ r) y x
    rw [hd r hr, hy] at h2 h3
    constructor <;> linarith
  have key : ∀ {y}, dist x y = ε → 2 * δ ≤ dist a y → ∀ r ∈ Ioo 0 δ, ∀ s ∈ Ioo 0 δ, r < s →
      dist (σ r) y < s - r + dist (σ s) y := fun {y} hxy hay r hr s hs hrs => by
    have h2 : dist (σ r) (σ s) = s - r := by rw [hσ r (m hr) s (m hs), abs_of_pos (sub_pos.2 hrs)]
    have h3 := dist_triangle (σ r) (σ s) y
    rw [h2] at h3
    refine lt_of_le_of_ne h3 fun h => ?_
    have h4 := hX (σ r) (σ s) a y (fun h' => by rw [h', dist_self] at h2; linarith)
      (by rw [h2, ha r hr, ha s hs]; ring) (by rw [h2, h])
    have h5 := hy hxy s hs
    rw [ha s hs] at h4
    have h6 : |ε - s - dist (σ s) y| ≤ 2 * s := abs_le.2 ⟨by linarith, by linarith [hs.1]⟩
    linarith [hs.2]
  refine ⟨b, c, hb.trans_lt hερ, hc.trans_lt hερ, hd, fun r hr => ?_, fun r hr s hs hrs =>
    ⟨key hb hab r hr s hs hrs, key hc hac r hr s hs hrs⟩⟩
  have h2 := hy hb r hr
  have h3 := hy hc r hr
  refine lt_of_lt_of_le (abs_lt.2 ⟨?_, ?_⟩) hbc <;> linarith [hr.2]

theorem wide_of_nonBranching (hS : ShortestPaths X) (hX : NonBranching X) (h3 : ThreePoints X) : Wide X := by
  intro x ρ hρ
  obtain ⟨ε, hε, hερ, a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h3 x ρ hρ
  let δ := min ε (min (dist a b) (min (dist a c) (dist b c)) / 2)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ : 0 < δ := lt_min hε (half_pos (lt_min (dist_pos.2 hab) (lt_min (dist_pos.2 hac) (dist_pos.2 hbc))))
  have h2 : 2 * δ ≤ min (dist a b) (min (dist a c) (dist b c)) := by
    have : δ ≤ min (dist a b) (min (dist a c) (dist b c)) / 2 := min_le_right _ _
    linarith
  have h2ab := h2.trans (min_le_left _ _)
  have h2ac := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2bc := h2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ, h0, h1, hσ⟩ := hS x a
  obtain ⟨σ', h0', h1', hσ'⟩ := hS x b
  rw [ha] at h1 hσ
  rw [hb] at h1' hσ'
  have m : ∀ {r}, r ∈ Ioo 0 δ → r ∈ Icc 0 ε := fun h => ⟨h.1.le, h.2.le.trans hδε⟩
  have m0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
  have m1 : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  -- the paths to two points of the sphere are not in line anywhere
  have key : ∀ {a b : X} {σ σ' : ℝ → X}, a ≠ b → σ 0 = x → σ ε = a → σ' 0 = x → σ' ε = b →
      (∀ s ∈ Icc 0 ε, ∀ t ∈ Icc 0 ε, dist (σ s) (σ t) = |t - s|) →
      (∀ s ∈ Icc 0 ε, ∀ t ∈ Icc 0 ε, dist (σ' s) (σ' t) = |t - s|) →
      ∀ r ∈ Ioo 0 δ, ∀ s ∈ Ioo 0 δ, s ≤ r → r - s < dist (σ r) (σ' s) := by
    intro a b σ σ' hab h0 h1 h0' h1' hσ hσ' r hr s hs hsr
    have e1 : dist x (σ r) = r := by rw [← h0, hσ 0 m0 r (m hr), sub_zero, abs_of_pos hr.1]
    have e2 : dist x (σ' s) = s := by rw [← h0', hσ' 0 m0 s (m hs), sub_zero, abs_of_pos hs.1]
    have e3 : dist (σ r) a = ε - r := by rw [← h1, hσ r (m hr) ε m1, abs_of_nonneg (sub_nonneg.2 (m hr).2)]
    have e4 : dist (σ' s) b = ε - s := by rw [← h1', hσ' s (m hs) ε m1, abs_of_nonneg (sub_nonneg.2 (m hs).2)]
    have e5 : dist x a = ε := by rw [← h0, ← h1, hσ 0 m0 ε m1, sub_zero, abs_of_pos hε]
    have e6 : dist x b = ε := by rw [← h0', ← h1', hσ' 0 m0 ε m1, sub_zero, abs_of_pos hε]
    by_contra! h
    have e7 : dist (σ' s) a = ε - s := by
      have h4 := dist_triangle_left (σ' s) a (σ r)
      have h5 := dist_triangle x (σ' s) a
      rw [e3] at h4; rw [e2, e5] at h5
      linarith
    have h4 := hX x (σ' s) a b (fun h' => by rw [← h', dist_self] at e2; exact hs.1.ne e2)
      (by rw [e5, e2, e7]; ring) (by rw [e6, e2, e4]; ring)
    rw [e7, e4, sub_self, abs_zero] at h4
    exact hab (dist_eq_zero.1 h4.symm)
  refine ⟨δ, hδ, hδε.trans_lt hερ, σ, σ', hX.isSide hερ hδε h0 h1 hσ hb hc h2ab h2ac h2bc,
    hX.isSide hερ hδε h0' h1' hσ' ha hc (by rwa [dist_comm]) h2bc h2ac, fun r hr s hs => ?_⟩
  rcases le_total s r with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact key hab h0 h1 h0' h1' hσ hσ' r hr s hs h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), dist_comm]
    exact key hab.symm h0' h1' h0 h1 hσ' hσ s hs r hr h

/-- Close to `q`, two shortest paths of the same length that agree up to a point end at the same point. -/
def LocallyNonBranching (X : Type*) [MetricSpace X] : Prop :=
  ∀ q : X, ∃ r > 0, ∀ x ∈ Metric.ball q r, ∀ y ∈ Metric.ball q r, ∀ z ∈ Metric.ball q r, ∀ z' ∈ Metric.ball q r, x ≠ y →
    dist x z = dist x y + dist y z → dist x z' = dist x y + dist y z' → dist y z = dist y z' → z = z'

theorem NonBranching.locally (hX : NonBranching X) : LocallyNonBranching X :=
  fun _ => ⟨1, one_pos, fun x _ y _ z _ z' _ hxy hz hz' h => by
    have := hX x y z z' hxy hz hz'
    rw [h, sub_self, abs_zero] at this
    exact dist_eq_zero.1 this.symm⟩

theorem LocallyNonBranching.nonBranching (hX : LocallyNonBranching X) (hS : ShortestPaths X) : NonBranching X := by
  -- it is enough to follow the longer path to the end of the shorter one
  have key : ∀ x y z z' : X, x ≠ y → dist x z = dist x y + dist y z → dist x z' = dist x y + dist y z' →
      dist y z ≤ dist y z' → |dist y z - dist y z'| = dist z z' := by
    intro x y z z' hxy hz hz' hle
    obtain ⟨σ, h0, h1, hσ⟩ := hS y z
    obtain ⟨σ', h0', h1', hσ'⟩ := hS y z'
    let b := dist y z
    have hb : 0 ≤ b := dist_nonneg
    have hle : b ≤ dist y z' := hle
    have m : ∀ {t}, t ∈ Icc 0 b → t ∈ Icc 0 (dist y z') := fun h => ⟨h.1, h.2.trans hle⟩
    -- the distance from `x` along both paths
    have hx : ∀ {σ : ℝ → X} {z : X}, dist x z = dist x y + dist y z → σ 0 = y → σ (dist y z) = z →
        (∀ s ∈ Icc 0 (dist y z), ∀ t ∈ Icc 0 (dist y z), dist (σ s) (σ t) = |t - s|) →
        ∀ t ∈ Icc 0 (dist y z), dist x (σ t) = dist x y + t := fun {σ z} hz h0 h1 hσ t ht => by
      have e1 : dist y (σ t) = t := by rw [← h0, hσ 0 ⟨le_rfl, dist_nonneg⟩ t ht, sub_zero, abs_of_nonneg ht.1]
      have e2 : dist (σ t) z = dist y z - t := by
        conv_lhs => rw [← h1]
        rw [hσ t ht _ ⟨dist_nonneg, le_rfl⟩, abs_of_nonneg (sub_nonneg.2 ht.2)]
      have := dist_triangle x (σ t) z
      have := dist_triangle x y (σ t)
      linarith
    have hx1 := hx hz h0 h1 hσ
    have hx2 := hx hz' h0' h1' hσ'
    have hc : ContinuousOn σ (Icc 0 b) := LipschitzOnWith.continuousOn (K := 1) <| .of_dist_le_mul fun s hs t ht => by
      rw [hσ s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
    have hc' : ContinuousOn σ' (Icc 0 b) := LipschitzOnWith.continuousOn (K := 1) <| .of_dist_le_mul fun s hs t ht => by
      rw [hσ' s (m hs) t (m ht), NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
    have hall : Icc 0 b ⊆ {t | σ t = σ' t} := by
      refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (h0.trans h0'.symm) fun t ⟨ht, ht1⟩ u hu => ?_
      · have h := (hc.prodMk hc').preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
        convert h using 1
        ext t; simp [and_comm]
      · -- a point `x₁` before `σ t` on the common path, and the next points of both paths
        have ht' : t ∈ Icc 0 b := ⟨ht1.1, ht1.2.le⟩
        have ht : σ t = σ' t := ht
        obtain ⟨r, hr, h⟩ := hX (σ t)
        have hpos : 0 < dist x (σ t) := by rw [hx1 t ht']; linarith [dist_pos.2 hxy, ht1.1]
        obtain ⟨τ, k0, k1, hτ⟩ := hS x (σ t)
        let η := min (r / 2) (dist x (σ t))
        have hη : 0 < η := lt_min (half_pos hr) hpos
        have hη1 : η ≤ dist x (σ t) := min_le_right _ _
        have hηr : η < r := (min_le_left _ _).trans_lt (half_lt_self hr)
        have mτ : dist x (σ t) - η ∈ Icc 0 (dist x (σ t)) := ⟨by linarith, by linarith⟩
        let x₁ := τ (dist x (σ t) - η)
        have e1 : dist x x₁ = dist x (σ t) - η := by
          have := hτ 0 ⟨le_rfl, dist_nonneg⟩ _ mτ
          rwa [k0, sub_zero, abs_of_nonneg mτ.1] at this
        have e2 : dist x₁ (σ t) = η := by
          have := hτ _ mτ _ ⟨dist_nonneg, le_rfl⟩
          rwa [k1, sub_sub_cancel, abs_of_pos hη] at this
        let v := min (min u b) (t + r / 2)
        have htv : t < v := lt_min (lt_min hu ht1.2) (by linarith)
        have hv : v ∈ Icc 0 b := ⟨ht1.1.trans htv.le, (min_le_left _ _).trans (min_le_right _ _)⟩
        have hvr : v - t < r := by have : v ≤ t + r / 2 := min_le_right _ _; linarith
        have e3 : ∀ {p}, dist x p = dist x y + v → dist (σ t) p = v - t → dist x₁ p = dist x₁ (σ t) + dist (σ t) p := by
          intro p hp hp'
          have h2 := dist_triangle x x₁ p
          have h3 := dist_triangle x₁ (σ t) p
          rw [hx1 t ht'] at e1
          linarith
        have d1 : dist (σ t) (σ v) = v - t := by rw [hσ t ht' v hv, abs_of_pos (sub_pos.2 htv)]
        have d2 : dist (σ t) (σ' v) = v - t := by rw [ht, hσ' t (m ht') v (m hv), abs_of_pos (sub_pos.2 htv)]
        refine ⟨v, h x₁ (by rwa [Metric.mem_ball, e2]) (σ t) (Metric.mem_ball_self hr) (σ v)
          (by rwa [Metric.mem_ball', d1]) (σ' v) (by rwa [Metric.mem_ball', d2]) (fun h' => ?_)
          (e3 (hx1 v hv) d1) (e3 (hx2 v (m hv)) d2) (d1.trans d2.symm), htv, (min_le_left _ _).trans (min_le_left _ _)⟩
        rw [h', dist_self] at e2; exact hη.ne e2
    have h2 : z = σ' b := h1.symm.trans (hall ⟨hb, le_rfl⟩)
    have h3 := hσ' b (m ⟨hb, le_rfl⟩) _ ⟨dist_nonneg, le_rfl⟩
    rw [h1', ← h2] at h3
    rw [h3, abs_sub_comm]
  intro x y z z' hxy hz hz'
  rcases le_total (dist y z) (dist y z') with h | h
  · exact key x y z z' hxy hz hz' h
  · rw [abs_sub_comm, dist_comm z z']; exact key x y z' z hxy hz' hz h

/-- In a manifold of dimension at least two, a countable set does not separate a point from the points close to it. -/
theorem threePoints_of_chartedSpace {d : ℕ} (hd : 2 ≤ d) [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] :
    ThreePoints X := by
  intro x ρ hρ
  -- a neighborhood of `x` as the image of the whole space
  let c := chartAt (EuclideanSpace ℝ (Fin d)) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target (c x) (mem_chart_target _ x)
  let e : EuclideanSpace ℝ (Fin d) → X := fun v => c.symm (OpenPartialHomeomorph.univBall (c x) r v)
  have hin : ∀ v, OpenPartialHomeomorph.univBall (c x) r v ∈ c.target := fun v => hball (by
    rw [← OpenPartialHomeomorph.univBall_target (c x) hr]
    exact (OpenPartialHomeomorph.univBall (c x) r).map_source (by simp))
  have he : Continuous e := c.continuousOn_symm.comp_continuous (OpenPartialHomeomorph.continuous_univBall _ _) hin
  have hinj : Function.Injective e := fun v w h =>
    (OpenPartialHomeomorph.univBall (c x) r).injOn (by simp) (by simp) (c.symm.injOn (hin v) (hin w) h)
  have he0 : e 0 = x := by simp [e, c]
  let i₀ : Fin d := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hv : 0 < dist x (e v) := dist_pos.2 fun h => by
    have := hinj (he0.trans h)
    simpa [v] using congrArg norm this
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hρ hv)
  have hεv : ε < dist x (e v) := hε'.trans_le (min_le_right _ _)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {w | dist x (e w) = ε}
  have hS : ¬ S.Countable := by
    intro hS
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
    have hconn := (hS.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Sᶜ := fun h => by
      have h : dist x (e 0) = ε := h
      rw [he0, dist_self] at h; exact hε.ne h
    obtain ⟨w, hw, h⟩ := hconn.intermediate_value h0 (show v ∈ Sᶜ from fun h => hεv.ne' h)
      (continuous_const.dist he).continuousOn (show ε ∈ Icc (dist x (e 0)) (dist x (e v)) from
        ⟨by rw [he0, dist_self]; exact hε.le, hεv.le⟩)
    exact hw h
  have hinf : S.Infinite := fun h => hS h.countable
  obtain ⟨T, hT, hT3⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT3
  exact ⟨ε, hε, hε'.trans_le (min_le_left _ _), e a, e b, e c, hinj.ne hab, hinj.ne hac, hinj.ne hbc,
    hT (by simp), hT (by simp), hT (by simp)⟩

theorem wide_of_chartedSpace {d : ℕ} (hd : 2 ≤ d) [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] (hS : ShortestPaths X)
    (hX : LocallyNonBranching X) : Wide X :=
  wide_of_nonBranching hS (hX.nonBranching hS) (threePoints_of_chartedSpace hd)

end PhysicalMemory
