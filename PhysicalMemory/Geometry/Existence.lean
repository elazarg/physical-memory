module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import PhysicalMemory.Geometry.Riemannian

/-!
# Closed Riemannian manifolds exist

A check of the definition `IsClosedRiemannian`. Every compact connected smooth manifold has a Riemannian metric, and
with the distance of this metric it satisfies the definition. In particular this holds for the spheres.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Manifold Bundle Metric Filter
open scoped ContDiff Topology

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unit ball of a positive form on a finite-dimensional space is bounded. -/
theorem isVonNBounded_of_pos (φ : E →L[ℝ] E →L[ℝ] ℝ) (hφ : ∀ v, v ≠ 0 → 0 < φ v v) :
    Bornology.IsVonNBounded ℝ {v : E | φ v v < 1} := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨m, hm, hm'⟩ : ∃ m, 0 < m ∧ ∀ v ∈ sphere (0 : E) 1, m ≤ φ v v :=
    (isCompact_sphere _ _).exists_forall_le' (by fun_prop) fun v hv => hφ v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  refine (NormedSpace.isVonNBounded_closedBall ℝ E (max 1 m⁻¹)).subset fun v hv => ?_
  have hv : φ v v < 1 := hv
  rw [mem_closedBall_zero_iff]
  by_contra! h
  have h1 : 1 < ‖v‖ := (le_max_left _ _).trans_lt h
  have h2 : m⁻¹ < ‖v‖ := (le_max_right _ _).trans_lt h
  have h0 : 0 < ‖v‖ := by linarith
  have h3 := hm' (‖v‖⁻¹ • v) (by simp [norm_smul, h0.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h3
  have h4 : m * ‖v‖ ^ 2 ≤ φ v v := by
    calc m * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * φ v v)) * ‖v‖ ^ 2 := by gcongr
      _ = φ v v := by field_simp
  have h5 : 1 < m * ‖v‖ := by
    have := mul_lt_mul_of_pos_left h2 hm
    rwa [mul_inv_cancel₀ hm.ne'] at this
  nlinarith

end Form

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [IsManifold (𝓡 d) ∞ X]

/-- Smooth inner products of the tangent spaces. -/
abbrev SmoothMetric (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] :=
  ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)

/-- The symmetric positive forms of a tangent space. -/
def positiveForms (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] (x : X) :
    Set (TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ) :=
  {φ | (∀ v w, φ v w = φ w v) ∧ ∀ v, v ≠ 0 → 0 < φ v v}

/-- A tangent vector in the coordinates of the chart at `q`. -/
noncomputable def coord (q y : X) : TangentSpace (𝓡 d) y →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (trivializationAt (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x) q).continuousLinearMapAt ℝ y

/-- In a chart there is a metric with any given conformal factor. -/
theorem exists_localForm (q : X) {c : X → ℝ}
    (hc : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ c (chartAt (EuclideanSpace ℝ (Fin d)) q).source) (hpos : ∀ y, 0 < c y) :
    ∃ s : ∀ y : X, TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y →L[ℝ] ℝ,
      (∀ y v w, s y v w = c y * inner ℝ (coord (d := d) q y v) (coord (d := d) q y w)) ∧
      (∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) q).source, s y ∈ positiveForms d X y) ∧
      ContMDiffOn (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
        (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (E := fun x : X => TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ) y (s y))
        (chartAt (EuclideanSpace ℝ (Fin d)) q).source := by
  let F := EuclideanSpace ℝ (Fin d)
  let V (x : X) : Type := TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ
  let B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  let e := trivializationAt F (fun x : X => TangentSpace (𝓡 d) x) q
  let A (y : X) : F →L[ℝ] F := e.continuousLinearMapAt ℝ y
  let s' (y : X) : F →L[ℝ] F →L[ℝ] ℝ := c y • B.bilinearComp (A y) (A y)
  let s (y : X) : V y := s' y
  have hbase : e.baseSet = (chartAt F q).source := by simp [e, F]
  refine ⟨s, fun y v w => rfl, fun y hy => ⟨fun v w => ?_, fun v hv => ?_⟩, ?_⟩
  · exact congrArg (c y * ·) (real_inner_comm (A y w) (A y v))
  · refine mul_pos (hpos y) ((real_inner_self_pos (F := F) (x := A y v)).2 fun h => hv ?_)
    have h1 := e.symmL_continuousLinearMapAt (R := ℝ) (hbase ▸ hy) v
    rw [← h1]
    exact (congrArg (e.symmL ℝ y) h).trans (map_zero _)
  · rw [← hbase] at hc ⊢
    let e' := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) V q
    have he : e.baseSet ⊆ e'.baseSet := fun y hy => ⟨hy, hy, mem_univ y⟩
    refine (e'.contMDiffOn_section_iff e.open_baseSet he).2 ?_
    refine (hc.smul (contMDiffOn_const (c := B))).congr fun y hy => ?_
    ext v w
    have h1 : ∀ v, A y (e.symm y v) = v := fun v =>
      (congrArg (A y) (e.symmL_apply (R := ℝ) hy v).symm).trans (e.continuousLinearMapAt_symmL (R := ℝ) hy v)
    have h2 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := F) (F₂ := F) (F₃ := ℝ)
      (E₁ := fun x : X => TangentSpace (𝓡 d) x) (E₂ := fun x : X => TangentSpace (𝓡 d) x)
      (E₃ := Bundle.Trivial X ℝ) (x₀ := q) (x := y) (ϕ := s y) (v := v) (w := w) hy hy (mem_univ y)
    have h3 : ∀ z : ℝ, (trivializationAt ℝ (Bundle.Trivial X ℝ) q).linearMapAt ℝ y z = z := fun z => by simp
    refine h2.trans ((h3 _).trans ?_)
    change c y * B (A y (e.symm y v)) (A y (e.symm y w)) = c y * B v w
    rw [h1, h1]

/-- There is a metric with a given conformal factor on a closed set in the chart at `q`. -/
theorem exists_metric_of_factor [CompactSpace X] [T2Space X] (q : X) {c : X → ℝ}
    (hc : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ c (chartAt (EuclideanSpace ℝ (Fin d)) q).source) (hpos : ∀ y, 0 < c y)
    {K : Set X} (hK : IsClosed K) (hKq : K ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) q).source) :
    ∃ g : SmoothMetric d X, ∀ y ∈ K, ∀ v w,
      g.inner y v w = c y * inner ℝ (coord (d := d) q y v) (coord (d := d) q y w) := by
  let F := EuclideanSpace ℝ (Fin d)
  let V (x : X) : Type := TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ
  let P (x : X) : Set (V x) := {φ | φ ∈ positiveForms d X x ∧
    (x ∈ K → ∀ v w, φ v w = c x * inner ℝ (coord (d := d) q x v) (coord (d := d) q x w))}
  have hP : ∀ x, Convex ℝ (P x) := by
    rintro x φ ⟨⟨h1, h2⟩, h2'⟩ ψ ⟨⟨h3, h4⟩, h4'⟩ a b ha hb hab
    refine ⟨⟨fun v w => ?_, fun v hv => ?_⟩, fun hx v w => ?_⟩
    · change a * φ v w + b * ψ v w = a * φ w v + b * ψ w v
      rw [h1, h3]
    · change 0 < a * φ v v + b * ψ v v
      have h5 := h2 v hv
      have h6 := h4 v hv
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab; subst hab; simpa using h6
      · have : 0 ≤ b * ψ v v := by positivity
        have : 0 < a * φ v v := by positivity
        linarith
    · change a * φ v w + b * ψ v w = _
      rw [h2' hx, h4' hx, ← add_mul, hab, one_mul]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 d)
    (F_fiber := F →L[ℝ] F →L[ℝ] ℝ) V P hP fun x₀ => by
      by_cases hx : x₀ ∈ K
      · obtain ⟨s, h1, h2, h3⟩ := exists_localForm q hc hpos
        exact ⟨_, (chartAt F q).open_source.mem_nhds (hKq hx), s, h3, fun y hy => ⟨h2 y hy, fun _ => h1 y⟩⟩
      · obtain ⟨s, h1, h2, h3⟩ := exists_localForm (d := d) x₀ (c := fun _ : X => (1 : ℝ)) contMDiffOn_const
          fun _ => one_pos
        exact ⟨_, inter_mem ((chartAt F x₀).open_source.mem_nhds (mem_chart_source F x₀)) (hK.isOpen_compl.mem_nhds hx),
          s, h3.mono inter_subset_left, fun y hy => ⟨h2 y hy.1, fun h => absurd h hy.2⟩⟩
  exact ⟨⟨s, fun x => (hs x).1.1, fun x => (hs x).1.2, fun x => isVonNBounded_of_pos (E := F) (s x) (hs x).1.2,
    s.contMDiff⟩, fun y hy => (hs y).2 hy⟩

theorem exists_metric [CompactSpace X] [T2Space X] : Nonempty (SmoothMetric d X) := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨q⟩⟩
  · exact ⟨⟨fun x => h.elim x, fun x => h.elim x, fun x => h.elim x, fun x => h.elim x, fun x => h.elim x⟩⟩
  · obtain ⟨g, -⟩ := exists_metric_of_factor (d := d) q (c := fun _ : X => (1 : ℝ)) contMDiffOn_const
      (fun _ => one_pos) isClosed_empty (empty_subset _)
    exact ⟨g⟩

/-- The distance of a Riemannian metric on a connected manifold. Its topology is the given one. -/
noncomputable abbrev metricSpaceOf [T3Space X] [ConnectedSpace X] (g : SmoothMetric d X) : MetricSpace X :=
  letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  haveI : IsManifold (𝓡 d) 1 X := .of_le (n := ∞) (by simp)
  letI m : EMetricSpace X := .ofRiemannianMetric (𝓡 d) X
  (@EMetricSpace.toMetricSpace X m fun x y => by
    have h : Metric.eball x ⊤ = univ := isClopen_eball_top.eq_univ ⟨x, by simp⟩
    have h1 : y ∈ Metric.eball x ⊤ := h ▸ mem_univ y
    exact (edist_comm x y ▸ Metric.mem_eball.1 h1).ne).replaceTopology rfl

theorem isClosedRiemannian_of_metric [CompactSpace X] [T3Space X] [ConnectedSpace X] (g : SmoothMetric d X) :
    letI : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
    letI : MetricSpace X := metricSpaceOf g
    IsClosedRiemannian d X := by
  let : RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x) := ⟨g.toRiemannianMetric⟩
  let : MetricSpace X := metricSpaceOf g
  exact ⟨inferInstance, inferInstance, ⟨fun x y => rfl⟩, inferInstance, inferInstance⟩

theorem connectedSpace_sphere (hd : 1 ≤ d) : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d + 1)
  exact isConnected_iff_connectedSpace.1 (isConnected_sphere h 0 zero_le_one)

/-- The sphere of dimension `d ≥ 1` is a connected closed Riemannian manifold, with some metric. -/
theorem exists_isClosedRiemannian_sphere (hd : 1 ≤ d) :
    ∃ g : SmoothMetric d (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      letI : RiemannianBundle (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => TangentSpace (𝓡 d) x) :=
        ⟨g.toRiemannianMetric⟩
      haveI := connectedSpace_sphere hd
      letI : MetricSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := metricSpaceOf g
      IsClosedRiemannian d (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have := connectedSpace_sphere hd
  obtain ⟨g⟩ := exists_metric (d := d) (X := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  exact ⟨g, isClosedRiemannian_of_metric g⟩

end PhysicalMemory
