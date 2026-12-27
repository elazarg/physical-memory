module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import PhysicalMemory.Geometry.Flow
public import PhysicalMemory.Geometry.LocalMetric

/-!
# Short paths and their ends

Close to a point of a chart, the shortest path between two points is continuously differentiable `n` times in the two
points, if the metric is so `n + 1` times. It
is also determined by its position and velocity in the middle, and every point and small velocity occur. So there are
shortest paths through every point in every direction, on both sides of the point.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The position at the time `t` if `v.1` is the position at the time `0` and `S v` the velocity. -/
noncomputable def position (S : E × E → C(Times, E)) (v : E × E) (t : ℝ) : E := v.1 + ∫ u in (0)..t, extend (S v) u

/-- The first and the last time. -/
def first : Times := ⟨-1, by norm_num, by norm_num⟩
@[inherit_doc first]
def last : Times := ⟨1, by norm_num, by norm_num⟩

/-- The velocity on the times from `-1` to `1`. -/
noncomputable def rescale {p : ℝ → E} (hp : Continuous p) (ℓ : ℝ) : C(Times, E) :=
  ⟨fun s => (ℓ / 2) • p (ℓ / 2 * s + ℓ / 2), by fun_prop⟩

/-- Coordinates for the short paths close to `o`. The map `e` takes the position and the velocity in the middle to the
two ends, and `S` gives the velocity at all times. They are continuously differentiable `n` times. -/
structure Segments (D : E → E → ℝ) (o : E) (R : ℝ) (S : E × E → C(Times, E))
    (e : OpenPartialHomeomorph (E × E) (E × E)) (n : ℕ) : Prop where
  one_le : 1 ≤ n
  mem_source : (o, 0) ∈ e.source
  apply_rest : e (o, 0) = (o, o)
  contDiffOn_velocity : ContDiffOn ℝ n S e.source
  contDiffOn : ContDiffOn ℝ n e e.source
  contDiffOn_symm : ContDiffOn ℝ n e.symm e.target
  apply : ∀ v ∈ e.source, e v = (position S v (-1), position S v 1)
  path : ∀ v ∈ e.source, (e v).1 ≠ (e v).2 → ∃ γ p : ℝ → E, IsShortest D o R γ (D (e v).1 (e v).2) ∧ Continuous p ∧
    (∀ t, HasDerivAt γ (p t) t) ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      position S v s = γ (D (e v).1 (e v).2 / 2 * s + D (e v).1 (e v).2 / 2) ∧
      extend (S v) s = (D (e v).1 (e v).2 / 2) • p (D (e v).1 (e v).2 / 2 * s + D (e v).1 (e v).2 / 2)
  /-- Every shortest path with ends in the target comes from its middle. -/
  unique : ∀ {γ p : ℝ → E} {ℓ : ℝ}, IsShortest D o R γ ℓ → ∀ hp : Continuous p, (∀ t, HasDerivAt γ (p t) t) →
    (γ 0, γ ℓ) ∈ e.target → e.symm (γ 0, γ ℓ) = (γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)) ∧
      S (e.symm (γ 0, γ ℓ)) = rescale hp ℓ
  middle : ∀ v ∈ e.source, extend (S v) 0 = v.2
  rest : ∀ v ∈ e.source, (e v).1 = (e v).2 → v = ((e v).1, 0) ∧ S v = 0

section Rescale

variable {D : E → E → ℝ} {o : E} {R ℓ : ℝ} {γ p : ℝ → E}

theorem extend_rescale (hp : Continuous p) (ℓ : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    extend (rescale hp ℓ) t = (ℓ / 2) • p (ℓ / 2 * t + ℓ / 2) := extend_of_mem _ ht

theorem mem_Icc_rescale (hℓ : 0 < ℓ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ℓ / 2 * t + ℓ / 2 ∈ Icc 0 ℓ := by
  constructor <;> nlinarith [ht.1, ht.2]

theorem uIcc_subset_times {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : uIcc 0 t ⊆ Icc (-1 : ℝ) 1 :=
  ordConnected_Icc.uIcc_subset (by norm_num) ht

theorem integral_rescale [CompleteSpace E] (hp : Continuous p) (hd : ∀ t, HasDerivAt γ (p t) t) (ℓ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : γ (ℓ / 2) + ∫ u in (0)..t, extend (rescale hp ℓ) u = γ (ℓ / 2 * t + ℓ / 2) := by
  have h1 : ∀ u, HasDerivAt (fun u => γ (ℓ / 2 * u + ℓ / 2)) ((ℓ / 2) • p (ℓ / 2 * u + ℓ / 2)) u := fun u =>
    HasDerivAt.scomp u (hd _) (by simpa using ((hasDerivAt_id u).const_mul (ℓ / 2)).add_const (ℓ / 2))
  have h2 : ∫ u in (0)..t, extend (rescale hp ℓ) u = γ (ℓ / 2 * t + ℓ / 2) - γ (ℓ / 2 * 0 + ℓ / 2) := by
    rw [← integral_eq_sub_of_hasDerivAt (fun u _ => h1 u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact integral_congr fun u hu => extend_rescale hp ℓ (uIcc_subset_times ht hu)
  rw [h2, mul_zero, zero_add, add_sub_cancel]

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {K : ℝ}

/-- The velocity of a shortest path solves the equation. -/
theorem LocalMetric.defect_eq_zero [FiniteDimensional ℝ E] (H : LocalMetric D g g' o R K)
    (hg : ContDiffOn ℝ 2 g (ball o R)) (hγ : IsShortest D o R γ ℓ) (hp : Continuous p)
    (hd : ∀ t, HasDerivAt γ (p t) t) : defect g ((γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)), rescale hp ℓ) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hℓ := hγ.pos
  set v : (E × E) × C(Times, E) := ((γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)), rescale hp ℓ) with hv
  have hlift : ∀ s : Times, lift E v s = (γ (ℓ / 2 * s + ℓ / 2), (ℓ / 2) • p (ℓ / 2 * s + ℓ / 2)) := fun s => by
    rw [lift_apply]; exact Prod.ext (integral_rescale hp hd ℓ s.2) rfl
  have hr : ∀ s, lift E v s ∈ ball o R ×ˢ (univ : Set E) := fun s => by
    rw [hlift]; exact ⟨hγ.mem _ (mem_Icc_rescale hℓ s.2), mem_univ _⟩
  ext s x
  have h1 := H.equation hγ hp hd x (s := ℓ / 2) (t := ℓ / 2 * s + ℓ / 2) ⟨by linarith, by linarith⟩
    (mem_Icc_rescale hℓ s.2)
  have h2 : (∫ u in (0)..(s : ℝ), extend (superpose Times (force g) (lift E v)) u) x =
      ∫ u in (0)..(s : ℝ), (ℓ / 2) * ((ℓ / 2) * g' (γ (ℓ / 2 * u + ℓ / 2)) x (p (ℓ / 2 * u + ℓ / 2))
        (p (ℓ / 2 * u + ℓ / 2))) := by
    rw [ContinuousLinearMap.intervalIntegral_apply ((continuous_extend _).intervalIntegrable _ _)]
    refine integral_congr fun u hu => ?_
    have hu := uIcc_subset_times s.2 hu
    rw [extend_of_mem _ hu, superpose_apply (contDiffOn_force isOpen_ball hg).continuousOn hr, hlift, force_apply,
      (H.hasFDerivAt _ (hγ.mem _ (mem_Icc_rescale hℓ hu))).fderiv]
    simp only [map_smul, smul_apply, smul_eq_mul]
  have h3 := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := (s : ℝ))
    (f := fun u => g' (γ u) x (p u) (p u)) (ℓ / 2) (ℓ / 2)
  change (superpose Times (momentum g) (lift E v) s) x - momentum g v.1 x -
    (∫ u in (0)..(s : ℝ), extend (superpose Times (force g) (lift E v)) u) x = 0
  rw [h2, superpose_apply (contDiffOn_momentum hg).continuousOn hr, hlift]
  simp only [intervalIntegral.integral_const_mul, momentum, hv, smul_apply, map_smul, smul_eq_mul]
  rw [mul_zero, zero_add] at h3
  rw [h3, ← h1]; ring

end Rescale

variable {D : E → E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {g' : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {o : E} {R K : ℝ}

theorem LocalMetric.dist_le (H : LocalMetric D g g' o R K) {a b : E} (ha : a ∈ ball o R) (hb : b ∈ ball o R)
    (h1 : ‖b - a‖ ≤ 1) : D a b ≤ 2 * K * ‖b - a‖ := by
  have hK := H.one_le
  have h2 := (abs_le.1 (H.near a ha b hb)).2
  have h3 := (abs_le.1 (abs_apply_le_of_le (H.bound a ha) (le_refl ‖b - a‖) (le_refl ‖b - a‖))).2
  have h4 : ‖b - a‖ ^ 3 ≤ ‖b - a‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) h1 (by norm_num)
  have h5 : K * ‖b - a‖ ^ 3 ≤ K * ‖b - a‖ ^ 2 := by gcongr
  have h6 : K * ‖b - a‖ ^ 2 ≤ K ^ 2 * ‖b - a‖ ^ 2 := by gcongr; nlinarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg ‖b - a‖)]

theorem LocalMetric.dist_self (H : LocalMetric D g g' o R K) {a : E} (ha : a ∈ ball o R) : D a a = 0 := by
  have h := H.near a ha a ha
  simpa using h

/-- The change from the middle to the ends for constant velocities. -/
noncomputable def endsEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) ≃L[ℝ] E × E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ E E - .snd ℝ E E).prod (.fst ℝ E E + .snd ℝ E E))
    ((2⁻¹ : ℝ) • ((ContinuousLinearMap.fst ℝ E E + .snd ℝ E E).prod (.snd ℝ E E - .fst ℝ E E)))
    (by ext x <;> simp [← two_smul ℝ x, smul_smul])
    (by ext x <;> simp <;> module)

theorem LocalMetric.exists_segments [FiniteDimensional ℝ E] (H : LocalMetric D g g' o R K) (hR : 0 < R)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : ContDiffOn ℝ (n + 1) g (ball o R)) (hS : ∀ᶠ q : E × E in 𝓝 (o, o), q.1 ≠ q.2 →
      ∃ c, IsShortest D o R c (D q.1 q.2) ∧ c 0 = q.1 ∧ c (D q.1 q.2) = q.2) :
    ∃ S e, Segments D o R S e n := by
  have hg : ContDiffOn ℝ 2 g (ball o R) := hn.of_le (by exact_mod_cast (by omega : 2 ≤ n + 1))
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hK := H.one_le
  have ho : o ∈ ball o R := mem_ball_self hR
  obtain ⟨S, hS1, hS0, hS', hS2⟩ := exists_flow isOpen_ball hg ho hn1 hn fun v hv => by
    have h1 := H.lower o ho v
    have h2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
    by_contra! h3
    nlinarith
  let P (v : E × E) : E × E := (v.1 + primitive E (S v) first, v.1 + primitive E (S v) last)
  have hPev : ∀ s, ContDiff ℝ n fun φ : C(Times, E) => primitive E φ s := fun s =>
    ((ContinuousMap.evalCLM ℝ s).comp (primitive E)).contDiff
  have hP : ∀ v, ContDiffAt ℝ n S v → ContDiffAt ℝ n P v := fun v hv =>
    (contDiffAt_fst.add ((hPev first).contDiffAt.comp v hv)).prodMk
      (contDiffAt_fst.add ((hPev last).contDiffAt.comp v hv))
  have hP' : HasFDerivAt P (endsEquiv E : E × E →L[ℝ] E × E) (o, 0) := by
    have h1 := (hS1.differentiableAt hn0).hasFDerivAt
    have h2 : ∀ s, HasFDerivAt (fun v => v.1 + primitive E (S v) s)
        (ContinuousLinearMap.fst ℝ E E + ((ContinuousMap.evalCLM ℝ s).comp (primitive E)).comp (fderiv ℝ S (o, 0)))
        (o, 0) := fun s =>
      hasFDerivAt_fst.add (((ContinuousMap.evalCLM ℝ s).comp (primitive E)).hasFDerivAt.comp (o, (0 : E)) h1)
    have h3 : ∀ v, fderiv ℝ S (o, 0) v = .const _ v.2 := fun v => ContinuousMap.ext (hS' v)
    refine ((h2 first).prodMk (h2 last)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Prod.ext ?_ ?_
    · change v.1 + primitive E (fderiv ℝ S (o, 0) v) first = v.1 - v.2
      rw [h3, primitive_const, first, sub_eq_add_neg, neg_one_smul]
    · change v.1 + primitive E (fderiv ℝ S (o, 0) v) last = v.1 + v.2
      rw [h3, primitive_const, last, one_smul]
  have hP0 : P (o, 0) = (o, o) := by simp only [P, hS0, map_zero, zero_apply, add_zero]
  let e₀ := (hP _ hS1).toOpenPartialHomeomorph P hP' hn0
  have he₀ : ∀ v, e₀ v = P v := fun v => rfl
  have m0 : (o, (0 : E)) ∈ e₀.source := (hP _ hS1).mem_toOpenPartialHomeomorph_source hP' hn0
  have m1 : (o, o) ∈ e₀.target := by rw [← hP0]; exact e₀.map_source m0
  have hsymm : ContDiffAt ℝ n e₀.symm (o, o) := by
    have := (hP _ hS1).to_localInverse hP' hn0
    rw [hP0] at this
    exact this
  -- a neighborhood in which the solution is unique
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhds_iff.1 (hS2.and
    ((continuous_fst.tendsto (((o, 0), 0) : (E × E) × C(Times, E))).eventually ((hS1.eventually (by simp)).and
      (e₀.open_source.mem_nhds m0))))
  obtain ⟨δ₀, hδ₀, hT₀⟩ := Metric.mem_nhds_iff.1 (hS.and
    ((hsymm.eventually (by simp)).and (e₀.open_target.mem_nhds m1)))
  let δ := min δ₀ (min R (min (1 / 2) (ε / (8 * K ^ 2))))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ3 : 8 * K ^ 2 * δ ≤ ε := by
    have : δ ≤ ε / (8 * K ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  -- the middle of a shortest path
  have mid : ∀ {γ p : ℝ → E} {ℓ : ℝ}, IsShortest D o R γ ℓ → ∀ hp : Continuous p, (∀ t, HasDerivAt γ (p t) t) →
      (γ 0, γ ℓ) ∈ ball (o, o) δ → (γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)) ∈ e₀.source ∧
        ContDiffAt ℝ n S (γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)) ∧ P (γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)) = (γ 0, γ ℓ) ∧
        S (γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)) = rescale hp ℓ := by
    intro γ p ℓ hγ hp hd hq
    have hℓ := hγ.pos
    have m0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
    have m1 : ℓ ∈ Icc 0 ℓ := ⟨hℓ.le, le_rfl⟩
    obtain ⟨ha, hb⟩ : dist (γ 0) o < δ ∧ dist (γ ℓ) o < δ := by
      rw [mem_ball, Prod.dist_eq] at hq
      exact max_lt_iff.1 hq
    have n1 : ‖γ ℓ - γ 0‖ < 2 * δ := by
      have := dist_triangle_right (γ ℓ) (γ 0) o
      rw [dist_eq_norm] at this; linarith
    have n2 : ℓ ≤ 4 * K * δ := by
      have h1 := H.dist_le (hγ.mem 0 m0) (hγ.mem ℓ m1) (by linarith)
      rw [hγ.dist 0 m0 ℓ m1 hℓ.le, sub_zero] at h1
      exact h1.trans (by nlinarith)
    have mm : ℓ / 2 ∈ Icc 0 ℓ := ⟨by linarith, by linarith⟩
    have n3 : ‖γ (ℓ / 2) - γ 0‖ ≤ 4 * K ^ 2 * δ := by
      have h1 := H.norm_sub_le_of_isShortest hγ m0 mm mm.1
      nlinarith
    have n4 : ∀ t ∈ Icc 0 ℓ, ‖(ℓ / 2) • p t‖ ≤ 2 * K ^ 2 * δ := fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg mm.1]
      have h1 := H.norm_speed_le hγ hp hd ht
      calc ℓ / 2 * ‖p t‖ ≤ (4 * K * δ / 2) * K := by gcongr
        _ = _ := by ring
    have h1 : (((γ (ℓ / 2), (ℓ / 2) • p (ℓ / 2)), rescale hp ℓ) : (E × E) × C(Times, E)) ∈
        ball (((o, 0), 0) : (E × E) × C(Times, E)) ε := by
      have hKδ : 0 < K ^ 2 * δ := by positivity
      have hKδ' : δ ≤ K ^ 2 * δ := by nlinarith
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      refine max_lt (max_lt ?_ ?_) ?_
      · have := dist_triangle (γ (ℓ / 2)) (γ 0) o
        rw [dist_eq_norm (γ (ℓ / 2)) (γ 0)] at this
        change dist (γ (ℓ / 2)) o < ε
        linarith
      · rw [dist_zero_right]; exact (n4 _ mm).trans_lt (by linarith)
      · rw [dist_zero_right]
        exact ((ContinuousMap.norm_le _ (by positivity)).2 fun s => n4 _ (mem_Icc_rescale hℓ s.2)).trans_lt
          (by linarith)
    obtain ⟨h2, h3, h4⟩ := hN h1
    have h5 := h2.1 (H.defect_eq_zero hg hγ hp hd)
    refine ⟨h4, h3, Prod.ext ?_ ?_, h5⟩
    · change γ (ℓ / 2) + primitive E (S _) first = _
      rw [h5]
      refine (integral_rescale hp hd ℓ first.2).trans ?_
      rw [show ℓ / 2 * (first : ℝ) + ℓ / 2 = 0 by simp [first]]
    · change γ (ℓ / 2) + primitive E (S _) last = _
      rw [h5]
      refine (integral_rescale hp hd ℓ last.2).trans ?_
      rw [show ℓ / 2 * (last : ℝ) + ℓ / 2 = ℓ by simp [last]]
  have key : ∀ q ∈ ball (o, o) δ, ∃ v ∈ e₀.source, ContDiffAt ℝ n S v ∧ P v = q ∧
      (q.1 = q.2 → v = (q.1, 0) ∧ S v = 0) ∧
      (q.1 ≠ q.2 → ∃ γ p : ℝ → E, ∃ hp : Continuous p, IsShortest D o R γ (D q.1 q.2) ∧
        (∀ t, HasDerivAt γ (p t) t) ∧
        v = (γ (D q.1 q.2 / 2), (D q.1 q.2 / 2) • p (D q.1 q.2 / 2)) ∧ S v = rescale hp (D q.1 q.2)) := by
    rintro ⟨a, b⟩ hq
    by_cases hab : a = b
    · subst hab
      have ha : dist a o < δ := by
        rw [mem_ball, Prod.dist_eq] at hq
        exact (max_lt_iff.1 hq).1
      have h1 : (((a, 0), 0) : (E × E) × C(Times, E)) ∈ ball (((o, 0), 0) : (E × E) × C(Times, E)) ε := by
        rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
        have h2 : δ ≤ K ^ 2 * δ := le_mul_of_one_le_left hδ.le hK2
        exact max_lt (max_lt (by change dist a o < ε; linarith) (by simpa using hε)) (by simpa using hε)
      obtain ⟨h2, h3, h4⟩ := hN h1
      have h5 : S (a, 0) = 0 := h2.1 (defect_rest isOpen_ball hg (ha.trans_le hδ1))
      refine ⟨(a, 0), h4, h3, ?_, fun _ => ⟨rfl, h5⟩, fun h => (h rfl).elim⟩
      simp only [P, h5, map_zero, zero_apply, add_zero]
    · obtain ⟨c, hc, c0, c1⟩ := (hT₀ (ball_subset_ball (min_le_left _ _) hq)).1 hab
      simp only at hc c0 c1
      obtain ⟨γ, p, hp, hd, he⟩ := H.exists_deriv hc
      have hq' : (γ 0, γ (D a b)) = (a, b) := by
        rw [he ⟨le_rfl, hc.pos.le⟩, he ⟨hc.pos.le, le_rfl⟩, c0, c1]
      obtain ⟨h1, h2, h3, h4⟩ := mid (hc.congr he) hp hd (by rw [hq']; exact hq)
      exact ⟨_, h1, h2, h3.trans hq', fun h => (hab h).elim, fun _ => ⟨γ, p, hp, hc.congr he, hd, rfl, h4⟩⟩
  let e := (e₀.symm.restr (ball (o, o) δ)).symm
  have hsrc : ∀ v, v ∈ e.source ↔ v ∈ e₀.source ∧ P v ∈ ball (o, o) δ := fun v => by
    change v ∈ (e₀.symm.restr (ball (o, o) δ)).target ↔ _
    simp [← he₀, isOpen_ball.interior_eq]
  have htgt : ∀ q, q ∈ e.target ↔ q ∈ e₀.target ∧ q ∈ ball (o, o) δ := fun q => by
    change q ∈ (e₀.symm.restr (ball (o, o) δ)).source ↔ _
    simp [isOpen_ball.interior_eq]
  have hev : ∀ v, e v = P v := fun v => rfl
  have key' : ∀ v ∈ e.source, ContDiffAt ℝ n S v ∧ ((P v).1 = (P v).2 → v = ((P v).1, 0) ∧ S v = 0) ∧
      ((P v).1 ≠ (P v).2 → ∃ γ p : ℝ → E, ∃ hp : Continuous p, IsShortest D o R γ (D (P v).1 (P v).2) ∧
        (∀ t, HasDerivAt γ (p t) t) ∧
        v = (γ (D (P v).1 (P v).2 / 2), (D (P v).1 (P v).2 / 2) • p (D (P v).1 (P v).2 / 2)) ∧
        S v = rescale hp (D (P v).1 (P v).2)) := by
    intro v hv
    obtain ⟨h1, h2⟩ := (hsrc v).1 hv
    obtain ⟨v', k1, k2, k3, k4⟩ := key _ h2
    obtain rfl : v' = v := e₀.injOn k1 h1 k3
    exact ⟨k2, k4⟩
  refine ⟨S, e, hn1, (hsrc _).2 ⟨m0, by rw [hP0]; exact mem_ball_self hδ⟩, hP0,
    fun v hv => (key' v hv).1.contDiffWithinAt,
    fun v hv => (hP v (key' v hv).1).contDiffWithinAt, fun q hq => ?_, fun v _ => rfl, fun v hv hne => ?_,
    fun hγ hp hd hq => ?_, fun v hv => ?_, fun v hv h => (key' v hv).2.1 h⟩
  · exact (hT₀ (ball_subset_ball (min_le_left _ _) ((htgt q).1 hq).2)).2.1.contDiffWithinAt
  · obtain ⟨γ, p, hp, h1, h2, h3, h4⟩ := (key' v hv).2.2 hne
    refine ⟨γ, p, h1, hp, h2, fun s hs => ⟨?_, ?_⟩⟩
    · rw [position, h4, congrArg Prod.fst h3]; exact integral_rescale hp h2 _ hs
    · rw [h4]; exact extend_rescale hp _ hs
  · obtain ⟨h1, -, h3, h4⟩ := mid hγ hp hd ((htgt _).1 hq).2
    have h5 := e.left_inv ((hsrc _).2 ⟨h1, by rw [h3]; exact ((htgt _).1 hq).2⟩)
    rw [hev, h3] at h5
    rw [h5]; exact ⟨rfl, h4⟩
  · by_cases h : (P v).1 = (P v).2
    · obtain ⟨h1, h2⟩ := (key' v hv).2.1 h
      rw [h2, congrArg Prod.snd h1]; rfl
    · obtain ⟨γ, p, hp, h1, h2, h3, h4⟩ := (key' v hv).2.2 h
      rw [h4, congrArg Prod.snd h3, extend_rescale hp _ (by norm_num), mul_zero, zero_add]

end PhysicalMemory
