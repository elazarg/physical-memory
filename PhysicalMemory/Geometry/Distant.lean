module

public import PhysicalMemory.Geometry.TwoRays
public import PhysicalMemory.Geometry.Focus

/-!
# The law of cosines for distant points

Let `X` be a compact space with shortest paths in which short paths can be extended and the law of cosines holds in
small balls. If there is only one shortest path from `w` to `p`, then it can be extended beyond `p`, unless it is as
long as half of a great circle, and the law of cosines holds for `w` and the rays close to `p`. If the sum of the
distances from two points has a local maximum at `p`, the paths to `p` are together at least as long as half of a great
circle. These are statements (C), (L*) and (M) in Section 5 of `notes/CUTPOINTS.md`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X] {k r e h : ℝ}

/-- What is used of a closed space of constant curvature `k`. -/
structure Homogeneous (X : Type) [MetricSpace X] (k r e : ℝ) : Prop where
  compact : CompactSpace X
  shortest : ShortestPaths X
  nonBranching : NonBranching X
  three : ThreePoints X
  law : LawOfCosines X k r
  pos : 0 < e
  extend : ∀ x y : X, x ≠ y → dist x y < e → ∃ σ : ℝ → X, IsRay σ (-e) (dist x y + e) ∧ σ 0 = x ∧ σ (dist x y) = y

/-- Two geodesics that are close at a small time stay close. -/
theorem close_of_close (H : LawOfCosines X k r) (hs : Step k r h) {G G' : ℝ → X} {T M ε : ℝ} (hT : h ≤ T)
    (hG : LocalRay G (2 * h) 0 T) (hG' : LocalRay G' (2 * h) 0 T) (h0 : G 0 = G' 0) (hε : ε ≤ r / 8) (hε0 : 0 < ε)
    (hM : ∀ s ∈ Icc 0 T, sn k s ^ 2 ≤ M) (hd : vs k (dist (G h) (G' h)) * M < vs k ε * sn k h ^ 2) :
    ∀ s ∈ Icc 0 T, dist (G s) (G' s) < ε := by
  have hh := hs.pos
  have hr := hs.le
  have key : ∀ i : ℕ, ∀ s ∈ Icc 0 T, s ≤ i * h → dist (G s) (G' s) < ε := fun i => by
    induction i with
    | zero =>
      intro s hs1 hs2
      have : s = 0 := le_antisymm (by simpa using hs2) hs1.1
      rw [this, h0, dist_self]; exact hε0
    | succ i ih =>
      intro s hs1 hs2
      push_cast at hs2
      set S := max s h with hS
      have k0 : 0 ≤ (i : ℝ) * h := by positivity
      have hS1 : S ≤ (i + 1) * h := max_le hs2 (by linarith)
      have hS2 : S ≤ T := max_le hs1.2 hT
      have hS3 : h ≤ S := le_max_right _ _
      -- the geodesics are not far from each other a little later
      have far : ∀ u ∈ Icc 0 S, dist (G u) (G' u) < r / 4 := fun u hu => by
        have hu1 : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans hS2⟩
        rcases le_or_gt u (i * h) with c | c
        · linarith [ih u hu1 c]
        have m : (i : ℝ) * h ∈ Icc 0 T := ⟨k0, c.le.trans hu1.2⟩
        have k1 := ih _ m le_rfl
        have k2 : |u - i * h| ≤ h := by rw [abs_of_pos (by linarith)]; linarith [hu.2]
        have k3 := hG _ m u hu1 (by linarith)
        have k4 := hG' _ m u hu1 (by linarith)
        have k5 := dist_triangle4 (G u) (G (i * h)) (G' (i * h)) (G' u)
        rw [dist_comm (G u) (G (i * h)), k3, k4] at k5
        linarith
      have hS0 : 0 < S := hh.trans_le hS3
      obtain ⟨δ, hδ⟩ := exists_third H hs hS0 hS0 (hG.mono le_rfl le_rfl hS2) (hG'.mono le_rfl le_rfl hS2) h0
        fun u hu _ => far u hu
      have ms : s ∈ Icc 0 S := ⟨hs1.1, le_max_left _ _⟩
      have e1 := hδ h ⟨hh.le, hS3⟩ h ⟨hh.le, hS3⟩ (by simp [hh.le])
      have e2 := hδ s ms s ms (by simp [hh.le])
      rw [third_self] at e1 e2
      have k6 : 0 < sn k h ^ 2 := by have := hs.sn_ne hh (by linarith); positivity
      have k7 : vs k (dist (G s) (G' s)) * sn k h ^ 2 < vs k ε * sn k h ^ 2 := by
        refine lt_of_le_of_lt ?_ hd
        rw [e2, mul_right_comm, ← e1]
        exact mul_le_mul_of_nonneg_left (hM s hs1) (vs_nonneg _)
      have k8 := lt_of_mul_lt_mul_right k7 k6.le
      by_contra k9
      rcases (not_lt.1 k9).eq_or_lt with e3 | e3
      · rw [e3] at k8; exact k8.false
      · have := vs_strictMono (k := k) hε0.le e3 fun hk => by
          refine le_trans ?_ (hs.short.2 hk).le
          exact mul_le_mul_of_nonneg_left (by linarith [far s ms]) (Real.sqrt_nonneg k)
        linarith
  intro s hs1
  obtain ⟨i, hi⟩ := exists_nat_ge (s / h)
  exact key i s hs1 (by rwa [div_le_iff₀ hh] at hi)

/-- Geodesics from one point that are close enough at a small time stay close up to the time `T`. -/
theorem exists_close (H : LawOfCosines X k r) (hs : Step k r h) (T : ℝ) {ε : ℝ} (hε : ε ≤ r / 8) (hε0 : 0 < ε) :
    ∃ θ > 0, ∀ {G G' : ℝ → X} {T' : ℝ}, h ≤ T' → T' ≤ T → LocalRay G (2 * h) 0 T' → LocalRay G' (2 * h) 0 T' →
      G 0 = G' 0 → dist (G h) (G' h) < θ → ∀ s ∈ Icc 0 T', dist (G s) (G' s) < ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    ((contDiff_sn (k := k)).continuous.pow 2).continuousOn
  have hr := hs.le
  have h1 : 0 < vs k ε * sn k h ^ 2 := by
    have k1 := hs.sn_ne hs.pos (by linarith [hs.pos])
    have k2 := vs_pos (k := k) hε0 fun hk => (mul_le_mul_of_nonneg_left (by linarith [hs.pos])
      (Real.sqrt_nonneg k)).trans (hs.short.2 hk).le
    positivity
  have h2 : Tendsto (fun d => vs k d * M) (𝓝 0) (𝓝 0) := by
    have := ((contDiff_vs (k := k)).continuous.mul_const M).tendsto 0
    simpa using this
  obtain ⟨θ, hθ, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually_lt_const h1)
  refine ⟨θ, hθ, fun hT' hT hG hG' h0 hd => close_of_close H hs hT' hG hG' h0 hε hε0 (M := M) (fun s hs => ?_) (h3 ?_)⟩
  · exact hM (mem_image_of_mem _ ⟨hs.1, hs.2.trans hT⟩)
  · rwa [dist_zero_right, Real.norm_of_nonneg dist_nonneg]

/-- If there is one shortest path from `w` to `p`, the shortest paths to points close to `p` are close to it. -/
theorem eventually_close_of_unique [CompactSpace X] {w p y : X} (hu : ¬ TwoPaths w p)
    (hy : dist w y + dist y p = dist w p) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ q in 𝓝 p, ∀ y', dist w y' = dist w y → dist w y' + dist y' q = dist w q → dist y y' < θ := by
  let K : Set (X × X) := {z | dist w z.2 = dist w y ∧ dist w z.2 + dist z.2 z.1 = dist w z.1 ∧ θ ≤ dist y z.2}
  have c1 : IsClosed {z : X × X | dist w z.2 = dist w y} := isClosed_eq (by fun_prop) continuous_const
  have c2 : IsClosed {z : X × X | dist w z.2 + dist z.2 z.1 = dist w z.1} := isClosed_eq (by fun_prop) (by fun_prop)
  have c3 : IsClosed {z : X × X | θ ≤ dist y z.2} := isClosed_le continuous_const (by fun_prop)
  have hK : IsClosed K := c1.inter (c2.inter c3)
  have h1 : IsClosed (Prod.fst '' K) := (hK.isCompact.image continuous_fst).isClosed
  have h2 : p ∉ Prod.fst '' K := by
    rintro ⟨⟨p', y'⟩, ⟨a1, a2, a3⟩, rfl⟩
    refine hu ⟨y, y', fun e => ?_, a1.symm, hy, a2⟩
    simp only [← e, dist_self] at a3
    exact hθ.not_ge a3
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with q hq y' a1 a2
  by_contra a3
  exact hq ⟨(q, y'), ⟨a1, a2, not_lt.1 a3⟩, rfl⟩

/-- The distances from a geodesic beyond `p` to the points close to `p`. -/
theorem eventually_third [CompactSpace X] (hX : ShortestPaths X) (H : LawOfCosines X k r) (hs : Step k r h)
    {G : ℝ → X} {a T : ℝ} (hG : LocalRay G (2 * h) 0 T) (hGa : IsRay G 0 a) (ha : h < a) (haT : a < T)
    (hu : ¬ TwoPaths (G 0) (G a)) : ∀ᶠ q in 𝓝 (G a), ∃ δ ≤ 1, ∀ s ∈ Icc 0 T, |s - dist (G 0) q| ≤ h →
      vs k (dist (G s) q) = third k δ s (dist (G 0) q) := by
  have hh := hs.pos
  have hr := hs.le
  have m0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, by linarith⟩
  have m1 : h ∈ Icc 0 a := ⟨hh.le, ha.le⟩
  have m2 : a ∈ Icc 0 a := ⟨by linarith, le_rfl⟩
  have d1 : dist (G 0) (G h) = h := by rw [hGa 0 m0 h m1, sub_zero, abs_of_pos hh]
  have d2 : dist (G h) (G a) = a - h := by rw [hGa h m1 a m2, abs_of_pos (by linarith)]
  have d3 : dist (G 0) (G a) = a := by rw [hGa 0 m0 a m2, sub_zero, abs_of_pos (by linarith)]
  obtain ⟨θ, hθ, hclose⟩ := exists_close H hs T (ε := r / 8) le_rfl (by linarith)
  have hc : Continuous fun q => dist (G 0) q := by fun_prop
  filter_upwards [eventually_close_of_unique hu (y := G h) (by rw [d1, d2, d3]; ring) hθ,
    hc.continuousAt.eventually_mem (by rw [d3]; exact Ioo_mem_nhds ha haT)] with q h1 h2
  set ℓ := dist (G 0) q with hℓ
  obtain ⟨σ, σ0, σ1, hσ⟩ := hX (G 0) q
  have n0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, by linarith [h2.1]⟩
  have n1 : h ∈ Icc 0 ℓ := ⟨hh.le, h2.1.le⟩
  have n2 : ℓ ∈ Icc 0 ℓ := ⟨by linarith [h2.1], le_rfl⟩
  have e1 : dist (G 0) (σ h) = h := by rw [← σ0, hσ 0 n0 h n1, sub_zero, abs_of_pos hh]
  have e2 : dist (σ h) q = ℓ - h := by rw [← σ1, hσ h n1 ℓ n2, abs_of_pos (by linarith [h2.1])]
  have hσ' : LocalRay σ (2 * h) 0 ℓ := IsRay.localRay hσ
  have k1 := hclose h2.1.le h2.2.le (hG.mono le_rfl le_rfl h2.2.le) hσ' σ0.symm
    (h1 _ (by rw [e1, d1]) (by rw [e1, e2]; ring))
  obtain ⟨δ, hδ⟩ := exists_third H hs (by linarith : 0 < T) (by linarith [h2.1] : 0 < ℓ) hG hσ' σ0.symm
    fun s hs1 hs2 => (k1 s ⟨hs1.1, hs2⟩).trans (by linarith)
  refine ⟨δ, ?_, fun s hs1 hs2 => ?_⟩
  · have e3 := hδ h ⟨hh.le, by linarith⟩ h n1 (by simp [hh.le])
    rw [third_self] at e3
    have k6 : 0 < sn k h ^ 2 := by have := hs.sn_ne hh (by linarith); positivity
    have k7 : 0 ≤ (1 - δ) * sn k h ^ 2 := by rw [← e3]; exact vs_nonneg _
    linarith [nonneg_of_mul_nonneg_left k7 k6]
  · have := hδ s hs1 ℓ n2 hs2
    rwa [σ1] at this

/-- A geodesic can be extended by a fixed length. -/
theorem Homogeneous.exists_extension (H : Homogeneous X k r e) {G : ℝ → X} {ρ c a : ℝ} (hG : LocalRay G ρ 0 a)
    (hc : 0 < c) (hca : c ≤ a) (hcρ : c ≤ ρ) (hce : c < e) :
    ∃ G' : ℝ → X, EqOn G' G (Icc 0 a) ∧ LocalRay G' c 0 (a + e) := by
  have he := H.pos
  have r1 : IsRay G (a - c) a := hG.isRay (by linarith) le_rfl (by linarith)
  have m0 : a - c ∈ Icc (a - c) a := ⟨le_rfl, by linarith⟩
  have m1 : a ∈ Icc (a - c) a := ⟨by linarith, le_rfl⟩
  have d1 : dist (G (a - c)) (G a) = c := by rw [r1 _ m0 _ m1, sub_sub_cancel, abs_of_pos hc]
  obtain ⟨σ, hσ, σ0, σ1⟩ := H.extend (G (a - c)) (G a) (dist_pos.1 (by rwa [d1])) (by rwa [d1])
  rw [d1] at hσ σ1
  have n0 : (0 : ℝ) ∈ Icc (-e) (c + e) := ⟨by linarith, by linarith⟩
  have n1 : c ∈ Icc (-e) (c + e) := ⟨by linarith, by linarith⟩
  have n2 : c + e ∈ Icc (-e) (c + e) := ⟨by linarith, le_rfl⟩
  -- the two agree where both are defined
  have agree : ∀ s ∈ Icc (a - c) a, G s = σ (s - a + c) := fun s hs => by
    by_contra hne
    have n3 : s - a + c ∈ Icc (-e) (c + e) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have k1 : TwoPaths (G (a - c)) (G a) := by
      refine ⟨_, _, hne, ?_, ?_, ?_⟩
      · rw [r1 _ m0 _ hs, ← σ0, hσ _ n0 _ n3]; congr 1; ring
      · rw [r1 _ m0 _ hs, r1 _ hs _ m1, d1, abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith [hs.2])]
        ring
      · rw [← σ1, ← σ0, hσ _ n0 _ n3, hσ _ n3 _ n1, hσ _ n0 _ n1, abs_of_nonneg (by linarith [hs.1]),
          abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg (by linarith)]; ring
    have k2 := k1.eq_of_dist H.nonBranching (w' := σ (c + e)) (by
      rw [d1, ← σ1, ← σ0, hσ _ n0 _ n2, hσ _ n1 _ n2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring)
    rw [← σ1, ← dist_eq_zero, hσ _ n1 _ n2, add_sub_cancel_left, abs_of_pos he] at k2
    exact he.ne' k2
  let G' (s : ℝ) : X := if s ≤ a then G s else σ (s - a + c)
  have e1 : ∀ s, s ≤ a → G' s = G s := fun s hs => ite_eq_left hs
  have e2 : ∀ s, a - c ≤ s → G' s = σ (s - a + c) := fun s hs => by
    rcases le_or_gt s a with k | k
    · rw [e1 s k, agree s ⟨hs, k⟩]
    · exact ite_eq_right k.not_ge
  refine ⟨G', fun s hs => e1 s hs.2, fun s hs t ht hst => ?_⟩
  by_cases k : s ≤ a ∧ t ≤ a
  · rw [e1 s k.1, e1 t k.2]; exact hG s ⟨hs.1, k.1⟩ t ⟨ht.1, k.2⟩ (hst.trans hcρ)
  · obtain ⟨a1, a2⟩ := abs_le.1 hst
    have k1 : a - c ≤ s ∧ a - c ≤ t := by
      rcases not_and_or.1 k with k | k <;> constructor <;> linarith [not_le.1 k]
    rw [e2 s k1.1, e2 t k1.2, hσ _ ⟨by linarith [k1.1], by linarith [hs.2]⟩ _ ⟨by linarith [k1.2], by linarith [ht.2]⟩]
    congr 1; ring

/-- Statement (C) of the notes. If there is one shortest path from `w` to `p`, and it is shorter than half of a great
circle, then it can be extended beyond `p`. -/
theorem Homogeneous.exists_beyond (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {w p : X}
    (hu : ¬ TwoPaths w p) (hp : 2 * h ≤ dist w p) (hk : Short k (dist w p)) :
    ∃ p', p ≠ p' ∧ dist w p' = dist w p + dist p p' := by
  have := H.compact
  have h0 := hs.pos
  have he := H.pos
  obtain ⟨G, G0, Ga, hG⟩ := H.shortest w p
  set a := dist w p with ha
  have hG : IsRay G 0 a := hG
  obtain ⟨G', e1, hG'⟩ := H.exists_extension (ρ := 2 * h) hG.localRay (by linarith) hp le_rfl hh
  have m0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, by linarith⟩
  have ma : a ∈ Icc 0 a := ⟨by linarith, le_rfl⟩
  have E0 : G' 0 = w := (e1 m0).trans G0
  have Ea : G' a = p := (e1 ma).trans Ga
  have r1 : IsRay G' 0 a := fun s hs t ht => by rw [e1 hs, e1 ht]; exact hG s hs t ht
  have k1 := eventually_third H.shortest H.law hs hG' r1 (by linarith) (by linarith) (by rwa [E0, Ea])
  -- points a little beyond `p`
  have k2 : Tendsto G' (𝓝[>] a) (𝓝 (G' a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have : Tendsto (fun s : ℝ => s - a) (𝓝[>] a) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => s - a).tendsto' a 0 (sub_self a)).mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show a < a + min (2 * h) e by linarith [lt_min (by linarith : 0 < 2 * h) he])]
      with s hs
    have b1 := min_le_left (2 * h) e
    have b2 := min_le_right (2 * h) e
    have b3 : |a - s| ≤ 2 * h := by rw [abs_of_neg (by linarith [hs.1])]; linarith [hs.2]
    rw [hG' s ⟨by linarith [hs.1], by linarith [hs.2]⟩ a ⟨by linarith, by linarith⟩ b3, abs_of_neg (by linarith [hs.1])]
    ring
  have k3 : ∀ᶠ s in 𝓝[>] a, 0 < k → √k * s < Real.pi := by
    by_cases hk0 : 0 < k
    · have := ((by fun_prop : Continuous fun s : ℝ => √k * s).continuousAt (x := a)).eventually_lt_const (hk.2 hk0)
      filter_upwards [nhdsWithin_le_nhds this] with s hs _ using hs
    · exact .of_forall fun s h => absurd h hk0
  obtain ⟨s, ⟨δ, hδ, k4⟩, k5, hs1⟩ := ((k2.eventually k1).and (k3.and (Ioo_mem_nhdsGT
    (show a < a + min (h / 2) e by linarith [lt_min (by linarith : 0 < h / 2) he])))).exists
  have b1 := min_le_left (h / 2) e
  have b2 := min_le_right (h / 2) e
  have ms : s ∈ Icc 0 (a + e) := ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
  have d1 : dist p (G' s) = s - a := by
    rw [← Ea, hG' a ⟨by linarith, by linarith⟩ s ms (by rw [abs_of_pos (by linarith [hs1.1])]; linarith [hs1.2]),
      abs_of_pos (by linarith [hs1.1])]
  rw [E0] at k4
  set ℓ := dist w (G' s) with hℓ
  have t1 : ℓ ≤ a + (s - a) := by rw [← d1]; exact dist_triangle w p (G' s)
  have t2 : a ≤ ℓ + (s - a) := by rw [← d1, dist_comm p]; exact dist_triangle w (G' s) p
  have k6 := k4 s ms (by rw [abs_of_nonneg (by linarith)]; linarith [hs1.2])
  rw [dist_self, vs_zero] at k6
  have s1 : Short k s := ⟨by linarith [hs1.1], k5⟩
  have s2 : Short k ℓ := s1.mono (by linarith [hs1.2]) (by linarith)
  have k7 : third k δ s ℓ = vs k (s - ℓ) + (1 - δ) * (sn k s * sn k ℓ) := by rw [vs_sub, third]; ring
  have k8 : 0 ≤ (1 - δ) * (sn k s * sn k ℓ) := mul_nonneg (by linarith) (mul_pos (sn_pos s1) (sn_pos s2)).le
  have k9 : s - ℓ = 0 := eq_zero_of_vs (k := k) (by linarith)
    (fun hk0 => (mul_le_mul_of_nonneg_left (by linarith [hs1.2]) (Real.sqrt_nonneg k)).trans (k5 hk0).le)
    (le_antisymm (by linarith) (vs_nonneg _))
  refine ⟨G' s, dist_pos.1 (by rw [d1]; linarith [hs1.1]), ?_⟩
  rw [d1]; linarith

/-- Statement (L*) of the notes: the law of cosines for distant points. -/
theorem Homogeneous.eventually_lawful (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {w p : X}
    (hu : ¬ TwoPaths w p) (hp : 2 * h ≤ dist w p) : ∃ ε > 0, ∀ (γ : ℝ → X) (b b' : ℝ), IsRay γ b b' →
      (∀ t ∈ Icc b b', γ t ∈ ball p ε) → Lawful k (fun t => vs k (dist w (γ t))) (Icc b b') := by
  have := H.compact
  have h0 := hs.pos
  have he := H.pos
  have hr := hs.le
  obtain ⟨G, G0, Ga, hG⟩ := H.shortest w p
  set a := dist w p with ha
  have hG : IsRay G 0 a := hG
  obtain ⟨G', e1, hG'⟩ := H.exists_extension (ρ := 2 * h) hG.localRay (by linarith) hp le_rfl hh
  have m0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, by linarith⟩
  have ma : a ∈ Icc 0 a := ⟨by linarith, le_rfl⟩
  have E0 : G' 0 = w := (e1 m0).trans G0
  have Ea : G' a = p := (e1 ma).trans Ga
  have r1 : IsRay G' 0 a := fun s hs t ht => by rw [e1 hs, e1 ht]; exact hG s hs t ht
  have k1 := eventually_third H.shortest H.law hs hG' r1 (by linarith) (by linarith) (by rwa [E0, Ea])
  rw [Ea, E0] at k1
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 k1
  refine ⟨min ε (h / 2), lt_min hε (by linarith), fun γ b b' hγ hm => ?_⟩
  have q0 : ∀ t ∈ Icc b b', dist (γ t) p < h / 2 ∧ γ t ∈ ball p ε := fun t ht =>
    ⟨(hm t ht).trans_le (min_le_right _ _), ball_subset_ball (min_le_left _ _) (hm t ht)⟩
  -- the distances from the points on the shortest path
  have pt : ∀ s ∈ Icc (a - h / 2) a, Lawful k (fun t => vs k (dist (G' s) (γ t))) (Icc b b') := fun s hs1 => by
    have ms : s ∈ Icc 0 a := ⟨by linarith [hs1.1], hs1.2⟩
    have d1 : dist (G' s) p = a - s := by rw [← Ea, r1 s ms a ma, abs_of_nonneg (by linarith [hs1.2])]
    refine H.law p (G' s) (by rw [mem_ball, d1]; linarith [hs1.1]) γ b b' hγ fun t ht => ?_
    rw [mem_ball]; linarith [(q0 t ht).1]
  have third : ∀ t ∈ Icc b b', ∃ δ, ∀ s ∈ Icc (a - h / 2) a, vs k (dist (G' s) (γ t)) = third k δ s (dist w (γ t)) :=
    fun t ht => by
      obtain ⟨δ, -, h2⟩ := hε' (γ t) (q0 t ht).2
      have t1 := dist_triangle w (γ t) p
      have t2 := dist_triangle_right w (γ t) p
      have t3 := (q0 t ht).1
      refine ⟨δ, fun s hs1 => h2 s ⟨by linarith [hs1.1], by linarith [hs1.2]⟩ (abs_le.2 ⟨?_, ?_⟩)⟩
      · linarith [hs1.1]
      · linarith [hs1.2]
  have ms₁ : a - h / 2 ∈ Icc (a - h / 2) a := ⟨le_rfl, by linarith⟩
  have ms₂ : a ∈ Icc (a - h / 2) a := ⟨by linarith, le_rfl⟩
  obtain ⟨α₁, β₁, h1⟩ := pt _ ms₁
  obtain ⟨α₂, β₂, h2⟩ := pt _ ms₂
  have hD : sn k (a - (a - h / 2)) ≠ 0 := by
    rw [sub_sub_cancel]; exact hs.sn_ne (by linarith) (by linarith)
  set s₁ := a - h / 2
  rw [sn_sub, cs_eq, cs_eq] at hD
  set D := sn k a * (1 - k * vs k s₁) - (1 - k * vs k a) * sn k s₁ with hDe
  set c := sn k a * vs k s₁ - sn k s₁ * vs k a with hc
  refine ⟨(sn k a * α₁ - sn k s₁ * α₂ - c) / D, (sn k a * β₁ - sn k s₁ * β₂) / D, fun t ht => ?_⟩
  obtain ⟨δ, h3⟩ := third t ht
  have e1 := (h1 t ht).symm.trans (h3 _ ms₁)
  have e2 := (h2 t ht).symm.trans (h3 _ ms₂)
  simp only [PhysicalMemory.third, cs_eq] at e1 e2 ⊢
  have key : D * vs k (dist w (γ t)) = (sn k a * α₁ - sn k s₁ * α₂ - c) * (1 - k * vs k t) +
      (sn k a * β₁ - sn k s₁ * β₂) * sn k t + D * vs k t := by
    rw [hDe, hc]; linear_combination sn k s₁ * e2 - sn k a * e1
  field_simp
  linear_combination key

/-- Statement (M) of the notes. Let the shortest paths from `w` and from `w'` to `p` be unique, and let the sum of the
distances from `w` and `w'` have a local maximum at `p`. Then the two paths together are at least as long as half of a
great circle. It is enough that this is true along one ray `γ` through `p` that does not follow these paths. -/
theorem Homogeneous.sn_nonpos_of_max (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {w w' p : X}
    (hu : ¬ TwoPaths w p) (hu' : ¬ TwoPaths w' p) (hp : 2 * h ≤ dist w p) (hp' : 2 * h ≤ dist w' p)
    (hk : Short k (dist w p)) (hk' : Short k (dist w' p)) {γ : ℝ → X} {c : ℝ} (hc : 0 < c) (hγ : IsRay γ (-c) c)
    (hγ0 : γ 0 = p) (hna : ∀ t ∈ Icc (-c) c, t ≠ 0 → |dist w (γ t) - dist w p| ≠ |t|)
    (hmax : ∀ᶠ y in 𝓝 p, dist w y + dist w' y ≤ dist w p + dist w' p) : sn k (dist w p + dist w' p) ≤ 0 := by
  have h0 := hs.pos
  by_contra hpos
  have hpos := not_le.1 hpos
  set A := dist w p
  set B := dist w' p
  obtain ⟨ε, hε, L⟩ := H.eventually_lawful hs hh hu hp
  obtain ⟨ε', hε', L'⟩ := H.eventually_lawful hs hh hu' hp'
  obtain ⟨ε'', hε'', hmax⟩ := Metric.eventually_nhds_iff_ball.1 hmax
  -- a small time
  have k0 : ∀ᶠ c₁ in 𝓝[>] (0 : ℝ), 0 < k → √k * (B + c₁) < Real.pi := by
    by_cases hk0 : 0 < k
    · have k1 : √k * (B + 0) < Real.pi := by rw [add_zero]; exact hk'.2 hk0
      have := ((by fun_prop : Continuous fun s : ℝ => √k * (B + s)).continuousAt (x := 0)).eventually_lt_const k1
      filter_upwards [nhdsWithin_le_nhds this] with s hs _ using hs
    · exact .of_forall fun s h => absurd h hk0
  obtain ⟨c₁, h4, h1, h2⟩ := (k0.and (Ioo_mem_nhdsGT (lt_min (lt_min hc h0) (lt_min hε (lt_min hε' hε''))))).exists
  simp only [lt_min_iff] at h2
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := h2
  have sub : ∀ t ∈ Icc (-c₁) c₁, t ∈ Icc (-c) c := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m0 : (0 : ℝ) ∈ Icc (-c₁) c₁ := ⟨by linarith, h1.le⟩
  have dp : ∀ t ∈ Icc (-c₁) c₁, dist (γ t) p = |t| := fun t ht => by
    rw [← hγ0, dist_comm, hγ 0 (sub 0 m0) t (sub t ht), sub_zero]
  have dp' : ∀ t ∈ Icc (-c₁) c₁, dist (γ t) p ≤ c₁ := fun t ht => by rw [dp t ht]; exact abs_le.2 ht
  have r1 : IsRay γ (-c₁) c₁ := hγ.mono (by linarith) (by linarith)
  obtain ⟨α, β, e1⟩ := L γ _ _ r1 fun t ht => by rw [mem_ball]; linarith [dp' t ht]
  obtain ⟨α', β', e2⟩ := L' γ _ _ r1 fun t ht => by rw [mem_ball]; linarith [dp' t ht]
  have a1 := e1 0 m0
  have a2 := e2 0 m0
  simp only [hγ0, cs_zero, sn_zero, vs_zero, mul_one, mul_zero, add_zero] at a1 a2
  -- the sign of the time is chosen so that the linear terms do not matter
  set J := sn k B * β + sn k A * β' with hJ
  obtain ⟨t, ht, ht0, htJ⟩ : ∃ t ∈ Icc (-c₁) c₁, t ≠ 0 ∧ 0 ≤ J * sn k t := by
    have hsn : 0 ≤ sn k c₁ := (sn_pos (hs.short.mono h1 (by linarith [hs.le]))).le
    rcases le_total 0 J with h | h
    · exact ⟨c₁, ⟨by linarith, le_rfl⟩, h1.ne', mul_nonneg h hsn⟩
    · refine ⟨-c₁, ⟨le_rfl, by linarith⟩, neg_ne_zero.2 h1.ne', ?_⟩
      rw [sn_neg]; nlinarith
  have f1 := e1 t ht
  have f2 := e2 t ht
  have f3 := hmax (γ t) (by rw [mem_ball]; linarith [dp' t ht])
  rw [← a1] at f1
  rw [← a2] at f2
  set x := dist w (γ t) - A with hx
  have x1 : |x| < |t| := by
    refine lt_of_le_of_ne ?_ (hna t (sub t ht) ht0)
    rw [← dp t ht, abs_le]
    constructor
    · linarith [dist_triangle w (γ t) p]
    · linarith [dist_triangle_right w (γ t) p]
  have x2 : |t| ≤ c₁ := abs_le.2 ht
  obtain ⟨x3, x4⟩ := abs_le.1 x1.le
  have sA := sn_pos hk
  have sB := sn_pos hk'
  have g1 : vs k (dist w' (γ t)) ≤ vs k (B - x) := by
    rcases (show dist w' (γ t) ≤ B - x by linarith).eq_or_lt with e | e
    · rw [e]
    · exact (vs_strictMono dist_nonneg e fun hk0 =>
        (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg k)).trans (h4 hk0).le).le
  have g2 : vs k (dist w (γ t)) = vs k (A + x) := by rw [hx]; congr 1; ring
  rw [vs_sub] at g1
  rw [vs_add] at g2
  have g3 := mul_le_mul_of_nonneg_left g1 sA.le
  simp only at f1 f2
  rw [cs_eq] at f1 f2
  have g4 : sn k (A + B) * vs k t ≤ sn k (A + B) * vs k x := by
    rw [sn_add, cs_eq, cs_eq]
    have g5 : sn k B * vs k (dist w (γ t)) = sn k B * (vs k A + vs k x - k * vs k A * vs k x + sn k A * sn k x) := by
      rw [g2]
    rw [f1] at g5
    rw [f2] at g3
    rw [hJ] at htJ
    linarith
  have g6 := le_of_mul_le_mul_left g4 hpos
  rw [← vs_abs t, ← vs_abs x] at g6
  have g7 := vs_strictMono (k := k) (abs_nonneg x) x1 fun hk0 =>
    (mul_le_mul_of_nonneg_left (by linarith [hs.le]) (Real.sqrt_nonneg k)).trans (hs.short.2 hk0).le
  linarith

/-- Two rays through one point that have another point in common at the same time are equal. -/
theorem IsRay.eqOn_of_eq (hX : NonBranching X) {γ σ : ℝ → X} {c : ℝ} (hγ : IsRay γ (-c) c) (hσ : IsRay σ (-c) c)
    (h0 : γ 0 = σ 0) {t : ℝ} (ht : t ∈ Icc (-c) c) (ht0 : t ≠ 0) (h : γ t = σ t) : EqOn γ σ (Icc (-c) c) := by
  have hc : 0 < c := (abs_pos.2 ht0).trans_le (abs_le.2 ht)
  have m0 : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith, hc.le⟩
  have key : ∀ s ∈ Icc (-c) c, s ≠ 0 → γ s = σ s → ∀ u ∈ Icc (-c) c, s * u ≤ 0 → γ u = σ u :=
    fun s hs hs0 e u hu hsu => by
      have a1 : |u - s| = |s| + |u| := by
        rw [abs_sub_comm, sub_eq_add_neg, ← abs_neg u]
        exact abs_add_eq_add_abs_iff _ _ |>.2 (by
          rcases lt_or_gt_of_ne hs0 with k | k
          · exact .inr ⟨k.le, by nlinarith⟩
          · exact .inl ⟨k.le, by nlinarith⟩)
      have a2 : ∀ {τ : ℝ → X}, IsRay τ (-c) c → dist (τ s) (τ 0) = |s| ∧ dist (τ 0) (τ u) = |u| ∧
          dist (τ s) (τ u) = |s| + |u| := fun hτ =>
        ⟨by rw [hτ s hs 0 m0, zero_sub, abs_neg], by rw [hτ 0 m0 u hu, sub_zero], by rw [hτ s hs u hu, a1]⟩
      obtain ⟨b1, b2, b3⟩ := a2 hγ
      obtain ⟨c1, c2, c3⟩ := a2 hσ
      have := hX (γ s) (γ 0) (γ u) (σ u) (dist_pos.1 (by rw [b1]; exact abs_pos.2 hs0)) (by rw [b1, b2, b3])
        (by rw [b1, h0, c2, e, c3])
      rw [b2, h0, c2, sub_self, abs_zero] at this
      exact dist_eq_zero.1 this.symm
  have mn : -t ∈ Icc (-c) c := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hn := key t ht ht0 h (-t) mn (by nlinarith [sq_nonneg t])
  intro u hu
  rcases le_total (t * u) 0 with k | k
  · exact key t ht ht0 h u hu k
  · exact key (-t) mn (neg_ne_zero.2 ht0) hn u hu (by linarith)

/-- There is a ray through `p` that does not follow the shortest path from `w` to `p`. -/
theorem Homogeneous.exists_transversal (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {w p : X}
    (hu : ¬ TwoPaths w p) (hp : 2 * h ≤ dist w p) : ∃ c > 0, ∃ γ : ℝ → X, IsRay γ (-c) c ∧ γ 0 = p ∧
      ∀ t ∈ Icc (-c) c, t ≠ 0 → |dist w (γ t) - dist w p| ≠ |t| := by
  have h0 := hs.pos
  have he := H.pos
  obtain ⟨G, G0, Ga, hG⟩ := H.shortest w p
  set a := dist w p with ha
  have hG : IsRay G 0 a := hG
  obtain ⟨G', e1, hG'⟩ := H.exists_extension (ρ := 2 * h) hG.localRay (by linarith) hp le_rfl hh
  have m0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, by linarith⟩
  have ma : a ∈ Icc 0 a := ⟨by linarith, le_rfl⟩
  have Ea : G' a = p := (e1 ma).trans Ga
  obtain ⟨c, hc, hch, y₁, y₂, y₃, n₁, n₂, n₃, d₁, d₂, d₃⟩ := H.three p h h0
  have hσ : IsRay (fun t => G' (a + t)) (-c) c := fun s hs t ht => by
    rw [hG' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩)]
    congr 1; ring
  obtain ⟨y, hy, f1, f2⟩ : ∃ y, dist p y = c ∧ y ≠ G' (a + c) ∧ y ≠ G' (a + -c) := by
    by_contra hne
    push Not at hne
    by_cases g1 : y₁ = G' (a + c)
    · have g2 := hne y₂ d₂ fun g => n₁ (g1.trans g.symm)
      have g3 := hne y₃ d₃ fun g => n₂ (g1.trans g.symm)
      exact n₃ (g2.trans g3.symm)
    · have g1 := hne y₁ d₁ g1
      by_cases g2 : y₂ = G' (a + c)
      · exact n₂ (g1.trans (hne y₃ d₃ fun g => n₃ (g2.trans g.symm)).symm)
      · exact n₁ (g1.trans (hne y₂ d₂ g2).symm)
  obtain ⟨γ, hγ, γ0, γ1⟩ := H.extend p y (dist_pos.1 (by rwa [hy])) (by rw [hy]; linarith)
  rw [hy] at hγ γ1
  have hγ : IsRay γ (-c) c := hγ.mono (by linarith) (by linarith)
  have mc : c ∈ Icc (-c) c := ⟨by linarith, le_rfl⟩
  have mz : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith, hc.le⟩
  -- the ray does not meet the path in either direction
  have g1 : ∀ t ∈ Icc (-c) c, t ≠ 0 → γ t ≠ G' (a + t) := fun t ht ht0 e => f1 (by
    rw [← γ1]
    exact hγ.eqOn_of_eq H.nonBranching hσ (by simp only [γ0, add_zero, Ea]) ht ht0 e mc)
  have hσ' : IsRay (fun t => G' (a + -t)) (-c) c := fun s hs t ht => by
    rw [show |t - s| = |(-t) - (-s)| by rw [← abs_neg]; congr 1; ring]
    exact hσ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have g2 : ∀ t ∈ Icc (-c) c, t ≠ 0 → γ t ≠ G' (a + -t) := fun t ht ht0 e => f2 (by
    rw [← γ1]
    exact hγ.eqOn_of_eq H.nonBranching hσ' (by simp only [γ0, neg_zero, add_zero, Ea]) ht ht0 e mc)
  have g3 : ∀ t ∈ Icc (-c) c, t ≠ 0 → γ t ≠ G' (a + |t|) ∧ γ t ≠ G' (a + -|t|) := fun t ht ht0 => by
    rcases abs_choice t with k | k <;> rw [k]
    · exact ⟨g1 t ht ht0, g2 t ht ht0⟩
    · exact ⟨g2 t ht ht0, by rw [neg_neg]; exact g1 t ht ht0⟩
  refine ⟨c, hc, γ, hγ, γ0, fun t ht ht0 k => ?_⟩
  obtain ⟨g4, g5⟩ := g3 t ht ht0
  have dt : dist p (γ t) = |t| := by rw [← γ0, hγ 0 mz t ht, sub_zero]
  have t0 := abs_pos.2 ht0
  have tc : |t| ≤ c := abs_le.2 ht
  have mt : |t| ∈ Icc (-c) c := ⟨by linarith, tc⟩
  have mt' : -|t| ∈ Icc (-c) c := ⟨by linarith, by linarith⟩
  rcases eq_or_eq_neg_of_abs_eq k with k | k
  · -- beyond `p`
    have m1 : a - h ∈ Icc 0 a := ⟨by linarith, by linarith⟩
    have m2 : a + |t| ∈ Icc 0 (a + e) := ⟨by linarith, by linarith⟩
    have q1 : dist w (G' (a - h)) = a - h := by
      rw [e1 m1, ← G0, hG 0 m0 _ m1, sub_zero, abs_of_nonneg m1.1]
    have q2 : dist (G' (a - h)) p = h := by
      rw [e1 m1, ← Ga, hG _ m1 _ ma, sub_sub_cancel, abs_of_pos h0]
    have q3 : dist (G' (a - h)) (G' (a + |t|)) = h + |t| := by
      rw [hG' _ ⟨m1.1, by linarith⟩ _ m2 (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]
      ring
    have q4 : dist p (G' (a + |t|)) = |t| := by
      rw [← Ea, hG' _ ⟨by linarith, by linarith⟩ _ m2 (abs_le.2 ⟨by linarith, by linarith⟩),
        abs_of_nonneg (by linarith)]
      ring
    have q5 : dist (G' (a - h)) (γ t) = h + |t| := by
      have t1 := dist_triangle w (G' (a - h)) (γ t)
      have t2 := dist_triangle (G' (a - h)) p (γ t)
      exact le_antisymm (by linarith) (by linarith)
    have q6 := H.nonBranching (G' (a - h)) p (γ t) (G' (a + |t|)) (dist_pos.1 (by rwa [q2])) (by rw [q5, q2, dt])
      (by rw [q3, q2, q4])
    rw [dt, q4, sub_self, abs_zero] at q6
    exact g4 (dist_eq_zero.1 q6.symm)
  · -- before `p`
    have m1 : a - |t| ∈ Icc 0 a := ⟨by linarith, by linarith⟩
    have q1 : dist w (G (a - |t|)) = a - |t| := by rw [← G0, hG 0 m0 _ m1, sub_zero, abs_of_nonneg m1.1]
    have q2 : dist (G (a - |t|)) p = |t| := by rw [← Ga, hG _ m1 _ ma, sub_sub_cancel, abs_abs]
    refine hu ⟨γ t, G (a - |t|), fun e => g5 ?_, ?_, ?_, ?_⟩
    · rw [← sub_eq_add_neg, e1 m1]; exact e
    · rw [q1]; linarith
    · rw [dist_comm (γ t), dt]; linarith
    · rw [q1, q2]; exact sub_add_cancel _ _

/-- Statement (M) of the notes. If there is one shortest path from `w` to `p` and one from `w'` to `p`, and the sum of
the distances from `w` and `w'` has a local maximum at `p`, the two paths together are at least as long as half of a
great circle. -/
theorem Homogeneous.sn_nonpos (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {w w' p : X}
    (hu : ¬ TwoPaths w p) (hu' : ¬ TwoPaths w' p) (hp : 2 * h ≤ dist w p) (hp' : 2 * h ≤ dist w' p)
    (hk : Short k (dist w p)) (hk' : Short k (dist w' p))
    (hmax : ∀ᶠ y in 𝓝 p, dist w y + dist w' y ≤ dist w p + dist w' p) : sn k (dist w p + dist w' p) ≤ 0 := by
  obtain ⟨c, hc, γ, hγ, hγ0, hna⟩ := H.exists_transversal hs hh hu hp
  exact H.sn_nonpos_of_max hs hh hu hu' hp hp' hk hk' hc hγ hγ0 hna hmax

end PhysicalMemory
