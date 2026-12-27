module

public import PhysicalMemory.Geometry.Polar

/-!
# Geodesics from one point meet

In a closed space of positive constant curvature `k` and dimension at least two, all geodesics that start at one point
are at one point at the time `π / √k`. This is statement (P) in Section 5 of `notes/CUTPOINTS.md`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

open scoped Manifold ContDiff

namespace PhysicalMemory

open Set Filter Topology Metric Bundle

variable {X : Type} [MetricSpace X] {k r e h : ℝ} {n : ℕ}

/-- What is used of a closed space of dimension `n` and constant curvature `k`. -/
structure ConstantSpace (X : Type) [MetricSpace X] (k r e : ℝ) (n : ℕ) : Prop extends Homogeneous X k r e where
  short : Short k r
  polar : ∀ x : X, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ D : EuclideanSpace ℝ (Fin n) → ℝ → X, Polar k x ρ D

theorem LawOfCosines.exists_constantSpace {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 (d + 1)) x)] (hd : 1 ≤ d) (hX : IsClosedRiemannian (d + 1) X)
    (H : LawOfCosines X k r) (hr : 0 < r) : ∃ r' e, ConstantSpace X k r' e (d + 1) := by
  have := hX.compact
  have := hX.manifold
  have := hX.smooth
  have := hX.distance
  let E := EuclideanSpace ℝ (Fin (d + 1))
  choose C hC using fun q : X => exists_rayChart (E := E) q
  choose r₁ h1 h1' h2 using fun q => (C q).exists_through
  -- the length of the extension
  obtain ⟨e, he, h4⟩ : ∃ e > 0, ∀ x ∈ (univ : Set X), ∀ y : X, x ≠ y → dist x y < e → ∃ σ : ℝ → X,
      IsRay σ (-e) (dist x y + e) ∧ σ 0 = x ∧ σ (dist x y) = y := by
    refine isCompact_univ.induction_on (p := fun s => ∃ e > 0, ∀ x ∈ s, ∀ y : X, x ≠ y → dist x y < e →
      ∃ σ : ℝ → X, IsRay σ (-e) (dist x y + e) ∧ σ 0 = x ∧ σ (dist x y) = y) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨e, he, h⟩
      exact ⟨e, he, fun x hx => h x (hst hx)⟩
    · rintro s t ⟨e, he, h⟩ ⟨e', he', h'⟩
      have a1 := min_le_left e e'
      have a2 := min_le_right e e'
      refine ⟨min e e', lt_min he he', fun x hx y hne hd => ?_⟩
      rcases hx with hx | hx
      · obtain ⟨σ, b1, b2⟩ := h x hx y hne (hd.trans_le a1)
        exact ⟨σ, b1.mono (by linarith) (by linarith), b2⟩
      · obtain ⟨σ, b1, b2⟩ := h' x hx y hne (hd.trans_le a2)
        exact ⟨σ, b1.mono (by linarith) (by linarith), b2⟩
    · intro q _
      have h0 := h1 q
      refine ⟨ball q (r₁ q / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q (by linarith)), r₁ q / 2, by linarith,
        fun x hx y hne hd => ?_⟩
      have hx := mem_ball.1 hx
      obtain ⟨σ, b1, -, b2, b3, -⟩ := h2 q x (mem_ball.2 (by linarith)) y
        (mem_ball.2 (by linarith [dist_triangle_left y q x])) hne
      exact ⟨σ, b1.mono (by linarith) (by linarith), b2, b3⟩
  obtain ⟨r', hr', hrr, hk⟩ : ∃ r' > 0, r' ≤ r ∧ (0 < k → √k * r' < Real.pi) := by
    refine ⟨min r (1 / (√k + 1)), lt_min hr (by positivity), min_le_left _ _, fun hk => ?_⟩
    have k1 : √k * min r (1 / (√k + 1)) ≤ √k * (1 / (√k + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg k)
    have k2 : √k * (1 / (√k + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith [Real.two_le_pi]
  have hom : Homogeneous X k r' e := ⟨hX.compact, hX.shortestPaths,
    hX.locallyNonBranching.nonBranching hX.shortestPaths, threePoints_of_chartedSpace (d := d + 1) (by omega),
    H.mono hrr, he, fun x => h4 x (mem_univ x)⟩
  exact ⟨r', e, hom, ⟨hr', hk⟩, fun x => (C x).exists_polar (hC x) hom hr' hk finrank_euclideanSpace_fin (by omega)⟩

/-- There are arbitrarily small steps. -/
theorem ConstantSpace.exists_step (H : ConstantSpace X k r e n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h, Step k r h ∧ 2 * h < e ∧ 2 * h ≤ ρ := by
  have h1 := H.short.1
  have h2 := H.pos
  refine ⟨min (r / 16) (min (e / 4) (ρ / 2)), ⟨lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_, H.short⟩,
    ?_, ?_⟩
  · linarith [min_le_left (r / 16) (min (e / 4) (ρ / 2))]
  · linarith [min_le_right (r / 16) (min (e / 4) (ρ / 2)), min_le_left (e / 4) (ρ / 2)]
  · linarith [min_le_right (r / 16) (min (e / 4) (ρ / 2)), min_le_right (e / 4) (ρ / 2)]

/-- Geodesics from one point that have another early point in common are equal. -/
theorem LocalRay.eqOn_of_eq (H : LawOfCosines X k r) (hs : Step k r h) {G G' : ℝ → X} {T : ℝ} (hT : h ≤ T)
    (hG : LocalRay G (2 * h) 0 T) (hG' : LocalRay G' (2 * h) 0 T) (h0 : G 0 = G' 0) (h1 : G h = G' h) :
    EqOn G G' (Icc 0 T) := by
  have hr := hs.le
  have hh := hs.pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image
    ((contDiff_sn (k := k)).continuous.pow 2).continuousOn
  intro s hs1
  by_contra hne
  have hd := dist_pos.2 hne
  have hε : 0 < min (r / 8) (dist (G s) (G' s)) := lt_min (by linarith) hd
  have k1 := hs.sn_ne hh (by linarith)
  have k2 := vs_pos (k := k) hε fun hk => (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith))
    (Real.sqrt_nonneg k)).trans (hs.short.2 hk).le
  have k3 := close_of_close H hs hT hG hG' h0 (min_le_left _ _) hε (M := M)
    (fun s hs => hM (mem_image_of_mem _ hs)) (by rw [h1, dist_self, vs_zero, zero_mul]; positivity) s hs1
  exact (lt_min_iff.1 k3).2.false

/-- Geodesics can be extended to any length. -/
theorem Homogeneous.exists_long (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {G : ℝ → X} {a : ℝ}
    (hG : LocalRay G (2 * h) 0 a) (ha : 2 * h ≤ a) (T : ℝ) :
    ∃ G' : ℝ → X, EqOn G' G (Icc 0 a) ∧ LocalRay G' (2 * h) 0 T := by
  have h0 := hs.pos
  have he := H.pos
  have key : ∀ i : ℕ, ∃ G' : ℝ → X, EqOn G' G (Icc 0 a) ∧ LocalRay G' (2 * h) 0 (a + i * e) := fun i => by
    induction i with
    | zero => exact ⟨G, eqOn_refl _ _, by simpa using hG⟩
    | succ i ih =>
      obtain ⟨G₁, e1, h1⟩ := ih
      have k0 : 0 ≤ (i : ℝ) * e := by positivity
      obtain ⟨G₂, e2, h2⟩ := H.exists_extension h1 (by linarith) (by linarith) le_rfl hh
      refine ⟨G₂, fun s hs => (e2 ⟨hs.1, by linarith [hs.2]⟩).trans (e1 hs), ?_⟩
      convert h2 using 1
      push_cast; ring
  obtain ⟨i, hi⟩ := exists_nat_ge ((T - a) / e)
  rw [div_le_iff₀ he] at hi
  obtain ⟨G', h1, h2⟩ := key i
  exact ⟨G', h1, h2.mono le_rfl le_rfl (by linarith)⟩

/-- Long geodesics from `x` in all directions. -/
structure LongPolar (k r h T : ℝ) (x : X) (D : EuclideanSpace ℝ (Fin n) → ℝ → X) : Prop where
  path : ∀ u, ‖u‖ = 1 → LocalRay (D u) (2 * h) 0 T
  zero : ∀ u, ‖u‖ = 1 → D u 0 = x
  surj : ∀ G : ℝ → X, ∀ T', h ≤ T' → T' ≤ T → LocalRay G (2 * h) 0 T' → G 0 = x → ∃ u, ‖u‖ = 1 ∧ EqOn G (D u) (Icc 0 T')
  early : ∀ u, ‖u‖ = 1 → ∀ u', ‖u'‖ = 1 → ∀ s ∈ Icc 0 h, ∀ t ∈ Icc 0 h,
    vs k (dist (D u s) (D u' t)) = third k (inner ℝ u u') s t
  close : ∀ u, ‖u‖ = 1 → ∀ᶠ u' in 𝓝 u, ‖u'‖ = 1 → ∀ s ∈ Icc 0 T, dist (D u s) (D u' s) < r / 8
  third : ∀ u, ‖u‖ = 1 → ∀ᶠ u' in 𝓝 u, ‖u'‖ = 1 → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ h →
    vs k (dist (D u s) (D u' t)) = third k (inner ℝ u u') s t

theorem Homogeneous.exists_longPolar (H : Homogeneous X k r e) (hs : Step k r h) (hh : 2 * h < e) {x : X}
    {D : EuclideanSpace ℝ (Fin n) → ℝ → X} (P : Polar k x (2 * h) D) {T : ℝ} (hT : 2 * h ≤ T) :
    ∃ D' : EuclideanSpace ℝ (Fin n) → ℝ → X, LongPolar k r h T x D' := by
  have h0 := hs.pos
  have hr := hs.le
  have key : ∀ u, ∃ G : ℝ → X, ‖u‖ = 1 → EqOn G (D u) (Icc 0 (2 * h)) ∧ LocalRay G (2 * h) 0 T := fun u => by
    by_cases hu : ‖u‖ = 1
    · obtain ⟨G, h1, h2⟩ := H.exists_long hs hh ((P.ray u hu).mono (by linarith) le_rfl).localRay le_rfl T
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨D u, fun h => absurd h hu⟩
  choose D' hD using key
  have m0 : (0 : ℝ) ∈ Icc 0 (2 * h) := ⟨le_rfl, by linarith⟩
  have m1 : h ∈ Icc 0 (2 * h) := ⟨h0.le, by linarith⟩
  have z : ∀ u, ‖u‖ = 1 → D' u 0 = x := fun u hu => ((hD u hu).1 m0).trans (P.zero u hu)
  have near : ∀ u, ‖u‖ = 1 → ∀ᶠ u' in 𝓝 u, ‖u'‖ = 1 → (∀ s ∈ Icc 0 T, dist (D' u s) (D' u' s) < r / 8) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s - t| ≤ h →
        vs k (dist (D' u s) (D' u' t)) = PhysicalMemory.third k (inner ℝ u u') s t := fun u hu => by
    obtain ⟨θ, hθ, hclose⟩ := exists_close H.law hs T (ε := r / 8) le_rfl (by linarith)
    have hsn : 0 < sn k h ^ 2 := by have := hs.sn_ne h0 (by linarith); positivity
    have hθ' : 0 < min θ h := lt_min hθ h0
    have k2 := vs_pos (k := k) hθ' fun hk => (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith))
      (Real.sqrt_nonneg k)).trans (hs.short.2 hk).le
    have c1 : Tendsto (fun u' => (1 - inner ℝ u u') * sn k h ^ 2) (𝓝 u) (𝓝 0) := by
      have : Continuous fun u' : EuclideanSpace ℝ (Fin n) => (1 - inner ℝ u u') * sn k h ^ 2 := by fun_prop
      refine this.tendsto' _ _ ?_
      rw [real_inner_self_eq_norm_sq, hu]; ring
    filter_upwards [c1.eventually_lt_const k2] with u' h1 hu'
    have e1 : vs k (dist (D' u h) (D' u' h)) = (1 - inner ℝ u u') * sn k h ^ 2 := by
      rw [(hD u hu).1 m1, (hD u' hu').1 m1, P.third u hu u' hu' h m1 h m1, third_self]
    have d1 : ∀ u, ‖u‖ = 1 → dist x (D' u h) = h := fun u hu => by
      rw [← z u hu, (hD u hu).2 0 ⟨le_rfl, by linarith⟩ h ⟨h0.le, by linarith⟩
        (by rw [sub_zero, abs_of_pos h0]; linarith), sub_zero, abs_of_pos h0]
    have d2 : dist (D' u h) (D' u' h) < θ := by
      by_contra hge
      have k3 := (min_le_left θ h).trans (not_lt.1 hge)
      have k4 := dist_triangle_left (D' u h) (D' u' h) x
      rw [d1 u hu, d1 u' hu'] at k4
      rcases k3.eq_or_lt with k5 | k5
      · rw [← k5] at e1; linarith
      · have := vs_strictMono (k := k) hθ'.le k5 fun hk => (mul_le_mul_of_nonneg_left (by linarith)
          (Real.sqrt_nonneg k)).trans (hs.short.2 hk).le
        linarith
    have k3 := hclose (by linarith) le_rfl (hD u hu).2 (hD u' hu').2 ((z u hu).trans (z u' hu').symm) d2
    refine ⟨k3, ?_⟩
    obtain ⟨δ, hδ⟩ := exists_third H.law hs (by linarith) (by linarith) (hD u hu).2 (hD u' hu').2
      ((z u hu).trans (z u' hu').symm) fun s hs1 _ => (k3 s hs1).trans (by linarith)
    have e2 := hδ h ⟨h0.le, by linarith⟩ h ⟨h0.le, by linarith⟩ (by simp [h0.le])
    rw [third_self, e1] at e2
    have k4 := mul_right_cancel₀ hsn.ne' e2
    have k5 : δ = inner ℝ u u' := by linarith
    rwa [k5] at hδ
  refine ⟨D', fun u hu => (hD u hu).2, z, fun G T' h1 h2 hG G0 => ?_, fun u hu u' hu' s hs t ht => ?_,
    fun u hu => (near u hu).mono fun u' k hu' => (k hu').1, fun u hu => (near u hu).mono fun u' k hu' => (k hu').2⟩
  · have d1 : dist x (G h) = h := by
      rw [← G0, hG 0 ⟨le_rfl, by linarith⟩ h ⟨h0.le, h1⟩ (by rw [sub_zero, abs_of_pos h0]; linarith), sub_zero,
        abs_of_pos h0]
    obtain ⟨u, hu, h3⟩ := P.surj (G h) (by rw [d1]; linarith)
    rw [d1] at h3
    exact ⟨u, hu, hG.eqOn_of_eq H.law hs h1 ((hD u hu).2.mono le_rfl le_rfl h2) (G0.trans (z u hu).symm)
      (h3.symm.trans ((hD u hu).1 m1).symm)⟩
  · rw [(hD u hu).1 ⟨hs.1, by linarith [hs.2]⟩, (hD u' hu').1 ⟨ht.1, by linarith [ht.2]⟩]
    exact P.third u hu u' hu' s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩

/-- Statement (P) of the notes. Geodesics from one point meet at the time `π / √k`. -/
theorem ConstantSpace.meet (H : ConstantSpace X k r e n) (hn : 2 ≤ n) (hk : 0 < k) {T : ℝ} (hT : √k * T = Real.pi)
    {G G' : ℝ → X} {ρ : ℝ} (hρ : 0 < ρ) (hG : LocalRay G ρ 0 T) (hG' : LocalRay G' ρ 0 T) (h0 : G 0 = G' 0) :
    G T = G' T := by
  have hT0 : 0 < T := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg k) (not_lt.1 h)
    linarith [Real.pi_pos]
  obtain ⟨ρ₀, hρ₀, hpol⟩ := H.polar (G 0)
  obtain ⟨h, hs, hh, hle⟩ := H.exists_step (lt_min hρ (lt_min hρ₀ hT0))
  simp only [le_min_iff] at hle
  obtain ⟨b1, b2, b3⟩ := hle
  have hpos := hs.pos
  have hr := hs.le
  obtain ⟨D, P⟩ := hpol (2 * h) (by linarith) b2
  obtain ⟨D', L⟩ := H.exists_longPolar hs hh P b3
  have mT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have sT : sn k T = 0 := by
    have : sn k T = Real.sin (√k * T) / √k := by simp only [sn, hk, ite_true]
    rw [this, hT, Real.sin_pi, zero_div]
  have loc : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ᶠ u' in 𝓝[sphere 0 1] u, D' u T = D' u' T := fun u hu => by
    have hu := mem_sphere_zero_iff_norm.1 hu
    filter_upwards [nhdsWithin_le_nhds (L.third u hu), nhdsWithin_le_nhds (L.close u hu), self_mem_nhdsWithin]
      with u' h1 h3 h2
    have hu' := mem_sphere_zero_iff_norm.1 h2
    have k1 := h1 hu' T mT T mT (by simp [hpos.le])
    have k2 := h3 hu' T mT
    rw [third_self, sT, zero_pow two_ne_zero, mul_zero] at k1
    exact dist_eq_zero.1 (eq_zero_of_vs dist_nonneg (fun hk => (mul_le_mul_of_nonneg_left (by linarith)
      (Real.sqrt_nonneg k)).trans (hs.short.2 hk).le) k1)
  have all : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ u' ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      D' u T = D' u' T := fun u hu u' hu' => by
    have : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn
    exact (isPreconnected_sphere this 0 1).induction₂ (fun u u' => D' u T = D' u' T) loc (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) hu hu'
  obtain ⟨u, hu, e1⟩ := L.surj G T (by linarith) le_rfl (hG.mono b1 le_rfl le_rfl) rfl
  obtain ⟨u', hu', e2⟩ := L.surj G' T (by linarith) le_rfl (hG'.mono b1 le_rfl le_rfl) h0.symm
  rw [e1 mT, e2 mT]
  exact all u (mem_sphere_zero_iff_norm.2 hu) u' (mem_sphere_zero_iff_norm.2 hu')

end PhysicalMemory
