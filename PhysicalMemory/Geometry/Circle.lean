module

public import PhysicalMemory.Geometry.Slab
public import PhysicalMemory.Geometry.Pairs
public import PhysicalMemory.Geometry.Region
public import PhysicalMemory.Topology.Domain

/-!
# Closed manifolds of dimension one

Any two connected closed Riemannian manifolds of dimension one are similar, because they are circles. The proof uses
shortest paths. Small spheres have at most two points, so a curve that is locally a shortest path is determined by a
short piece. Such a curve from `[0, ∞)` returns to a point where it has been, and then it is periodic.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {X : Type} [MetricSpace X]

/-- The curve is a shortest path on every piece of `I` that is not longer than `η`. -/
def Straight (η : ℝ) (I : Set ℝ) (g : ℝ → X) : Prop := ∀ s ∈ I, ∀ t ∈ I, |s - t| ≤ η → dist (g s) (g t) = |s - t|

/-- Small spheres have at most two points. -/
def TwoSided (X : Type) [MetricSpace X] (η : ℝ) : Prop :=
  ∀ x y₁ y₂ y₃ : X, ∀ δ, 0 < δ → δ ≤ η → dist x y₁ = δ → dist x y₂ = δ → dist x y₃ = δ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ = y₃

/-- The image of an interval is a neighborhood of the image of its center. -/
theorem image_Ioo_mem_nhds [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] {σ : ℝ → X} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hc : ContinuousOn σ (Ioo a b)) (hi : InjOn σ (Ioo a b)) : σ '' Ioo a b ∈ 𝓝 (σ t) := by
  have hκ : 0 < min (t - a) (b - t) / 2 := half_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  set κ := min (t - a) (b - t) / 2 with hκdef
  have hm : ∀ x : ℝ, t + κ * Real.arctan x ∈ Ioo a b := fun x => by
    have h1 := min_le_left (t - a) (b - t)
    have h2 := min_le_right (t - a) (b - t)
    have h3 := Real.arctan_lt_pi_div_two x
    have h4 := Real.neg_pi_div_two_lt_arctan x
    have h5 := Real.pi_le_four
    constructor <;> nlinarith
  have h1 := range_mem_nhds 1 (X := EuclideanSpace ℝ (Fin 1)) (Y := X) (f := fun v => σ (t + κ * Real.arctan (v 0)))
    (hc.comp_continuous (by fun_prop) fun v => hm _) (fun v w h => by
      have h1 := hi (hm _) (hm _) h
      have h2 := Real.arctan_injective (mul_left_cancel₀ hκ.ne' (add_left_cancel h1))
      ext i; rw [Subsingleton.elim i 0]; exact h2) 0
  simp only [PiLp.zero_apply, Real.arctan_zero, mul_zero, add_zero] at h1
  refine mem_of_superset h1 ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨_, hm _, rfl⟩

/-- A shortest path through the middle of a small ball fills it. -/
theorem ball_subset_image [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] (hS : ShortestPaths X) {σ : ℝ → X} {δ : ℝ}
    (hδ : 0 < δ) (hσ : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ, dist (σ s) (σ t) = |s - t|) :
    ball (σ 0) δ ⊆ σ '' Ioo (-δ) δ := by
  have hc : ContinuousOn σ (Icc (-δ) δ) := LipschitzOnWith.continuousOn (K := 1) (.of_dist_le_mul fun s hs t ht => by
    rw [hσ s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq])
  have hi : InjOn σ (Icc (-δ) δ) := fun s hs t ht h => by
    have := hσ s hs t ht; rw [h, dist_self] at this; linarith [abs_eq_zero.1 this.symm]
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  refine (isPreconnected_ball' hS _ _).subset_of_closure_inter_subset (isOpen_iff_mem_nhds.2 ?_)
    ⟨σ 0, mem_ball_self hδ, 0, ⟨by linarith, hδ⟩, rfl⟩ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact image_Ioo_mem_nhds ht (hc.mono Ioo_subset_Icc_self) (hi.mono Ioo_subset_Icc_self)
  · rintro y ⟨h1, h2⟩
    obtain ⟨t, ht, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn hc).isClosed h1
    rw [mem_ball, hσ t ht 0 h0, sub_zero] at h2
    exact ⟨t, abs_lt.1 h2, rfl⟩

/-- Two shortest paths whose ends have the right distance form one shortest path. -/
theorem straight_glue {c : ℝ → X} {a m b : ℝ} (h1 : ∀ s ∈ Icc a m, ∀ t ∈ Icc a m, dist (c s) (c t) = |s - t|)
    (h2 : ∀ s ∈ Icc m b, ∀ t ∈ Icc m b, dist (c s) (c t) = |s - t|) (ham : a ≤ m) (hmb : m ≤ b)
    (h : dist (c a) (c b) = b - a) : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (c s) (c t) = |s - t| := by
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (c s) (c t) = |s - t| := fun s hs t ht hst => by
    rcases le_total t m with k | k
    · exact h1 s ⟨hs.1, hst.trans k⟩ t ⟨ht.1, k⟩
    rcases le_total m s with k' | k'
    · exact h2 s ⟨k', hs.2⟩ t ⟨k, ht.2⟩
    have a1 := h1 s ⟨hs.1, k'⟩ m ⟨ham, le_rfl⟩
    have a2 := h2 m ⟨le_rfl, hmb⟩ t ⟨k, ht.2⟩
    have a3 := h1 a ⟨le_rfl, ham⟩ s ⟨hs.1, k'⟩
    have a4 := h2 t ⟨k, ht.2⟩ b ⟨hmb, le_rfl⟩
    rw [abs_of_nonpos (by linarith)] at a1 a2 ⊢
    rw [abs_of_nonpos (by linarith [hs.1])] at a3
    rw [abs_of_nonpos (by linarith [ht.2])] at a4
    have b1 := dist_triangle (c s) (c m) (c t)
    have b2 := dist_triangle4 (c a) (c s) (c t) (c b)
    linarith
  intro s hs t ht
  rcases le_total s t with k | k
  · exact key s hs t ht k
  · rw [dist_comm, abs_sub_comm]; exact key t ht s hs k

theorem twoSided [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] (hS : ShortestPaths X) {r e η : ℝ} (h : Extends X r e)
    (hr : η < r) (he : η < e) : TwoSided X η := by
  intro x y₁ y₂ y₃ δ hδ hη h1 h2 h3 h12 h13
  obtain ⟨z, z1, z2⟩ := h y₁ x (by rw [dist_comm, h1]; linarith) δ hδ.le (by linarith)
  obtain ⟨α, α0, α1, αd⟩ := hS x y₁
  obtain ⟨β, β0, β1, βd⟩ := hS x z
  rw [h1] at α1 αd
  rw [z1] at β1 βd
  -- the path from `y₁` through `x` to `z`
  let σ (s : ℝ) : X := if s ≤ 0 then α (-s) else β s
  have σn : ∀ {s}, s ≤ 0 → σ s = α (-s) := fun {s} hs => by simp only [σ, ite_eq_left hs]
  have σp : ∀ {s}, 0 ≤ s → σ s = β s := fun {s} hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [σn le_rfl, neg_zero, α0, β0]
    · simp only [σ, ite_eq_right (not_le.2 hs)]
  have hσ := straight_glue (c := σ) (a := -δ) (m := 0) (b := δ) (fun s hs t ht => by
      rw [σn hs.2, σn ht.2, αd _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      congr 1; ring) (fun s hs t ht => by
      rw [σp hs.1, σp ht.1, βd _ hs _ ht, abs_sub_comm]) (by linarith) hδ.le (by
      rw [σn (by linarith), neg_neg, σp hδ.le, α1, β1, z2, dist_comm, h1]; ring)
  have hball := ball_subset_image hS hδ hσ
  have e0 : σ 0 = x := by rw [σp le_rfl, β0]
  have e1 : σ (-δ) = y₁ := by rw [σn (by linarith), neg_neg, α1]
  have e2 : σ δ = z := by rw [σp hδ.le, β1]
  rw [e0] at hball
  -- every point of the sphere is one of the two ends
  have key : ∀ y, dist x y = δ → y₁ ≠ y → y = z := fun y hy hne => by
    by_contra hne'
    obtain ⟨γ, γ0, γ1, γd⟩ := hS x y
    rw [hy] at γ1 γd
    obtain ⟨u, hu, hu'⟩ := exists_between (show 0 < min δ (min (dist y₁ y) (dist z y) / 2) from
      lt_min hδ (half_pos (lt_min (dist_pos.2 hne) (dist_pos.2 fun k => hne' k.symm))))
    have u1 := hu'.trans_le (min_le_left _ _)
    have u2 := hu'.trans_le (min_le_right _ _)
    have u3 := min_le_left (dist y₁ y) (dist z y)
    have u4 := min_le_right (dist y₁ y) (dist z y)
    have g1 := γd 0 ⟨le_rfl, hδ.le⟩ (δ - u) ⟨by linarith, by linarith⟩
    have g2 := γd (δ - u) ⟨by linarith, by linarith⟩ δ ⟨hδ.le, le_rfl⟩
    rw [γ0, sub_zero, abs_of_pos (by linarith)] at g1
    rw [γ1, sub_sub_cancel, abs_of_pos hu] at g2
    obtain ⟨t, ht, ht'⟩ := hball (show γ (δ - u) ∈ ball x δ by rw [mem_ball, dist_comm, g1]; linarith)
    have g3 := hσ 0 ⟨by linarith, hδ.le⟩ t ⟨ht.1.le, ht.2.le⟩
    rw [e0, ht', g1, zero_sub, abs_neg] at g3
    rcases abs_choice t with k | k <;> rw [k] at g3
    · have g4 := hσ δ ⟨by linarith, le_rfl⟩ t ⟨ht.1.le, ht.2.le⟩
      rw [e2, ht', abs_of_pos (by linarith [ht.2])] at g4
      linarith [dist_triangle z (γ (δ - u)) y]
    · have g4 := hσ (-δ) ⟨le_rfl, by linarith⟩ t ⟨ht.1.le, ht.2.le⟩
      rw [e1, ht', abs_of_neg (by linarith [ht.1])] at g4
      linarith [dist_triangle y₁ (γ (δ - u)) y]
  rw [key y₂ h2 h12, key y₃ h3 h13]

/-! ### Curves that are locally shortest paths -/

section Curves

variable {r e η δ : ℝ} (hT : TwoSided X η) (hE : Extends X r e) (hδ : 0 < δ) (hδη : 2 * δ ≤ η) (hr : δ < r) (he : δ < e)
include hT hE hδ hδη hr he

/-- A curve is determined by a start of length `δ`. -/
theorem Straight.agree {g₁ g₂ : ℝ → X} {ℓ : ℝ} (h1 : Straight η (Icc 0 ℓ) g₁) (h2 : Straight η (Icc 0 ℓ) g₂)
    (hℓ : δ ≤ ℓ) (h0 : g₁ 0 = g₂ 0) (h : g₁ δ = g₂ δ) : ∀ t ∈ Icc 0 ℓ, g₁ t = g₂ t := by
  have start : ∀ t ∈ Icc 0 δ, g₁ t = g₂ t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | k
    · exact h0
    rcases ht.2.eq_or_lt with rfl | k'
    · exact h
    have m0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, by linarith⟩
    have mδ : δ ∈ Icc 0 ℓ := ⟨hδ.le, hℓ⟩
    have mt : t ∈ Icc 0 ℓ := ⟨k.le, by linarith⟩
    have a1 := h1 0 m0 δ mδ (by rw [zero_sub, abs_neg, abs_of_pos hδ]; linarith)
    rw [zero_sub, abs_neg, abs_of_pos hδ] at a1
    obtain ⟨z, z1, z2⟩ := hE (g₁ 0) (g₁ δ) (by rw [a1]; exact hr) (δ - t) (by linarith) (by linarith)
    have key : ∀ g : ℝ → X, Straight η (Icc 0 ℓ) g → g 0 = g₁ 0 → g δ = g₁ δ → dist (g₁ δ) (g t) = δ - t ∧ z ≠ g t :=
      fun g hg k0 k1 => by
        have b1 := hg δ mδ t mt (by rw [abs_of_pos (by linarith)]; linarith)
        have b2 := hg 0 m0 t mt (by rw [zero_sub, abs_neg, abs_of_pos k]; linarith)
        rw [abs_of_pos (by linarith), k1] at b1
        rw [zero_sub, abs_neg, abs_of_pos k, k0] at b2
        refine ⟨b1, fun k => ?_⟩
        rw [k, b2, a1] at z2; linarith
    obtain ⟨c1, c2⟩ := key g₁ h1 rfl rfl
    obtain ⟨c3, c4⟩ := key g₂ h2 h0.symm h.symm
    exact hT _ z _ _ (δ - t) (by linarith) (by linarith) z1 c1 c3 c2 c4
  have step : ∀ n : ℕ, ∀ t ∈ Icc 0 ℓ, t ≤ ((n : ℝ) + 1) * δ → g₁ t = g₂ t := by
    intro n
    induction n with
    | zero => intro t ht h; exact start t ⟨ht.1, by simpa using h⟩
    | succ n ih =>
      intro t ht h
      rcases le_or_gt t (((n : ℝ) + 1) * δ) with k | k
      · exact ih t ht k
      set R := ((n : ℝ) + 1) * δ with hR
      have hR1 : δ ≤ R := by rw [hR]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hR2 : t ≤ R + δ := by push_cast at h; rw [hR]; linarith
      have mR : R ∈ Icc 0 ℓ := ⟨by linarith, by linarith [ht.2]⟩
      have ms : R - (t - R) ∈ Icc 0 ℓ := ⟨by linarith, by linarith [ht.2]⟩
      have eR := ih R mR le_rfl
      have es := ih _ ms (by linarith)
      have key : ∀ g : ℝ → X, Straight η (Icc 0 ℓ) g → dist (g R) (g t) = t - R ∧
          dist (g R) (g (R - (t - R))) = t - R ∧ g (R - (t - R)) ≠ g t := fun g hg => by
        have b1 := hg R mR t ht (by rw [abs_of_neg (by linarith)]; linarith)
        have b2 := hg R mR _ ms (by rw [abs_of_pos (by linarith)]; linarith)
        have b3 := hg _ ms t ht (by rw [abs_of_neg (by linarith)]; linarith)
        rw [abs_of_neg (by linarith)] at b1 b3
        rw [abs_of_pos (by linarith)] at b2
        exact ⟨by linarith, by linarith, dist_pos.1 (by linarith)⟩
      obtain ⟨c1, c2, c3⟩ := key g₁ h1
      obtain ⟨d1, -, d3⟩ := key g₂ h2
      rw [← eR] at d1
      rw [← es] at d3
      exact hT _ _ _ _ (t - R) (by linarith) (by linarith) c2 c1 d1 c3 d3
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  rw [div_lt_iff₀ hδ] at hn
  exact step n t ht (by linarith)

variable {c : ℝ → X} (hc : Straight η (Ici 0) c)
include hc

/-- A curve that starts at a point of `c` follows `c` forwards or backwards. -/
theorem Straight.follow {g : ℝ → X} {ℓ s : ℝ} (hg : Straight η (Icc 0 ℓ) g) (hℓ : δ ≤ ℓ) (hs : δ ≤ s)
    (h0 : g 0 = c s) : (g δ = c (s + δ) ∧ ∀ t ∈ Icc 0 ℓ, g t = c (s + t)) ∨
      g δ = c (s - δ) ∧ (ℓ ≤ s → ∀ t ∈ Icc 0 ℓ, g t = c (s - t)) := by
  have a1 := hc s (by simp only [mem_Ici]; linarith) (s + δ) (by simp only [mem_Ici]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)
  have a2 := hc s (by simp only [mem_Ici]; linarith) (s - δ) (by simp only [mem_Ici]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have a3 := hc (s - δ) (by simp only [mem_Ici]; linarith) (s + δ) (by simp only [mem_Ici]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith)
  have a4 := hg 0 ⟨le_rfl, by linarith⟩ δ ⟨hδ.le, hℓ⟩ (by rw [abs_of_neg (by linarith)]; linarith)
  rw [abs_of_neg (by linarith)] at a1 a3 a4
  rw [abs_of_pos (by linarith)] at a2
  rw [h0] at a4
  by_cases k : g δ = c (s + δ)
  · refine .inl ⟨k, Straight.agree hT hE hδ hδη hr he hg (fun a ha b hb i => ?_) hℓ (by rw [h0, add_zero]) k⟩
    rw [hc _ (by simp only [mem_Ici]; linarith [ha.1]) _ (by simp only [mem_Ici]; linarith [hb.1])
      (by rwa [add_sub_add_left_eq_sub]), add_sub_add_left_eq_sub]
  · have k1 : g δ = c (s - δ) := (hT (c s) (c (s + δ)) _ _ δ hδ (by linarith) (by linarith) (by linarith)
      (by linarith) (Ne.symm k) (dist_pos.1 (by rw [dist_comm]; linarith)))
    refine .inr ⟨k1, fun hℓs => Straight.agree hT hE hδ hδη hr he hg (fun a ha b hb i => ?_) hℓ
      (by rw [h0, sub_zero]) k1⟩
    have e : |s - a - (s - b)| = |a - b| := by rw [sub_sub_sub_cancel_left, abs_sub_comm]
    rw [hc _ (by simp only [mem_Ici]; linarith [ha.2]) _ (by simp only [mem_Ici]; linarith [hb.2]) (by rwa [e]), e]

/-- A curve that returns to a point is periodic. -/
theorem Straight.period {s t : ℝ} (hs : δ ≤ s) (hst : s < t) (h : c s = c t) : ∀ u, 0 ≤ u → c (u + (t - s)) = c u := by
  have hη : η < t - s := by
    by_contra k
    have := hc s (by simp only [mem_Ici]; linarith) t (by simp only [mem_Ici]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
    rw [h, dist_self, abs_of_neg (by linarith)] at this; linarith
  have hfw : ∀ ℓ, Straight η (Icc 0 ℓ) fun u => c (t + u) := fun ℓ a ha b hb i => by
    have k := hc (t + a) (by simp only [mem_Ici]; linarith [ha.1]) (t + b) (by simp only [mem_Ici]; linarith [hb.1])
      (by rwa [add_sub_add_left_eq_sub])
    rwa [add_sub_add_left_eq_sub] at k
  have hbw : ∀ ℓ ≤ t, Straight η (Icc 0 ℓ) fun u => c (t - u) := fun ℓ hℓ a ha b hb i => by
    have e : |t - a - (t - b)| = |a - b| := by rw [sub_sub_sub_cancel_left, abs_sub_comm]
    have k := hc (t - a) (by simp only [mem_Ici]; linarith [ha.2]) (t - b) (by simp only [mem_Ici]; linarith [hb.2])
      (by rwa [e])
    rwa [e] at k
  have hne : c (t + δ) ≠ c (t - δ) := dist_pos.1 (by
    rw [hc _ (by simp only [mem_Ici]; linarith) _ (by simp only [mem_Ici]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)]; linarith)
  -- the curve does not turn back
  have hturn : c (t - δ) ≠ c (s + δ) := fun k => by
    rcases Straight.follow hT hE hδ hδη hr he hc (hbw (t - s) (by linarith)) (by linarith) hs
      (by simp only [sub_zero, h]) with ⟨-, k1⟩ | ⟨k1, -⟩
    · have k2 := k1 ((t - s) / 2 - δ) ⟨by linarith, by linarith⟩
      have k3 := hc (t - ((t - s) / 2 - δ)) (by simp only [mem_Ici]; linarith) (s + ((t - s) / 2 - δ))
        (by simp only [mem_Ici]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
      rw [k2, dist_self, abs_of_pos (by linarith)] at k3
      linarith
    · have k3 := hc (s + δ) (by simp only [mem_Ici]; linarith) (s - δ) (by simp only [mem_Ici]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith)
      rw [← k, k1, dist_self, abs_of_pos (by linarith)] at k3
      linarith
  have hback : c (t - δ) = c (s - δ) := by
    rcases Straight.follow hT hE hδ hδη hr he hc (hbw δ (by linarith)) le_rfl hs (by simp only [sub_zero, h])
      with ⟨k1, -⟩ | ⟨k1, -⟩
    · exact absurd k1 hturn
    · exact k1
  intro u hu
  rcases le_total s u with k | k
  · rcases Straight.follow hT hE hδ hδη hr he hc (hfw (u - s + δ)) (by linarith) hs (by simp only [add_zero, h])
      with ⟨-, k1⟩ | ⟨k1, -⟩
    · have k2 := k1 (u - s) ⟨by linarith, by linarith⟩
      beta_reduce at k2
      rw [show u + (t - s) = t + (u - s) by ring, k2, add_sub_cancel]
    · exact absurd (k1.trans hback.symm) hne
  · rcases Straight.follow hT hE hδ hδη hr he hc (hbw s hst.le) hs hs (by simp only [sub_zero, h])
      with ⟨k1, -⟩ | ⟨-, k1⟩
    · exact absurd k1 hturn
    · have k2 := k1 le_rfl (s - u) ⟨by linarith, by linarith⟩
      beta_reduce at k2
      rw [show u + (t - s) = t - (s - u) by ring, k2, sub_sub_cancel]

end Curves

/-! ### The circle -/

/-- A curve on `[0, ∞)` that is locally a shortest path. -/
theorem exists_straight (hS : ShortestPaths X) [Nonempty X] {r e η : ℝ} (hE : Extends X r e) (hη : 0 < η) (hr : η < r)
    (he : η < e) : ∃ c : ℝ → X, Straight η (Ici 0) c := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have h1 : ∀ x : {x : X × X // dist x.1 x.2 = η}, ∃ z, dist x.1.2 z = η ∧ dist x.1.1 z = 2 * η := fun x => by
    obtain ⟨z, a, b⟩ := hE x.1.1 x.1.2 (by rw [x.2]; exact hr) η hη.le he
    exact ⟨z, a, by rw [b, x.2]; ring⟩
  obtain ⟨x₁, a1, -⟩ := hE x₀ x₀ (by rw [dist_self]; linarith) η hη.le he
  choose z z1 z2 using h1
  let P (n : ℕ) : {x : X × X // dist x.1 x.2 = η} := (fun x => ⟨(x.1.2, z x), z1 x⟩)^[n] ⟨(x₀, x₁), a1⟩
  have hP : ∀ n, P (n + 1) = ⟨((P n).1.2, z (P n)), z1 (P n)⟩ := fun n => Function.iterate_succ_apply' _ _ _
  let p (n : ℕ) : X := (P n).1.1
  have hp : ∀ n, p (n + 1) = (P n).1.2 := fun n => by simp only [p, hP]
  have p1 : ∀ n, dist (p n) (p (n + 1)) = η := fun n => by rw [hp]; exact (P n).2
  have p2 : ∀ n, dist (p n) (p (n + 2)) = 2 * η := fun n => by
    rw [hp (n + 1), hP]; exact z2 (P n)
  choose γ γ0 γ1 γd using fun n => hS (p n) (p (n + 1))
  simp only [p1] at γ1 γd
  let c (t : ℝ) : X := γ ⌊t / η⌋₊ (t - ⌊t / η⌋₊ * η)
  have hc : ∀ n : ℕ, ∀ t ∈ Icc (n * η) ((n + 1 : ℕ) * η), c t = γ n (t - n * η) := fun n t ht => by
    rcases ht.2.eq_or_lt with k | k
    · have k1 : ⌊t / η⌋₊ = n + 1 := by rw [k, mul_div_cancel_right₀ _ hη.ne', Nat.floor_natCast]
      simp only [c, k1]
      rw [k, sub_self, γ0, show ((n + 1 : ℕ) : ℝ) * η - n * η = η by push_cast; ring, γ1]
    · have k1 : ⌊t / η⌋₊ = n := by
        rw [Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ n * η).trans ht.1) hη.le), le_div_iff₀ hη,
          div_lt_iff₀ hη]
        exact ⟨ht.1, by push_cast at k; exact k⟩
      simp only [c, k1]
  have hc1 : ∀ n : ℕ, ∀ s ∈ Icc (n * η) ((n + 1 : ℕ) * η), ∀ t ∈ Icc (n * η) ((n + 1 : ℕ) * η),
      dist (c s) (c t) = |s - t| := fun n s hs t ht => by
    have e : ∀ {s : ℝ}, s ∈ Icc (n * η) ((n + 1 : ℕ) * η) → s - n * η ∈ Icc 0 η := fun hs => by
      have := hs.2; push_cast at this; exact ⟨by linarith [hs.1], by linarith⟩
    rw [hc n s hs, hc n t ht, γd n _ (e hs) _ (e ht), abs_sub_comm, sub_sub_sub_cancel_right]
  have hc0 : ∀ n : ℕ, c (n * η) = p n := fun n => by
    rw [hc n _ ⟨le_rfl, by push_cast; linarith⟩, sub_self, γ0]
  refine ⟨c, ?_⟩
  have key : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), s ≤ t → t - s ≤ η → dist (c s) (c t) = |s - t| := by
    intro s hs t _ hst h
    set n := ⌊s / η⌋₊
    have k1 : n * η ≤ s := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg hs hη.le))
    have k2 : s < (n + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
    have k3 := straight_glue (hc1 n) (hc1 (n + 1)) (by push_cast; linarith) (by push_cast; linarith) (by
      rw [hc0, hc0]; exact (p2 n).trans (by push_cast; ring))
    refine k3 s ⟨k1, ?_⟩ t ⟨by linarith, ?_⟩ <;> push_cast <;> linarith
  intro s hs t ht h
  rcases le_total s t with k | k
  · exact key s hs t ht k (by rwa [abs_of_nonpos (by linarith), neg_sub] at h)
  · rw [dist_comm, abs_sub_comm]; exact key t ht s hs k (by rwa [abs_of_nonneg (by linarith)] at h)

/-- A closed manifold of dimension one is a circle of some length `L`, with the curve `c` around it. -/
theorem exists_circle [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    (hS : ShortestPaths X) (hX : LocallyExtendable X) : ∃ L > 0, ∃ c : ℝ → X, (∀ x, ∃ s, 0 ≤ s ∧ c s = x) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → (∃ k : ℤ, dist (c s) (c t) = |t - s + k * L|) ∧
        ∀ k : ℤ, dist (c s) (c t) ≤ |t - s + k * L| := by
  obtain ⟨r, hr, e, he, hE⟩ := hX.exists_extends hS
  obtain ⟨η, hη, hηm⟩ := exists_between (lt_min hr he)
  have hηr := hηm.trans_le (min_le_left _ _)
  have hηe := hηm.trans_le (min_le_right _ _)
  have hT := twoSided hS hE hηr hηe
  obtain ⟨c, hc⟩ := exists_straight hS hE hη hηr hηe
  set δ := η / 2 with hδdef
  have hδ : 0 < δ := half_pos hη
  have hδη : 2 * δ ≤ η := by linarith
  have hδr : δ < r := by linarith
  have hδe : δ < e := by linarith
  have hper : ∀ {s t}, δ ≤ s → s < t → c s = c t → ∀ u, 0 ≤ u → c (u + (t - s)) = c u := fun hs hst h =>
    Straight.period hT hE hδ hδη hδr hδe hc hs hst h
  have hball : ∀ s, δ ≤ s → ∀ x ∈ ball (c s) δ, ∃ u ∈ Ioo (-δ) δ, c (s + u) = x := fun s hs x hx => by
    have k := ball_subset_image hS (σ := fun u => c (s + u)) hδ fun a ha b hb => by
      have e : s + a - (s + b) = a - b := add_sub_add_left_eq_sub _ _ _
      rw [hc _ (by simp only [mem_Ici]; linarith [ha.1]) _ (by simp only [mem_Ici]; linarith [hb.1]), e]
      rw [e, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    simp only [add_zero] at k
    exact k hx
  -- the curve returns
  let P : Set ℝ := {T | 0 < T ∧ ∀ u, 0 ≤ u → c (u + T) = c u}
  have hPne : P.Nonempty := by
    obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_univ.tendsto_subseq (x := fun n : ℕ => c ((n + 1 : ℕ) * (2 * η)))
      fun _ => mem_univ _
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hx.eventually (ball_mem_nhds x (half_pos hδ)))
    have k1 := hn₀ n₀ le_rfl
    have k2 := hn₀ (n₀ + 1) (by omega)
    have k3 : φ n₀ + 1 ≤ φ (n₀ + 1) := hφ (Nat.lt_succ_self _)
    simp only [Function.comp_apply] at k1 k2
    set s := ((φ n₀ + 1 : ℕ) : ℝ) * (2 * η) with hs
    set t := ((φ (n₀ + 1) + 1 : ℕ) : ℝ) * (2 * η) with ht
    have k4 : s + 2 * η ≤ t := by
      have : ((φ n₀ + 1 : ℕ) : ℝ) + 1 ≤ ((φ (n₀ + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ k3
      rw [hs, ht]; nlinarith
    have k5 : 2 * η ≤ s := by
      have : (1 : ℝ) ≤ ((φ n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
      rw [hs]; nlinarith
    obtain ⟨u, hu, hu'⟩ := hball s (by linarith) (c t) (by
      have := dist_triangle_right (c t) (c s) x
      rw [mem_ball]; linarith)
    exact ⟨t - (s + u), by linarith [hu.2], hper (by linarith [hu.1]) (by linarith [hu.2]) hu'⟩
  have hPη : ∀ T ∈ P, η < T := fun T hT => by
    by_contra k
    have k1 := hT.2 0 le_rfl
    have k2 := hc (0 + T) (by simp only [mem_Ici]; linarith [hT.1]) 0 (by simp)
      (by rw [zero_add, sub_zero, abs_of_pos hT.1]; linarith)
    rw [k1, dist_self, zero_add, sub_zero, abs_of_pos hT.1] at k2
    linarith [hT.1]
  have hPsub : ∀ T ∈ P, ∀ T' ∈ P, T' < T → T - T' ∈ P := fun T hT T' hT' h => ⟨by linarith, fun u hu => by
    rw [← hT'.2 (u + (T - T')) (by linarith), show u + (T - T') + T' = u + T by ring, hT.2 u hu]⟩
  -- the least period
  obtain ⟨L, hL, hLmin⟩ : ∃ L ∈ P, ∀ T ∈ P, L ≤ T := by
    have hbdd : BddBelow P := ⟨0, fun T hT => hT.1.le⟩
    obtain ⟨T, hT, hTlt⟩ := exists_lt_of_csInf_lt hPne (lt_add_of_pos_right (sInf P) hη)
    refine ⟨T, hT, fun T' hT' => ?_⟩
    by_contra k
    have := hPη _ (hPsub T hT T' hT' (not_le.1 k))
    linarith [csInf_le hbdd hT']
  have hL0 := hL.1
  have hLη := hPη L hL
  have hLn : ∀ (n : ℕ) u, 0 ≤ u → c (u + n * L) = c u := fun n u hu => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show u + ((n + 1 : ℕ) : ℝ) * L = u + n * L + L by push_cast; ring, hL.2 _ (by positivity), ih]
  have hdiv : ∀ T ∈ P, ∃ n : ℕ, T = n * L := fun T hT => by
    by_contra hcon
    push Not at hcon
    have k : ∀ n : ℕ, n * L < T := fun n => by
      induction n with
      | zero => simpa using hT.1
      | succ n ih =>
        have k1 : T - n * L ∈ P := ⟨by linarith, fun u hu => by
          rw [← hLn n (u + (T - n * L)) (by linarith), show u + (T - n * L) + n * L = u + T by ring, hT.2 u hu]⟩
        refine lt_of_le_of_ne ?_ (hcon (n + 1)).symm
        have := hLmin _ k1
        push_cast; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (T / L)
    rw [div_lt_iff₀ hL0] at hn
    exact absurd (k n) (not_lt.2 hn.le)
  have heq : ∀ s t, 0 ≤ s → 0 ≤ t → c s = c t → ∃ k : ℤ, t - s = k * L := by
    have key : ∀ s t, 0 ≤ s → s < t → c s = c t → ∃ k : ℤ, t - s = k * L := fun s t hs hst h => by
      have k1 := hper (s := s + L) (t := t + L) (by linarith) (by linarith) (by rw [hL.2 s hs, hL.2 t (by linarith), h])
      rw [add_sub_add_right_eq_sub] at k1
      obtain ⟨n, hn⟩ := hdiv (t - s) ⟨by linarith, k1⟩
      exact ⟨n, by rw [hn]; simp⟩
    intro s t hs ht h
    rcases lt_trichotomy s t with k | rfl | k
    · exact key s t hs k h
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := key t s ht k h.symm
      exact ⟨-n, by push_cast; linarith⟩
  -- the distance along the curve
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (c s) (c t) ≤ t - s := by
    have key : ∀ (n : ℕ) s t, 0 ≤ s → s ≤ t → t - s ≤ n * η → dist (c s) (c t) ≤ t - s := fun n => by
      induction n with
      | zero => intro s t hs hst h; rw [show t = s by simp at h; linarith]; simp
      | succ n ih =>
        intro s t hs hst h
        rcases le_or_gt (t - s) η with k | k
        · rw [hc s hs t (hs.trans hst) (by rwa [abs_of_nonpos (by linarith), neg_sub]), abs_of_nonpos (by linarith)]
          linarith
        · have k1 := ih s (t - η) hs (by linarith) (by push_cast at h; linarith)
          have k2 := hc (t - η) (by simp only [mem_Ici]; linarith) t (hs.trans hst)
            (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη])
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη] at k2
          linarith [dist_triangle (c s) (c (t - η)) (c t)]
    intro s t hs hst
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / η)
    exact key n s t hs hst ((div_lt_iff₀ hη).1 hn).le
  have hlip' : ∀ s t, 0 ≤ s → 0 ≤ t → dist (c s) (c t) ≤ |t - s| := fun s t hs ht => by
    rcases le_total s t with k | k
    · rw [abs_of_nonneg (by linarith)]; exact hlip s t hs k
    · rw [abs_of_nonpos (by linarith), dist_comm, neg_sub]; exact hlip t s ht k
  refine ⟨L, hL0, c, fun x => ?_, fun s t hs ht => ⟨?_, fun k => ?_⟩⟩
  · -- the image is open and closed
    have h1 : c '' Icc 0 L = c '' Ici 0 := by
      refine Subset.antisymm (image_mono fun _ h => h.1) ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht : 0 ≤ t := ht
      set n := ⌊t / L⌋₊
      have k1 : n * L ≤ t := (le_div_iff₀ hL0).1 (Nat.floor_le (div_nonneg ht hL0.le))
      have k2 : t < (n + 1) * L := (div_lt_iff₀ hL0).1 (Nat.lt_floor_add_one _)
      exact ⟨t - n * L, ⟨by linarith, by linarith⟩, by rw [← hLn n _ (by linarith), sub_add_cancel]⟩
    have h2 : ContinuousOn c (Icc 0 L) := LipschitzOnWith.continuousOn (K := 1) (.of_dist_le_mul fun s hs t ht => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]; exact hlip' s t hs.1 ht.1)
    have h3 : c '' Ici 0 = univ := by
      refine IsClopen.eq_univ ⟨h1 ▸ (isCompact_Icc.image_of_continuousOn h2).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
        ⟨c 0, 0, self_mem_Ici, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      have ht : 0 ≤ t := ht
      rw [← hL.2 t ht]
      refine mem_of_superset (ball_mem_nhds _ hδ) fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := hball (t + L) (by linarith) x hx
      exact ⟨_, by simp only [mem_Ici]; linarith [hu.1], rfl⟩
    obtain ⟨s, hs, rfl⟩ : x ∈ c '' Ici 0 := h3 ▸ mem_univ x
    exact ⟨s, hs, rfl⟩
  · -- a shortest path follows the curve
    obtain ⟨g, g0, g1, gd⟩ := hS (c s) (c t)
    set ℓ := dist (c s) (c t)
    have hℓ : 0 ≤ ℓ := dist_nonneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((ℓ + δ) / L)
    rw [div_lt_iff₀ hL0] at hn
    have hs' : c (s + n * L) = c s := hLn n s hs
    obtain ⟨u, hu, hu'⟩ : ∃ u, |u| = ℓ ∧ c (s + n * L + u) = c t := by
      rcases lt_or_ge ℓ δ with k | k
      · obtain ⟨u, hu, hu'⟩ := hball (s + n * L) (by linarith) (c t) (by rw [hs', mem_ball, dist_comm]; exact k)
        refine ⟨u, ?_, hu'⟩
        have k1 := hc (s + n * L) (by simp only [mem_Ici]; linarith) (s + n * L + u)
          (by simp only [mem_Ici]; linarith [hu.1]) (by
            rw [sub_add_cancel_left, abs_neg, abs_le]; constructor <;> linarith [hu.1, hu.2])
        rw [hs', hu', sub_add_cancel_left, abs_neg] at k1
        exact k1.symm
      · have hg : Straight η (Icc 0 ℓ) g := fun a ha b hb _ => by rw [gd a ha b hb, abs_sub_comm]
        rcases Straight.follow hT hE hδ hδη hδr hδe hc hg k (s := s + n * L) (by linarith) (by rw [g0, hs'])
          with ⟨-, k1⟩ | ⟨-, k1⟩
        · exact ⟨ℓ, abs_of_nonneg hℓ, by rw [← k1 ℓ ⟨hℓ, le_rfl⟩, g1]⟩
        · exact ⟨-ℓ, by rw [abs_neg, abs_of_nonneg hℓ], by
            rw [← sub_eq_add_neg, ← k1 (by linarith) ℓ ⟨hℓ, le_rfl⟩, g1]⟩
    obtain ⟨k, hk⟩ := heq _ _ (by linarith [neg_abs_le u]) ht hu'
    exact ⟨-(n + k), by rw [← hu]; congr 1; push_cast; linarith⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ k + n := ⟨k.natAbs, by omega⟩
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
    have k1 := hlip' (s + n * L) (t + m * L) (by positivity) (by positivity)
    have k2 : (m : ℝ) = k + n := by exact_mod_cast hm.symm
    rw [hLn n s hs, hLn m t ht] at k1
    refine k1.trans (le_of_eq ?_)
    rw [k2]; congr 1; ring

/-- Two closed manifolds of dimension one are similar. -/
theorem similar_of_dimension_one {Y : Type} [MetricSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] [CompactSpace X] [ConnectedSpace X] [Nontrivial X] [CompactSpace Y]
    [ConnectedSpace Y] [Nontrivial Y] (hX : ShortestPaths X) (hX' : LocallyExtendable X) (hY : ShortestPaths Y)
    (hY' : LocallyExtendable Y) : Similar X Y := by
  obtain ⟨L, hL, c, h1, h2⟩ := exists_circle hX hX'
  obtain ⟨L', hL', c', h1', h2'⟩ := exists_circle hY hY'
  set a := L' / L with ha
  have ha0 : 0 < a := div_pos hL' hL
  have haL : a * L = L' := div_mul_cancel₀ _ hL.ne'
  have key : ∀ s t, 0 ≤ s → 0 ≤ t → dist (c' (a * s)) (c' (a * t)) = a * dist (c s) (c t) := fun s t hs ht => by
    have e : ∀ k : ℤ, |a * t - a * s + k * L'| = a * |t - s + k * L| := fun k => by
      rw [← abs_of_pos ha0, ← abs_mul, abs_of_pos ha0, ← haL]; congr 1; ring
    obtain ⟨⟨k, hk⟩, h3⟩ := h2 s t hs ht
    obtain ⟨⟨k', hk'⟩, h3'⟩ := h2' (a * s) (a * t) (by positivity) (by positivity)
    refine le_antisymm ?_ ?_
    · rw [hk, ← e]; exact h3' k
    · rw [hk', e]; exact mul_le_mul_of_nonneg_left (h3 k') ha0.le
  choose σ hσ hσ' using h1
  choose σ' hσ0 hσ1 using h1'
  have hd : ∀ x y, dist (c' (a * σ x)) (c' (a * σ y)) = a * dist x y := fun x y => by
    rw [key _ _ (hσ x) (hσ y), hσ', hσ']
  refine ⟨a, ha0, .ofBijective (fun x => c' (a * σ x)) ⟨fun x y h => ?_, fun y => ⟨c (σ' y / a), ?_⟩⟩, hd⟩
  · have := hd x y
    simp only at h
    rw [h, dist_self] at this
    exact dist_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left ha0.ne')
  · have k := key (σ (c (σ' y / a))) (σ' y / a) (hσ _) (div_nonneg (hσ0 y) ha0.le)
    rw [hσ', dist_self, mul_zero, mul_div_cancel₀ _ ha0.ne', hσ1] at k
    exact dist_eq_zero.1 k

end PhysicalMemory
