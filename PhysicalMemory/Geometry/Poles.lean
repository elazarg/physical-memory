module

public import PhysicalMemory.Geometry.Meet

/-!
# Two poles

Let `X` be a closed space of constant curvature `k` and dimension at least two. If only one point has two shortest paths
from some point, or if the sums of the distances from two such points have local maxima as in `SumsHaveMaxima`, then `k`
is positive, and there are two points at the distance `π / √k` such that all points are between them. These are the two
alternatives in Section 5 of `notes/CUTPOINTS.md`.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X] {k r e h : ℝ} {n : ℕ}

theorem TwoPaths.symm {x w : X} (h : TwoPaths x w) : TwoPaths w x := by
  obtain ⟨z, z', h1, h2, h3, h4⟩ := h
  refine ⟨z, z', h1, ?_, ?_, ?_⟩
  · rw [dist_comm w, dist_comm w]; linarith
  · rw [dist_comm w z, dist_comm z x, dist_comm w x]; linarith
  · rw [dist_comm w z', dist_comm z' x, dist_comm w x]; linarith

/-- A geodesic is a path of unit speed, so distances are at most the differences of the times. -/
theorem LocalRay.dist_le {G : ℝ → X} {ρ a b : ℝ} (hG : LocalRay G ρ a b) (hρ : 0 < ρ) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) : dist (G s) (G t) ≤ t - s := by
  have key : ∀ i : ℕ, ∀ t ∈ Icc a b, s ≤ t → t - s ≤ i * ρ → dist (G s) (G t) ≤ t - s := fun i => by
    induction i with
    | zero =>
      intro t ht h1 h2
      have : t = s := by simp only [Nat.cast_zero, zero_mul] at h2; linarith
      rw [this, dist_self, sub_self]
    | succ i ih =>
      intro t ht h1 h2
      push_cast at h2
      rcases le_total (t - s) ρ with h3 | h3
      · rw [hG s hs t ht (by rwa [abs_of_nonneg (by linarith)]), abs_of_nonneg (by linarith)]
      · have m : t - ρ ∈ Icc a b := ⟨by linarith [hs.1], by linarith [ht.2]⟩
        have k1 := ih (t - ρ) m (by linarith) (by linarith)
        have k2 := hG (t - ρ) m t ht (by rw [sub_sub_cancel, abs_of_pos hρ])
        rw [sub_sub_cancel, abs_of_pos hρ] at k2
        linarith [dist_triangle (G s) (G (t - ρ)) (G t)]
  obtain ⟨i, hi⟩ := exists_nat_ge ((t - s) / ρ)
  exact key i t ht hst (by rwa [div_le_iff₀ hρ] at hi)

theorem IsRay.reverse {G : ℝ → X} {a : ℝ} (hG : IsRay G 0 a) : IsRay (fun t => G (a - t)) 0 a := fun s hs t ht => by
  rw [hG _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_sub_comm]
  congr 1; ring

/-- The two shortest paths. -/
theorem TwoPaths.exists_rays (hS : ShortestPaths X) {x w : X} (h : TwoPaths x w) : ∃ G G' : ℝ → X,
    IsRay G 0 (dist x w) ∧ IsRay G' 0 (dist x w) ∧ G 0 = x ∧ G' 0 = x ∧ G (dist x w) = w ∧ G' (dist x w) = w ∧
      ∃ c ∈ Icc 0 (dist x w), G c ≠ G' c := by
  obtain ⟨z, z', hne, h1, h2, h3⟩ := h
  have key : ∀ z, dist x z + dist z w = dist x w → ∃ G : ℝ → X, IsRay G 0 (dist x w) ∧ G 0 = x ∧ G (dist x w) = w ∧
      G (dist x z) = z := fun z hz => by
    obtain ⟨σ, σ0, σ1, hσ⟩ := hS x z
    obtain ⟨G, G0, G1, e, hG⟩ := hS.exists_extension hz.symm σ0 σ1 hσ
    exact ⟨G, hG, G0, G1, (e ⟨dist_nonneg, le_rfl⟩).trans σ1⟩
  obtain ⟨G, a1, a2, a3, a4⟩ := key z h2
  obtain ⟨G', b1, b2, b3, b4⟩ := key z' h3
  refine ⟨G, G', a1, b1, a2, b2, a3, b3, dist x z, ⟨dist_nonneg, by linarith [dist_nonneg (x := z) (y := w)]⟩, ?_⟩
  rw [a4, h1, b4]
  exact hne

namespace ConstantSpace

/-- A shortest path is not longer than half of a great circle, and one of this length is not unique. -/
theorem twoPaths_of_long (H : ConstantSpace X k r e n) (hn : 2 ≤ n) (hk : 0 < k) {x w : X}
    (hw : Real.pi ≤ √k * dist x w) : √k * dist x w = Real.pi ∧ TwoPaths x w := by
  have hk0 := Real.sqrt_pos.2 hk
  set T := Real.pi / √k with hT
  have hT' : √k * T = Real.pi := by rw [hT]; field_simp
  have hT0 : 0 < T := div_pos Real.pi_pos hk0
  have hTd : T ≤ dist x w := by rw [hT, div_le_iff₀ hk0]; linarith
  obtain ⟨G, G0, G1, hG⟩ := H.shortest x w
  have hG : IsRay G 0 (dist x w) := hG
  have mz : (0 : ℝ) ∈ Icc 0 (dist x w) := ⟨le_rfl, by linarith⟩
  have mT : T ∈ Icc 0 (dist x w) := ⟨hT0.le, hTd⟩
  -- another geodesic from `x`
  obtain ⟨c, hc, hce, y₁, y₂, -, n₁, -, -, d₁, d₂, -⟩ := H.three x (min e T) (lt_min H.pos hT0)
  have hcT := hce.trans_le (min_le_right e T)
  have mc : c ∈ Icc 0 (dist x w) := ⟨hc.le, by linarith⟩
  obtain ⟨y, hy, hne⟩ : ∃ y, dist x y = c ∧ G c ≠ y := by
    by_cases g : G c = y₁
    · exact ⟨y₂, d₂, fun g' => n₁ (g.symm.trans g')⟩
    · exact ⟨y₁, d₁, g⟩
  obtain ⟨σ, hσ, σ0, σ1⟩ := H.extend x y (dist_pos.1 (by rwa [hy])) (by rw [hy]; exact hce.trans_le (min_le_left e T))
  have he := H.pos
  rw [hy] at hσ σ1
  obtain ⟨h, hs, hh, hle⟩ := H.exists_step hc
  have h0 := hs.pos
  obtain ⟨G', e1, hG'⟩ := H.exists_long hs hh (hσ.mono (by linarith) (by linarith) : IsRay σ 0 c).localRay hle T
  have E0 : G' 0 = x := (e1 ⟨le_rfl, hc.le⟩).trans σ0
  have Ec : G' c = y := (e1 ⟨hc.le, le_rfl⟩).trans σ1
  have hm := H.meet hn hk hT' (by linarith : 0 < 2 * h) (hG.mono le_rfl hTd).localRay hG' (G0.trans E0.symm)
  have a1 : dist x (G T) = T := by rw [← G0, hG 0 mz T mT, sub_zero, abs_of_pos hT0]
  have a2 : dist (G T) w = dist x w - T := by
    have := hG T mT _ ⟨mz.2, le_rfl⟩
    rwa [G1, abs_of_nonneg (by linarith)] at this
  have a3 : dist x (G c) = c := by rw [← G0, hG 0 mz c mc, sub_zero, abs_of_pos hc]
  have a4 : dist (G c) (G T) = T - c := by rw [hG c mc T mT, abs_of_pos (by linarith)]
  have a5 := hG'.dist_le (by linarith) (s := c) (t := T) ⟨hc.le, hcT.le⟩ ⟨hT0.le, le_rfl⟩ hcT.le
  rw [Ec, ← hm] at a5
  have a6 := dist_triangle x y (G T)
  have two : TwoPaths x (G T) := ⟨G c, y, hne, by rw [a3, hy], by rw [a3, a4, a1]; ring, by linarith⟩
  have a7 := two.eq_of_dist H.nonBranching (w' := w) (by linarith)
  rw [a7] at two a1
  exact ⟨by rw [a1, hT'], two⟩

/-- Every shortest path can be extended to a point with two shortest paths. -/
theorem exists_cut (H : ConstantSpace X k r e n) (hn : 2 ≤ n) {x y : X} (hxy : x ≠ y) :
    ∃ w, dist x w = dist x y + dist y w ∧ TwoPaths x w ∧ (0 < k → √k * dist x w ≤ Real.pi) := by
  have := H.compact
  have hc : IsCompact {w | dist x w = dist x y + dist y w} := (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn ⟨y, by simp⟩ (f := dist x) (by fun_prop)
  have hw : dist x w = dist x y + dist y w := hw
  have hd := dist_pos.2 hxy
  have hw0 : 0 < dist x w := by linarith [dist_nonneg (x := y) (y := w)]
  by_cases hk : Short k (dist x w)
  · refine ⟨w, hw, ?_, fun h => (hk.2 h).le⟩
    by_contra hu
    obtain ⟨h, hs, hh, hle⟩ := H.exists_step hw0
    obtain ⟨p, hp, hp'⟩ := H.exists_beyond hs hh hu hle hk
    have k1 := dist_pos.2 hp
    have k2 : dist x p ≤ dist x w := hmax (show dist x p = dist x y + dist y p from
      le_antisymm (dist_triangle _ _ _) (by linarith [dist_triangle y w p]))
    linarith
  · have hk : 0 < k ∧ Real.pi ≤ √k * dist x w := by
      by_contra h
      exact hk ⟨hw0, fun h1 => not_le.1 fun h2 => h ⟨h1, h2⟩⟩
    obtain ⟨k1, k2⟩ := H.twoPaths_of_long hn hk.1 hk.2
    exact ⟨w, hw, k2, fun _ => k1.le⟩

/-- The sum of two distances, in the form that is used below. -/
theorem le_of_max (H : ConstantSpace X k r e n) {w w' p : X} (hp : p ≠ w) (hp' : p ≠ w') (hu : ¬ TwoPaths w p)
    (hu' : ¬ TwoPaths w' p) (hk : 0 < k → √k * dist w p < Real.pi) (hk' : 0 < k → √k * dist w' p < Real.pi)
    (hmax : ∀ᶠ y in 𝓝 p, dist y w + dist y w' ≤ dist p w + dist p w') :
    0 < k ∧ Real.pi ≤ √k * (dist p w + dist p w') := by
  have d1 := dist_pos.2 hp.symm
  have d2 := dist_pos.2 hp'.symm
  obtain ⟨h, hs, hh, hle⟩ := H.exists_step (lt_min d1 d2)
  simp only [le_min_iff] at hle
  have k1 := H.sn_nonpos hs hh hu hu' hle.1 hle.2 ⟨d1, hk⟩ ⟨d2, hk'⟩ (by
    filter_upwards [hmax] with y hy
    rwa [dist_comm w y, dist_comm w' y, dist_comm w p, dist_comm w' p])
  rw [dist_comm p, dist_comm p]
  by_contra h
  exact (sn_pos (k := k) ⟨by linarith, fun h1 => not_le.1 fun h2 => h ⟨h1, h2⟩⟩).not_ge k1

theorem not_twoPaths (H : ConstantSpace X k r e n) {x p w : X} (hp : p ≠ w) (h : dist x w = dist x p + dist p w) :
    ¬ TwoPaths x p := fun h1 => hp (h1.eq_of_dist H.nonBranching h)

/-- The first alternative. -/
theorem exists_poles_of_unique (H : ConstantSpace X k r e n) (hn : 2 ≤ n) {x w : X} (hw : w ≠ x)
    (h : ∀ y, dist x y + dist y w = dist x w) : 0 < k ∧ √k * dist x w = Real.pi := by
  have hd := dist_pos.2 hw.symm
  obtain ⟨G, G0, G1, hG⟩ := H.shortest x w
  have m0 : (0 : ℝ) ∈ Icc 0 (dist x w) := ⟨le_rfl, hd.le⟩
  have m1 : dist x w / 2 ∈ Icc 0 (dist x w) := ⟨by linarith, by linarith⟩
  set p := G (dist x w / 2)
  have d1 : dist x p = dist x w / 2 := by
    have := hG 0 m0 _ m1
    rwa [G0, sub_zero, abs_of_pos (by linarith)] at this
  have d2 : dist p w = dist x w / 2 := by linarith [h p]
  have hL : 0 < k → √k * dist x w ≤ Real.pi := fun hk => by
    rcases le_total (√k * dist x w) Real.pi with h1 | h1
    · exact h1
    · exact (H.twoPaths_of_long hn hk h1).1.le
  have hL' : 0 < k → √k * (dist x w / 2) < Real.pi := fun hk => by linarith [hL hk, Real.pi_pos]
  have n1 : p ≠ w := dist_pos.1 (by linarith)
  have n2 : x ≠ p := dist_pos.1 (by linarith)
  obtain ⟨hk, h2⟩ := H.le_of_max (w := x) (w' := w) n2.symm n1 (H.not_twoPaths n1 (h p).symm)
    (H.not_twoPaths n2.symm (by rw [dist_comm w x, dist_comm w p, dist_comm p x, add_comm]; exact (h p).symm))
    (by rwa [d1]) (by rwa [dist_comm, d2])
    (.of_forall fun y => by rw [dist_comm y x, dist_comm p x, h y, h p])
  rw [dist_comm p x, h p] at h2
  exact ⟨hk, le_antisymm (hL hk) h2⟩

/-- The second alternative, for one shortest path. -/
theorem dist_eq_of_maxima (H : ConstantSpace X k r e n) (hn : 2 ≤ n) {U : Set X} (hU : IsOpen U)
    (hmax : SumsHaveMaxima U) {x₀ w : X} (hx₀ : x₀ ∈ U) (hne : x₀ ≠ w) (hw : TwoPaths x₀ w)
    (hk : 0 < k → √k * dist x₀ w ≤ Real.pi) : 0 < k ∧ √k * dist x₀ w = Real.pi := by
  obtain ⟨G, G', hG, hG', G0, G0', G1, G1', c, hc, hGc⟩ := hw.exists_rays H.shortest
  have ha := dist_pos.2 hne
  set a := dist x₀ w with hadef
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  -- three points on the first path
  obtain ⟨η, hη, hη1⟩ : ∃ η > 0, 4 * η ≤ min ε a := ⟨min ε a / 4, by have := lt_min hε ha; positivity, by linarith⟩
  obtain ⟨b1, b2⟩ := le_min_iff.1 hη1
  have m0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have m1 : η ∈ Icc 0 a := ⟨hη.le, by linarith⟩
  have m2 : 2 * η ∈ Icc 0 a := ⟨by linarith, by linarith⟩
  have ma : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  set x₁ := G η with hx₁
  set x₂ := G (2 * η)
  have d01 : dist x₀ x₁ = η := by rw [← G0, hG 0 m0 η m1, sub_zero, abs_of_pos hη]
  have d02 : dist x₀ x₂ = 2 * η := by rw [← G0, hG 0 m0 _ m2, sub_zero, abs_of_pos (by linarith)]
  have d12 : dist x₁ x₂ = η := by rw [hG η m1 _ m2, abs_of_pos (by linarith)]; ring
  have d1w : dist x₁ w = a - η := by
    have := hG η m1 a ma
    rwa [G1, abs_of_pos (by linarith)] at this
  have n01 : x₀ ≠ x₁ := dist_pos.1 (by rwa [d01])
  have n12 : x₁ ≠ x₂ := dist_pos.1 (by rwa [d12])
  have n1w : x₁ ≠ w := dist_pos.1 (by rw [d1w]; linarith)
  obtain ⟨w', e1, tw, hk'⟩ := H.exists_cut hn n12.symm
  have n1w' : x₁ ≠ w' := fun e => H.not_twoPaths n01.symm (x := x₂)
    (by rw [dist_comm x₂ x₀, dist_comm x₂ x₁, dist_comm x₁ x₀, d01, d02, d12]; ring) (e ▸ tw)
  have b' := dist_pos.2 n1w'
  obtain ⟨hk0, hle⟩ := H.le_of_max n1w n1w'
    (H.not_twoPaths n01.symm (by rw [dist_comm w, dist_comm w, dist_comm x₁ x₀, ← hadef, d1w, d01]; ring))
    (H.not_twoPaths n12 (by rw [dist_comm w', dist_comm w', e1, dist_comm x₂ x₁]; ring))
    (fun h1 => (mul_lt_mul_of_pos_left (by rw [dist_comm, d1w]; linarith) (Real.sqrt_pos.2 h1)).trans_le (hk h1))
    (fun h1 => (mul_lt_mul_of_pos_left (by rw [e1, dist_comm w', dist_comm x₂ x₁, d12]; linarith)
      (Real.sqrt_pos.2 h1)).trans_le (hk' h1))
    (hmax x₀ hx₀ x₁ (hball (by rw [mem_ball, dist_comm, d01]; linarith)) x₂
      (hball (by rw [mem_ball, dist_comm, d02]; linarith)) w w' n01 n12 n1w n1w' (by rw [d01, d02, d12]; ring)
      (by rw [d01, d1w]; ring) e1 hw tw)
  refine ⟨hk0, (hk hk0).antisymm ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  have hk1 := Real.sqrt_pos.2 hk0
  set T := Real.pi / √k with hT
  have hT' : √k * T = Real.pi := by rw [hT]; field_simp
  have haT : a < T := by rw [hT, lt_div_iff₀ hk1]; linarith
  have hle : T ≤ a - η + dist x₁ w' := by rw [hT, div_le_iff₀ hk1, ← d1w]; linarith
  -- the path from `x₂` to `w'` goes through `x₀`
  have d0w' : dist x₀ w' = dist x₁ w' - η := by
    have := H.nonBranching x₂ x₁ x₀ w' n12.symm
      (by rw [dist_comm x₂, dist_comm x₂, dist_comm x₁ x₀, d01, d02, d12]; ring) e1
    rw [dist_comm x₁ x₀, d01, abs_of_nonpos (by linarith)] at this
    linarith
  obtain ⟨R, R0, R1, hR⟩ := H.shortest x₀ w'
  set b := T - a with hb
  have hb0 : 0 < b := sub_pos.2 haT
  have mb : b ∈ Icc 0 (dist x₀ w') := ⟨hb0.le, by linarith⟩
  set q := R b
  have d0q : dist x₀ q = b := by
    rw [← R0, hR 0 ⟨le_rfl, dist_nonneg⟩ b mb, sub_zero, abs_of_pos hb0]
  have dqw : dist q w' = dist x₀ w' - b := by
    have := hR b mb _ ⟨dist_nonneg, le_rfl⟩
    rwa [R1, abs_of_nonneg (by linarith [mb.2])] at this
  have d1q : dist x₁ q = dist x₁ x₀ + dist x₀ q := by
    refine le_antisymm (dist_triangle _ _ _) ?_
    rw [dist_comm x₁ x₀, d01, d0q]
    linarith [dist_triangle x₁ q w']
  obtain ⟨h, hs, hh, hh'⟩ := H.exists_step (lt_min hη hb0)
  obtain ⟨c1, c2⟩ := le_min_iff.1 hh'
  have h0 := hs.pos
  -- both paths from `w`, extended beyond `x₀`
  obtain ⟨Γ, e2, hΓ⟩ := H.exists_long hs hh hG.reverse.localRay (by linarith) T
  obtain ⟨Γ', e2', hΓ'⟩ := H.exists_long hs hh hG'.reverse.localRay (by linarith) T
  have f : ∀ t ∈ Icc 0 a, Γ (a - t) = G t ∧ Γ' (a - t) = G' t := fun t ht => by
    have m : a - t ∈ Icc 0 a := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have k1 := e2 m
    have k2 := e2' m
    simp only [sub_sub_cancel] at k1 k2
    exact ⟨k1, k2⟩
  have Ea : Γ a = x₀ ∧ Γ' a = x₀ := by have := f 0 m0; rwa [sub_zero, G0, G0'] at this
  have Ew : Γ 0 = w ∧ Γ' 0 = w := by have := f a ma; rwa [sub_self, G1, G1'] at this
  have hm := H.meet hn hk0 hT' (by linarith : 0 < 2 * h) hΓ hΓ' (Ew.1.trans Ew.2.symm)
  have hq : Γ T = q := by
    obtain ⟨σ, σ0, σ1, e3, hσ⟩ := H.shortest.exists_extension d1q (σ₁ := fun t => G (η - t))
      (by simp only [sub_zero, hx₁]) (by simp only [dist_comm x₁ x₀, d01, sub_self, G0]) (by
        rw [dist_comm x₁ x₀, d01]
        exact IsRay.reverse (hG.mono le_rfl m1.2))
    have hσ : IsRay σ 0 (dist x₁ q) := hσ
    rw [d1q, dist_comm x₁ x₀, d01, d0q] at hσ σ1
    rw [dist_comm x₁ x₀, d01] at e3
    have k1 : LocalRay (fun t => Γ (a - η + t)) (2 * h) 0 (η + b) := fun s hs t ht hst => by
      have k2 : |a - η + t - (a - η + s)| = |t - s| := by congr 1; ring
      rw [hΓ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by rwa [k2]), k2]
    have k2 := k1.eqOn_of_eq H.law hs (by linarith) hσ.localRay (by simp only [add_zero, σ0]; exact (f η m1).1) (by
      rw [e3 ⟨h0.le, by linarith⟩]
      have := (f (η - h) ⟨by linarith, by linarith⟩).1
      rwa [show a - (η - h) = a - η + h by ring] at this) (show η + b ∈ Icc 0 (η + b) from ⟨by linarith, le_rfl⟩)
    simp only [σ1] at k2
    rwa [show a - η + (η + b) = T by rw [hb]; ring] at k2
  -- the points a little beyond `x₀`
  have maT : a ∈ Icc 0 T := ⟨ha.le, haT.le⟩
  have mh : a + h ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have mT : T ∈ Icc 0 T := ⟨by linarith, le_rfl⟩
  have beyond : ∀ Γ : ℝ → X, LocalRay Γ (2 * h) 0 T → Γ a = x₀ → Γ T = q →
      dist q (Γ (a + h)) = b - h ∧ dist (Γ (a + h)) x₀ = h := fun Γ hΓ k1 k2 => by
    have k3 := hΓ.dist_le (by linarith) maT mh (by linarith)
    have k4 := hΓ.dist_le (by linarith) mh mT mh.2
    have k5 := dist_triangle x₀ (Γ (a + h)) q
    rw [k1] at k3
    rw [k2] at k4
    rw [dist_comm q, dist_comm _ x₀]
    constructor <;> linarith
  obtain ⟨u1, u2⟩ := beyond Γ hΓ Ea.1 hq
  obtain ⟨u1', u2'⟩ := beyond Γ' hΓ' Ea.2 (hm.symm.trans hq)
  by_cases hu : Γ (a + h) = Γ' (a + h)
  · -- the two paths are equal
    have shift : ∀ Γ : ℝ → X, LocalRay Γ (2 * h) 0 T → IsRay (fun t => Γ (a + t)) (-h) h := fun Γ hΓ s hs t ht => by
      have k2 : |a + t - (a + s)| = |t - s| := by congr 1; ring
      rw [hΓ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (by rw [k2]; exact abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩), k2]
    have k1 := (shift Γ hΓ).eqOn_of_eq H.nonBranching (shift Γ' hΓ') (by simp only [add_zero, Ea.1, Ea.2])
      (t := h) ⟨by linarith, le_rfl⟩ h0.ne' hu (show -h ∈ Icc (-h) h from ⟨le_rfl, by linarith⟩)
    simp only [← sub_eq_add_neg] at k1
    obtain ⟨k2, k3⟩ := f h ⟨h0.le, by linarith⟩
    exact hGc (hG.localRay.eqOn_of_eq H.law hs (by linarith) hG'.localRay (G0.trans G0'.symm)
      (k2.symm.trans (k1.trans k3)) hc)
  · refine H.not_twoPaths n01 (x := q) (by rw [dist_comm q, dist_comm q, d1q, dist_comm x₁ x₀]; ring)
      ⟨_, _, hu, u1.trans u1'.symm, ?_, ?_⟩
    · rw [u1, u2, dist_comm, d0q]; ring
    · rw [u1', u2', dist_comm, d0q]; ring

/-- Both alternatives together. -/
theorem exists_poles (H : ConstantSpace X k r e n) (hn : 2 ≤ n) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (h : (∃ x ∈ U, ∃ w ≠ x, ∀ y, dist x y + dist y w = dist x w) ∨ SumsHaveMaxima U) :
    0 < k ∧ ∃ x w : X, √k * dist x w = Real.pi ∧ ∀ y, dist x y + dist y w = dist x w := by
  rcases h with ⟨x, -, w, hw, h⟩ | hmax
  · obtain ⟨h1, h2⟩ := H.exists_poles_of_unique hn hw h
    exact ⟨h1, x, w, h2, h⟩
  obtain ⟨x, hx⟩ := hne
  have cut : ∀ y, x ≠ y → ∃ w, dist x w = dist x y + dist y w ∧ 0 < k ∧ √k * dist x w = Real.pi := fun y hxy => by
    obtain ⟨w, h1, h2, h3⟩ := H.exists_cut hn hxy
    have h4 : x ≠ w := dist_pos.1 (by linarith [dist_pos.2 hxy, dist_nonneg (x := y) (y := w)])
    exact ⟨w, h1, H.dist_eq_of_maxima hn hU hmax hx h4 h2 h3⟩
  obtain ⟨c, hc, -, y₁, -, -, -, -, -, d₁, -⟩ := H.three x 1 one_pos
  obtain ⟨w, -, hk, hw⟩ := cut y₁ (dist_pos.1 (by rwa [d₁]))
  refine ⟨hk, x, w, hw, fun y => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [dist_self, zero_add]
  obtain ⟨w', h1, -, hw'⟩ := cut y hxy
  have hd : dist x w' = dist x w := mul_left_cancel₀ (Real.sqrt_pos.2 hk).ne' (hw'.trans hw.symm)
  obtain ⟨G, G0, G1, hG⟩ := H.shortest x w
  obtain ⟨G', G0', G1', hG'⟩ := H.shortest x w'
  have hG : IsRay G 0 (dist x w) := hG
  have hG' : IsRay G' 0 (dist x w') := hG'
  rw [hd] at hG' G1'
  have := H.meet hn hk hw one_pos hG.localRay hG'.localRay (G0.trans G0'.symm)
  rw [G1, G1'] at this
  rw [this]; exact h1.symm

end ConstantSpace

end PhysicalMemory
