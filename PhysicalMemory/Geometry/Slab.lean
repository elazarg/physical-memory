module

public import PhysicalMemory.Geometry.ProbeLine

/-!
# The slab between the lower and the upper samples

The finite set `Z` of samples in Section 8 of the geometry paper, and the set of events between them. Here this set is
the product of a short interval of time and a ball, which takes the place of Lemma 8.5. The set of the events that are
spacelike separated from an event `z` need not be connected for the proof. It is enough that such an event is joined
to `z` by a connected set of events that are spacelike separated from `z`, except for `z` itself.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {W : Type} [MetricSpace W] {S Z D V : Set (ℝ × W)} {x₀ : W} {h : ℝ} {z w : ℝ × W}

/-- The events of the slab. -/
def core (x₀ : W) (h : ℝ) : Set (ℝ × W) := Ioo (-h) h ×ˢ ball x₀ (1000 * h)

/-- The samples in `Z` are before or after the slab, and every event of the slab is between two of them. -/
structure Slab (S Z : Set (ℝ × W)) (x₀ : W) (h : ℝ) : Prop where
  pos : 0 < h
  subset : Z ⊆ S
  finite : Z.Finite
  place : ∀ w ∈ Z, w.2 ∈ ball x₀ (1000 * h)
  time : ∀ w ∈ Z, 2 * h < |w.1| ∧ |w.1| < 4 * h
  cover : ∀ p ∈ core x₀ h, (∃ a ∈ Z, Before a p) ∧ ∃ b ∈ Z, Before p b
  far : ∃ x₁, dist x₀ x₁ = 500 * h

theorem isOpen_core : IsOpen (core x₀ h) := isOpen_Ioo.prod isOpen_ball

theorem isPreconnected_ball' (hW : ShortestPaths W) (x₀ : W) (δ : ℝ) : IsPreconnected (ball x₀ δ) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [ball_eq_empty.2 hδ]; exact isPreconnected_empty
  refine isPreconnected_of_forall x₀ fun y hy => ⟨closedBall x₀ (dist y x₀), closedBall_subset_ball hy,
    mem_closedBall_self dist_nonneg, mem_closedBall.2 le_rfl, isPreconnected_closedBall' hW _ _⟩

theorem exists_slab [CompactSpace W] (hS : Dense S) (hh : 0 < h) (hfar : ∃ x₁, dist x₀ x₁ = 500 * h) :
    ∃ Z, Slab S Z x₀ h := by
  obtain ⟨t, ht, htf, hcov⟩ := finite_approx_of_totallyBounded
    (isCompact_univ.totallyBounded.subset (subset_univ (ball x₀ (1000 * h)))) (h / 2) (by positivity)
  -- samples close to a given time
  have key : ∀ (s : ℝ) (y : W), y ∈ t → ∃ a ∈ S, |a.1 - s| < h / 5 ∧ dist a.2 y < h / 2 ∧ a.2 ∈ ball x₀ (1000 * h) :=
    fun s y hy => by
      obtain ⟨a, ⟨a1, a2⟩, a3⟩ := hS.inter_open_nonempty _ ((isOpen_ball (x := ((s, y) : ℝ × W)) (ε := h / 5)).inter
        (isOpen_ball.preimage continuous_snd)) ⟨(s, y), mem_ball_self (by positivity), ht hy⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at a1
      exact ⟨a, a3, a1.1, a1.2.trans (by linarith), a2⟩
  choose! f f1 f2 f3 f4 using key
  refine ⟨f (-3 * h) '' t ∪ f (3 * h) '' t, hh, ?_, (htf.image _).union (htf.image _), ?_, ?_, fun p hp => ?_, hfar⟩
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact f1 _ _ hy
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact f4 _ _ hy
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have k := abs_lt.1 (f2 (-3 * h) y hy)
      rw [abs_of_neg (by linarith)]; constructor <;> linarith
    · have k := abs_lt.1 (f2 (3 * h) y hy)
      rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hcov hp.2)
    have k0 : dist p.2 y < h / 2 := hpy
    obtain ⟨p1, p2⟩ := hp.1
    refine ⟨⟨_, .inl ⟨y, hy, rfl⟩, ?_⟩, _, .inr ⟨y, hy, rfl⟩, ?_⟩
    · have k1 := abs_lt.1 (f2 (-3 * h) y hy)
      have k2 := f3 (-3 * h) y hy
      have k3 := dist_triangle_right (f (-3 * h) y).2 p.2 y
      simp only [Before]; linarith
    · have k1 := abs_lt.1 (f2 (3 * h) y hy)
      have k2 := f3 (3 * h) y hy
      have k3 := dist_triangle_right p.2 (f (3 * h) y).2 y
      simp only [Before]; linarith

/-- The slab is symmetric. -/
theorem Slab.reverse (G : Slab S Z x₀ h) : Slab (reflect ⁻¹' S) (reflect ⁻¹' Z) x₀ h where
  pos := G.pos
  subset _ hw := G.subset hw
  finite := G.finite.preimage (Magnified.reflectHomeo W).injective.injOn
  place w hw := G.place (reflect w) hw
  time w hw := by have k := G.time (reflect w) hw; simpa only [reflect, abs_neg] using k
  cover p hp := by
    obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := G.cover (reflect p) ⟨⟨neg_lt_neg hp.1.2, by
      have := hp.1.1; change -p.1 < h; linarith⟩, hp.2⟩
    have r : ∀ p : ℝ × W, reflect (reflect p) = p := fun p => Prod.ext (neg_neg _) rfl
    exact ⟨⟨reflect b, by rwa [mem_preimage, r], by rw [← r p]; exact before_reflect.2 b2⟩, reflect a,
      by rwa [mem_preimage, r], by rw [← r p]; exact before_reflect.2 a2⟩
  far := G.far

/-! ### Probes -/

/-- There is a later probe of `z` after every event that is spacelike separated from `z`. -/
theorem exists_laterProbe (hS : Dense S) {B : Set W} (hV : V ∈ 𝓝 z) (hD : D ∈ 𝓝 (z.1 + dist z.2 w.2, w.2))
    (hB : B ∈ 𝓝 w.2) (hzw : Spacelike z w) :
    ∃ y, y.2 ∈ B ∧ Magnified.LaterProbe S D V z y ∧ Before w y := by
  set d := dist z.2 w.2 with hd
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |w.1 - z.1| < d from hzw)
  have hd0 : 0 < d := by linarith
  -- a sample close to `z` and before the event on the light cone
  obtain ⟨p, p1, p2⟩ := exists_before (interior_mem_nhds.2 hV)
  have p3 : Before p (z.1 + d, w.2) := by
    have k : dist p.2 z.2 < z.1 - p.1 := p2
    have := dist_triangle p.2 z.2 w.2
    simp only [Before]; linarith
  obtain ⟨σ, ⟨σ1, σ2⟩, σ3⟩ := hS.inter_open_nonempty _ (isOpen_interior.inter
    (isOpen_before.preimage (by fun_prop : Continuous fun σ : ℝ × W => (σ, (z.1 + d, w.2))))) ⟨p, p1, p3⟩
  have σ2 : Before σ (z.1 + d, w.2) := σ2
  have w1 : Before w (z.1 + d, w.2) := by simp only [Before, dist_self]; linarith
  have c1 : ∀ᶠ y : ℝ × W in 𝓝 (z.1 + d, w.2), D ∈ 𝓝 (z.1 + dist z.2 y.2, y.2) := by
    have k : ContinuousAt (fun y : ℝ × W => (z.1 + dist z.2 y.2, y.2)) (z.1 + d, w.2) := by fun_prop
    exact k.eventually (eventually_mem_nhds_iff.2 hD)
  have c2 : ∀ᶠ y : ℝ × W in 𝓝 (z.1 + d, w.2), y.2 ∈ B := continuousAt_snd.eventually_mem hB
  have k : Tendsto (fun ε : ℝ => ((z.1 + d - ε, w.2) : ℝ × W)) (𝓝[>] 0) (𝓝 (z.1 + d, w.2)) :=
    ((by fun_prop : Continuous fun ε : ℝ => ((z.1 + d - ε, w.2) : ℝ × W)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have c4 : ∀ᶠ y in 𝓝 (z.1 + d, w.2), y ∈ D := hD
  obtain ⟨ε, e1, e2⟩ := ((k.eventually (eventually_eventually_nhds.2 (c1.and (c2.and (c4.and
    (w1.eventually_right.and σ2.eventually_right)))))).and (Ioo_mem_nhdsGT hd0)).exists
  have c3 : Spacelike z (z.1 + d - ε, w.2) := by
    simp only [Spacelike]; rw [← hd, abs_lt]; constructor <;> linarith [e2.1, e2.2]
  obtain ⟨U, hU, hUo, hUm⟩ := _root_.eventually_nhds_iff.1 (e1.and c3.eventually_right)
  obtain ⟨y, y1, y2⟩ := hS.inter_open_nonempty U hUo ⟨_, hUm⟩
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hU y y1
  exact ⟨y, a2, ⟨⟨y2, a3⟩, a6, ⟨σ, ⟨σ3, interior_subset σ1⟩, a5⟩, a1⟩, a4⟩

/-- There is an earlier probe of `z` before every event that is spacelike separated from `z`. -/
theorem exists_earlierProbe (hS : Dense S) {B : Set W} (hV : V ∈ 𝓝 z) (hD : D ∈ 𝓝 (z.1 - dist z.2 w.2, w.2))
    (hB : B ∈ 𝓝 w.2) (hzw : Spacelike z w) :
    ∃ y, y.2 ∈ B ∧ Magnified.EarlierProbe S D V z y ∧ Before y w := by
  have r := fun p : ℝ × W => Magnified.reflect_reflect p
  have c := (Magnified.reflectHomeo W).continuous
  obtain ⟨y, y1, y2, y3⟩ := exists_laterProbe (S := reflect ⁻¹' S) (D := reflect ⁻¹' D) (V := reflect ⁻¹' V)
    (z := reflect z) (w := reflect w) (hS.preimage (Magnified.reflectHomeo W).isOpenMap)
    (c.continuousAt.preimage_mem_nhds (by
      rw [show Magnified.reflectHomeo W (reflect z) = z from r z]; exact hV))
    (c.continuousAt.preimage_mem_nhds (by
      have e : Magnified.reflectHomeo W ((reflect z).1 + dist (reflect z).2 (reflect w).2, (reflect w).2) =
        (z.1 - dist z.2 w.2, w.2) := Prod.ext (by change -(-z.1 + dist z.2 w.2) = _; ring) rfl
      rw [e]; exact hD)) hB (Magnified.spacelike_reflect.2 hzw.symm)
  refine ⟨reflect y, y1, ⟨y2.mem, ?_, ?_, ?_⟩, by rw [← r w]; exact before_reflect.2 y3⟩
  · rw [← r z]; exact Magnified.spacelike_reflect.2 y2.spacelike.symm
  · obtain ⟨σ, s1, s2⟩ := y2.after
    exact ⟨reflect σ, s1, before_reflect.2 s2⟩
  · have k := (Magnified.reflectHomeo W).symm.continuous.continuousAt.preimage_mem_nhds (x := (z.1 - dist z.2 y.2, y.2))
      (t := reflect ⁻¹' D) (by
        have e : (Magnified.reflectHomeo W).symm (z.1 - dist z.2 y.2, y.2) =
          ((reflect z).1 + dist (reflect z).2 y.2, y.2) :=
            Prod.ext (by change -(z.1 - dist z.2 y.2) = -z.1 + dist z.2 y.2; ring) rfl
        rw [e]; exact y2.cone)
    refine Filter.mem_of_superset k fun p hp => ?_
    have : reflect (reflect p) ∈ D := hp
    rwa [r] at this

/-! ### The events that are spacelike separated from `z` -/

/-- An event that is spacelike separated from `z` is joined to `z` by a section over the places. -/
theorem exists_section (hzw : Spacelike z w) : ∃ g : W → ℝ × W, Continuous g ∧ g z.2 = z ∧ g w.2 = w ∧
    ∀ x, (g x).2 = x ∧ (x ≠ z.2 → Spacelike z (g x)) ∧ min z.1 w.1 ≤ (g x).1 ∧ (g x).1 ≤ max z.1 w.1 := by
  set d := dist z.2 w.2 with hd
  have h1 : |w.1 - z.1| < d := hzw
  have hd0 : 0 < d := (abs_nonneg _).trans_lt h1
  let c (x : W) : ℝ := min 1 (dist z.2 x / d)
  have c0 : ∀ x, 0 ≤ c x := fun x => le_min zero_le_one (by positivity)
  have c1 : ∀ x, c x ≤ 1 := fun x => min_le_left _ _
  refine ⟨fun x => (z.1 + (w.1 - z.1) * c x, x), ?_, ?_, ?_, fun x => ⟨rfl, fun hx => ?_, ?_⟩⟩
  · have : Continuous c := continuous_const.min (by fun_prop)
    fun_prop
  · simp [c]
  · simp [c, ← hd, div_self hd0.ne']
  · have k0 : 0 < dist z.2 x := dist_pos.2 hx.symm
    simp only [Spacelike, add_sub_cancel_left, abs_mul, abs_of_nonneg (c0 x)]
    calc _ ≤ |w.1 - z.1| * (dist z.2 x / d) := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
      _ < d * (dist z.2 x / d) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = dist z.2 x := mul_div_cancel₀ _ hd0.ne'
  · simp only
    rcases le_total z.1 w.1 with k | k
    · rw [min_eq_left k, max_eq_right k]
      have := mul_nonneg (sub_nonneg.2 k) (c0 x)
      have := mul_le_mul_of_nonneg_left (c1 x) (sub_nonneg.2 k)
      constructor <;> linarith
    · rw [min_eq_right k, max_eq_left k]
      have := mul_nonneg (sub_nonneg.2 k) (c0 x)
      have := mul_le_mul_of_nonneg_left (c1 x) (sub_nonneg.2 k)
      constructor <;> linarith

/-- A sample in `Z` that is spacelike separated from an event `z` of the slab is strictly related to a sample of the
slab with the same property. -/
theorem Slab.exists_related (G : Slab S Z x₀ h) (hS : Dense S) (hz : z ∈ core x₀ h) (hw : w ∈ Z)
    (hzw : Spacelike z w) : ∃ w' ∈ S ∩ core x₀ h, Spacelike z w' ∧ (Before w' w ∨ Before w w') := by
  obtain ⟨h1, h2⟩ := G.time w hw
  obtain ⟨z1, z2⟩ := hz.1
  obtain ⟨k1, k2⟩ := abs_lt.1 (show |w.1 - z.1| < dist z.2 w.2 from hzw)
  have hh := G.pos
  -- an event at the place of `w`
  have key : ∀ t : ℝ, t ∈ Ioo (-h) h → |t - z.1| < dist z.2 w.2 → (Before (t, w.2) w ∨ Before w (t, w.2)) →
      ∃ w' ∈ S ∩ core x₀ h, Spacelike z w' ∧ (Before w' w ∨ Before w w') := fun t ht h1 h2 => by
    have c1 : ∀ᶠ p : ℝ × W in 𝓝 (t, w.2), p ∈ core x₀ h := isOpen_core.mem_nhds ⟨ht, G.place w hw⟩
    have c2 : ∀ᶠ p : ℝ × W in 𝓝 (t, w.2), Spacelike z p := Spacelike.eventually_right h1
    have c3 : ∀ᶠ p : ℝ × W in 𝓝 (t, w.2), Before p w ∨ Before w p := by
      rcases h2 with h2 | h2
      · exact h2.eventually_left.mono fun _ => .inl
      · exact h2.eventually_right.mono fun _ => .inr
    obtain ⟨U, hU, hUo, hUm⟩ := _root_.eventually_nhds_iff.1 (c1.and (c2.and c3))
    obtain ⟨p, p1, p2⟩ := hS.inter_open_nonempty U hUo ⟨_, hUm⟩
    obtain ⟨a1, a2, a3⟩ := hU p p1
    exact ⟨p, ⟨p2, a1⟩, a2, a3⟩
  rcases le_or_gt 0 w.1 with k | k
  · rw [abs_of_nonneg k] at h1 h2
    refine key ((h + z.1) / 2) ⟨by linarith, by linarith⟩ (abs_lt.2 ⟨by linarith, by linarith⟩) (.inl ?_)
    simp only [Before, dist_self]; linarith
  · rw [abs_of_neg k] at h1 h2
    refine key ((-h + z.1) / 2) ⟨by linarith, by linarith⟩ (abs_lt.2 ⟨by linarith, by linarith⟩) (.inr ?_)
    simp only [Before, dist_self]; linarith

/-- A ball of the slab that is far from two related events `z` and `w`, and two places in it that are far from each
other. -/
theorem Slab.exists_far (G : Slab S Z x₀ h) (hW : ShortestPaths W) (hz : z ∈ core x₀ h) (hw : w ∈ Z)
    (hzw : Before z w ∨ Before w z) : ∃ x' x'' : W, ball x' (20 * h) ⊆ ball x₀ (1000 * h) ∧ dist x' x'' = 12 * h ∧
      ∀ x ∈ ball x' (20 * h), 10 * h < dist z.2 x ∧ 10 * h < dist w.2 x := by
  obtain ⟨x₁, h1⟩ := G.far
  have hh := G.pos
  have h2 := abs_lt.1 (G.time w hw).2
  obtain ⟨z1, z2⟩ := hz.1
  have h3 : dist z.2 w.2 < 5 * h := by
    rcases hzw with k | k
    · have k : dist z.2 w.2 < w.1 - z.1 := k
      linarith
    · have k : dist w.2 z.2 < z.1 - w.1 := k
      rw [dist_comm]; linarith
  -- one of two places
  have key : ∀ x' x : W, ball x' (20 * h) ⊆ ball x₀ (1000 * h) → dist x' x = 500 * h → 250 * h ≤ dist z.2 x' →
      ∃ x' x'' : W, ball x' (20 * h) ⊆ ball x₀ (1000 * h) ∧ dist x' x'' = 12 * h ∧
        ∀ x ∈ ball x' (20 * h), 10 * h < dist z.2 x ∧ 10 * h < dist w.2 x := fun x' x a1 a2 a3 => by
    obtain ⟨γ, γ0, γ1, γd⟩ := hW x' x
    refine ⟨x', γ (12 * h), a1, ?_, fun y hy => ?_⟩
    · have := γd 0 ⟨le_rfl, dist_nonneg⟩ (12 * h) ⟨by linarith, by linarith⟩
      rwa [γ0, sub_zero, abs_of_pos (by linarith)] at this
    · have b1 := dist_triangle z.2 y x'
      have b2 := dist_triangle z.2 w.2 y
      have b3 := mem_ball.1 hy
      constructor <;> linarith
  rcases le_or_gt (250 * h) (dist z.2 x₀) with k | k
  · exact key x₀ x₁ (ball_subset_ball (by linarith)) h1 k
  · refine key x₁ x₀ (ball_subset_ball' (by rw [dist_comm]; linarith)) (by rw [dist_comm]; exact h1) ?_
    have := dist_triangle_left x₀ x₁ z.2
    linarith

/-- Every sample in `Z` is spacelike separated from one of two events of the slab whose places are far from each
other. -/
theorem Slab.spacelike_or (G : Slab S Z x₀ h) {z' : ℝ × W} (hz : z ∈ core x₀ h) (hz' : z' ∈ core x₀ h)
    (hzz : 10 * h < dist z.2 z'.2) (hw : w ∈ Z) : Spacelike z w ∨ Spacelike z' w := by
  have h2 := abs_lt.1 (G.time w hw).2
  have hh := G.pos
  by_contra k
  rw [not_or] at k
  obtain ⟨k1, k2⟩ := k
  simp only [Spacelike, not_lt] at k1 k2
  have a1 : |w.1 - z.1| < 5 * h := abs_lt.2 ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
  have a2 : |w.1 - z'.1| < 5 * h := abs_lt.2 ⟨by linarith [hz'.1.2], by linarith [hz'.1.1]⟩
  have := dist_triangle_right z.2 z'.2 w.2
  linarith

end PhysicalMemory
