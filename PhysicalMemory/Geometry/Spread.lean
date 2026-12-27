module

public import PhysicalMemory.Geometry.Slab

/-!
# Strict comparisons spread

The second part of Section 9 of the geometry paper, in a simpler form. A map `f` of samples preserves the causal
relations weakly, and over a small open set of places it preserves the strict ones. Then it does so over all places. In
the paper light travels from a region to a distant open set. Here it travels a short way, and the set of places where
the strict relations are preserved is open and closed. So the cut locus does not matter. The extension of `f` to all
events is not needed either.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {X : Type} [MetricSpace X] {M : Type*} [TopologicalSpace M] {𝒞 : CausalOrder M} {f : ℝ × X → M}
  {E V : Set (ℝ × X)} {B N : Set X}

/-- The weak relations between the values that remain in a limit. -/
structure WeakMap (𝒞 : CausalOrder M) (f : ℝ × X → M) (E : Set (ℝ × X)) : Prop where
  le : ∀ p ∈ E, ∀ q ∈ E, Before p q → 𝒞.le (f p) (f q)
  spacelike : ∀ p ∈ E, ∀ q ∈ E, Spacelike p q → ¬ 𝒞.before (f p) (f q)

/-- The strict relations between samples over `N` are preserved. -/
def StrictOver (𝒞 : CausalOrder M) (f : ℝ × X → M) (E : Set (ℝ × X)) (N : Set X) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.2 ∈ N → q.2 ∈ N → Before p q → 𝒞.before (f p) (f q)

theorem StrictOver.mono {N' : Set X} (h : StrictOver 𝒞 f E N) (hN : N' ⊆ N) : StrictOver 𝒞 f E N' :=
  fun p hp q hq h1 h2 => h p hp q hq (hN h1) (hN h2)

theorem eventually_place (hN : IsOpen N) {p : ℝ × X} (hp : p.2 ∈ N) : ∀ᶠ y in 𝓝 p, y.2 ∈ N :=
  continuousAt_snd.eventually_mem (hN.mem_nhds hp)

/-- Spacelike separated samples over `N` have values that are not related. -/
theorem WeakMap.not_le (H : WeakMap 𝒞 f E) (hE : Dense E) (hN : IsOpen N) (h : StrictOver 𝒞 f E N) {p q : ℝ × X}
    (hp : p ∈ E) (hq : q ∈ E) (hpN : p.2 ∈ N) (hs : Spacelike p q) : ¬ 𝒞.le (f p) (f q) := by
  intro k
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := exists_before (p := p) (inter_mem hs.eventually_left (eventually_place hN hpN))
  obtain ⟨U, hU, hUo, hUx⟩ := _root_.eventually_nhds_iff.1 ((Spacelike.eventually_left h1).and
    ((eventually_place hN h2).and h3.eventually_left))
  obtain ⟨p', a1, a2⟩ := hE.inter_open_nonempty U hUo ⟨x, hUx⟩
  obtain ⟨a3, a4, a5⟩ := hU p' a1
  exact H.spacelike p' a2 q hq a3 (𝒞.before_of_before_of_le _ _ _ (h p' a2 p hp a4 hpN a5) k)

/-- The value `D` is on a continuation of a light ray that joins two values in `I`. -/
def Continues (𝒞 : CausalOrder M) (I : Set M) (D : M) : Prop :=
  ∃ A ∈ I, ∃ B ∈ I, A ≠ B ∧ 𝒞.le A B ∧ 𝒞.le B D ∧ ¬ 𝒞.before A D

/-- The continuations of one light ray are related. -/
theorem Continues.le_or_le {I : Set M} (hI : ∀ A ∈ I, ∀ B ∈ I, 𝒞.le A B ∨ 𝒞.le B A)
    (hI' : ∀ A ∈ I, ∀ B ∈ I, ¬ 𝒞.before A B) {D D' : M} (h : Continues 𝒞 I D) (h' : Continues 𝒞 I D') :
    𝒞.le D D' ∨ 𝒞.le D' D := by
  -- the case that the second point for `D` is not later than the one for `D'`
  have key : ∀ {D D' : M}, ∀ A ∈ I, ∀ B ∈ I, A ≠ B → 𝒞.le A B → 𝒞.le B D → ¬ 𝒞.before A D → ∀ A' ∈ I, ∀ B' ∈ I,
      A' ≠ B' → 𝒞.le A' B' → 𝒞.le B' D' → ¬ 𝒞.before A' D' → 𝒞.le B B' → 𝒞.le D D' ∨ 𝒞.le D' D := by
    intro D D' A hA B _ hAB h1 h2 h3 A' hA' B' hB' hAB' h1' h2' h3' hBB
    rcases 𝒞.corner A B D B' h1 hAB h2 h3 hBB (hI' A hA B' hB') with k | k
    · exact .inl (𝒞.trans _ _ _ k h2')
    -- the later one of the two first points
    rcases hI A hA A' hA' with j | j
    · exact 𝒞.corner A' B' D D' h1' hAB' k (fun i => h3 (𝒞.before_of_le_of_before _ _ _ j i)) h2' h3'
    · have hne : A ≠ B' := by
        rintro rfl; exact hAB (𝒞.antisymm _ _ h1 hBB)
      exact 𝒞.corner A B' D D' (𝒞.trans _ _ _ h1 hBB) hne k h3 h2'
        fun i => h3' (𝒞.before_of_le_of_before _ _ _ j i)
  obtain ⟨A, hA, B, hB, h1, h2, h3, h4⟩ := h
  obtain ⟨A', hA', B', hB', h1', h2', h3', h4'⟩ := h'
  rcases hI B hB B' hB' with k | k
  · exact key A hA B hB h1 h2 h3 h4 A' hA' B' hB' h1' h2' h3' h4' k
  · exact (key A' hA' B' hB' h1' h2' h3' h4' A hA B hB h1 h2 h3 h4 k).symm

/-- The values of the samples in an open set close to `N` are not on one light ray. -/
theorem WeakMap.not_ray (H : WeakMap 𝒞 f E) (hE : Dense E) (hS : ShortestPaths X) (hNB : NonBranching X)
    (h3 : ThreePoints X) (hB : ExtendableIn B) (hN : IsOpen N) (hne : N.Nonempty) (hNB' : N ⊆ B)
    (h : StrictOver 𝒞 f E N) (hV : IsOpen V) (hVne : V.Nonempty) (hVB : ∀ e ∈ V, e.2 ∈ B)
    (hI : ∀ a ∈ V ∩ E, ∀ b ∈ V ∩ E, 𝒞.le (f a) (f b) ∨ 𝒞.le (f b) (f a))
    (hI' : ∀ a ∈ V ∩ E, ∀ b ∈ V ∩ E, ¬ 𝒞.before (f a) (f b)) : False := by
  obtain ⟨z₀, hz₀⟩ := hVne
  set I := f '' (V ∩ E)
  have hIt : ∀ a ∈ I, ∀ b ∈ I, 𝒞.le a b ∨ 𝒞.le b a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hI a ha b hb
  have hIn : ∀ a ∈ I, ∀ b ∈ I, ¬ 𝒞.before a b := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hI' a ha b hb
  -- two places whose events on the light cone of `z₀` are spacelike separated
  have hN' : IsOpen (N \ {z₀.2}) := hN.sdiff isClosed_singleton
  have hne' : (N \ {z₀.2}).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rcases eq_or_ne x z₀.2 with rfl | k
    · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hN _ hx
      obtain ⟨ε, hε, hερ, a, b, c, -, -, -, ha, -, -⟩ := h3 z₀.2 ρ hρ
      exact ⟨a, hball (by rw [mem_ball, dist_comm, ha]; exact hερ), fun k => by
        rw [mem_singleton_iff.1 k, dist_self] at ha; exact hε.ne ha⟩
    · exact ⟨x, hx, k⟩
  have k1 := h3.not_line hN' hne' (dist z₀.2)
  push Not at k1
  obtain ⟨x, hx, x', hx', k1⟩ := k1
  let c (x : X) : ℝ × X := (z₀.1 + dist z₀.2 x, x)
  have hc : Spacelike (c x) (c x') := by
    have k2 : |dist z₀.2 x - dist z₀.2 x'| ≤ dist x x' := by
      rw [dist_comm z₀.2, dist_comm z₀.2]; exact abs_dist_sub_le _ _ _
    simp only [Spacelike, c, add_sub_add_left_eq_sub]
    rw [abs_sub_comm]; exact lt_of_le_of_ne k2 k1
  -- close to one of these events no value is on a continuation
  obtain ⟨x₁, hx₁, h4⟩ : ∃ x₁ ∈ N \ {z₀.2}, ∀ᶠ y in 𝓝 (c x₁), y ∈ E → ¬ Continues 𝒞 I (f y) := by
    by_contra hcon
    push Not at hcon
    have a1 := hcon x hx
    have a2 := hcon x' hx'
    obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := mem_nhds_prod_iff.1 (isOpen_spacelike.mem_nhds hc)
    obtain ⟨y, ⟨b1, b2⟩, b3, b4⟩ := (a1.and_eventually
      (inter_mem hV₁ (eventually_place hN hx.1))).exists
    obtain ⟨y', ⟨b1', b2'⟩, b3', b4'⟩ := (a2.and_eventually
      (inter_mem hV₂ (eventually_place hN hx'.1))).exists
    have hs : Spacelike y y' := hVV (mk_mem_prod b3 b3')
    rcases b2.le_or_le hIt hIn b2' with k | k
    · exact H.not_le hE hN h b1 b1' b4 hs k
    · exact H.not_le hE hN h b1' b1 b4' hs.symm k
  -- one of two inequalities
  have one : ∀ r ∈ V ∩ E, ∀ r' ∈ V ∩ E, ∀ y ∈ E, ¬ Continues 𝒞 I (f y) → Before r y → Spacelike r' y →
      𝒞.le (f r) (f r') := fun r hr r' hr' y hy hyc c1 c2 => by
    rcases hI r hr r' hr' with k | k
    · exact k
    by_contra k'
    exact hyc ⟨f r', mem_image_of_mem f hr', f r, mem_image_of_mem f hr, fun i => k' (i ▸ 𝒞.refl _), k,
      H.le r hr.2 y hy c1, H.spacelike r' hr'.2 y hy c2⟩
  obtain ⟨ε, hε, hext⟩ := hB
  have hsep := localIn_separates hS hNB h3 hE (z := z₀) (x₁ := x₁) hx₁.2 (by
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    filter_upwards [hN'.mem_nhds hx₁] with x hx
      using hext x (hNB' hx.1) _ (hVB z₀ hz₀) hx.2 δ hδ.1.le hδ.2) h4
  obtain ⟨δ, h1, h2, h5⟩ := (hsep.and ((eventually_box_subset (hV.mem_nhds hz₀)).and self_mem_nhdsWithin)).exists
  obtain ⟨r₁, h6, h7⟩ := h1 z₀ (mem_box (le_of_lt h5))
  rw [nhds_prod_eq, eventually_prod_iff] at h7
  obtain ⟨p, hp, p', hp', h7⟩ := h7
  obtain ⟨U, hU, hUo, hUr⟩ := _root_.eventually_nhds_iff.1 (hp'.and (hV.mem_nhds (h2 h6)))
  obtain ⟨σ, s1, s2⟩ := hE.inter_open_nonempty U hUo ⟨_, hUr⟩
  obtain ⟨s3, s4⟩ := hU σ s1
  -- `f` is constant close to `z₀`
  have hconst : ∀ᶠ r in 𝓝 z₀, r ∈ V ∧ (r ∈ E → f r = f σ) := by
    filter_upwards [hp, hV.mem_nhds hz₀] with r k1 k2
    refine ⟨k2, fun k3 => ?_⟩
    obtain ⟨⟨y, ⟨a1, a2⟩, a3, a4⟩, y', ⟨b1, b2⟩, b3, b4⟩ := h7 k1 s3
    exact 𝒞.antisymm _ _ (one r ⟨k2, k3⟩ σ ⟨s4, s2⟩ y a2 (a1 a2) a3 a4) (one σ ⟨s4, s2⟩ r ⟨k2, k3⟩ y' b2 (b1 b2) b3 b4)
  obtain ⟨U₁, hU₁, hU₁o, hU₁z⟩ := _root_.eventually_nhds_iff.1 hconst
  obtain ⟨z, z1, z2⟩ := hE.inter_open_nonempty _ (hU₁o.inter
    (isOpen_ne_fun continuous_snd (continuous_const (y := x₁)))) ⟨z₀, hU₁z, fun k => hx₁.2 (by simpa using k.symm)⟩
  obtain ⟨z1, z3⟩ := z1
  -- two samples over `N` that are later than some samples close to `z` and spacelike separated from `z`
  have hzw : Spacelike z (z.1, x₁) := by
    simp only [Spacelike, sub_self, abs_zero]; exact dist_pos.2 z3
  obtain ⟨y, y1, y2, -⟩ := exists_laterProbe (V := U₁) (D := univ) hE (hU₁o.mem_nhds z1) univ_mem
    (hN.mem_nhds hx₁.1) hzw
  obtain ⟨τ, ⟨τ1, τ2⟩, τ3⟩ := y2.after
  obtain ⟨y', ⟨c1, c2⟩, c3⟩ := exists_after (p := y) (inter_mem y2.spacelike.eventually_right
    (eventually_place hN y1))
  obtain ⟨U₂, hU₂, hU₂o, hU₂y⟩ := _root_.eventually_nhds_iff.1 ((Spacelike.eventually_right c1).and
    ((eventually_place hN c2).and c3.eventually_right))
  obtain ⟨y'', d1, d2⟩ := hE.inter_open_nonempty U₂ hU₂o ⟨y', hU₂y⟩
  obtain ⟨d3, d4, d5⟩ := hU₂ y'' d1
  refine H.spacelike z z2 y'' d2 d3 ?_
  rw [(hU₁ z z1).2 z2, ← (hU₁ τ τ2).2 τ1]
  exact 𝒞.before_of_le_of_before _ _ _ (H.le τ τ1 y y2.mem.1 τ3) (h y y2.mem.1 y'' d2 y1 d4 d5)

/-- The strict relations spread over a set in which shortest paths can be extended. -/
theorem WeakMap.strictOver_of_subset (H : WeakMap 𝒞 f E) (hE : Dense E) (hS : ShortestPaths X) (hNB : NonBranching X)
    (h3 : ThreePoints X) (hBo : IsOpen B) (hB : ExtendableIn B) (hN : IsOpen N) (hne : N.Nonempty) (hNB' : N ⊆ B)
    (h : StrictOver 𝒞 f E N) : StrictOver 𝒞 f E B := by
  intro p hp q hq hpB _ hpq
  by_contra hcon
  have hbt : ∀ {a : ℝ × X}, a ∈ E → Before p a → Before a q → 𝒞.le (f p) (f a) ∧ 𝒞.le (f a) (f q) ∧
      ¬ 𝒞.before (f p) (f a) := fun {a} ha h1 h2 =>
    ⟨H.le p hp a ha h1, H.le a ha q hq h2, fun k => hcon (𝒞.before_of_before_of_le _ _ _ k (H.le a ha q hq h2))⟩
  have hopen : ∀ p : ℝ × X, IsOpen {e : ℝ × X | (Before p e ∧ Before e q) ∧ e.2 ∈ B} := fun p =>
    ((isOpen_before.preimage (by fun_prop : Continuous fun e => (p, e))).inter
      (isOpen_before.preimage (by fun_prop : Continuous fun e => (e, q)))).inter (hBo.preimage continuous_snd)
  have hnon : ∀ p : ℝ × X, p.2 ∈ B → Before p q → {e : ℝ × X | (Before p e ∧ Before e q) ∧ e.2 ∈ B}.Nonempty :=
    fun p hp h => by
      obtain ⟨e, ⟨h1, h2⟩, h3⟩ := exists_after (p := p) (inter_mem h.eventually_left (eventually_place hBo hp))
      exact ⟨e, ⟨h3, h1⟩, h2⟩
  by_cases hc : ∃ a ∈ E, (Before p a ∧ Before a q) ∧ a.2 ∈ B ∧ f a ≠ f p
  · -- the values later than `f a` are on the continuation of the light ray from `f p` to `f a`
    obtain ⟨a, ha, ⟨h1, h2⟩, h4, h5⟩ := hc
    have k := hbt ha h1 h2
    have j : ∀ b ∈ {e : ℝ × X | (Before a e ∧ Before e q) ∧ e.2 ∈ B} ∩ E, 𝒞.le (f a) (f b) ∧
        ¬ 𝒞.before (f p) (f b) := fun b hb =>
      ⟨H.le a ha b hb.2 hb.1.1.1, (hbt hb.2 (h1.trans hb.1.1.1) hb.1.1.2).2.2⟩
    exact H.not_ray hE hS hNB h3 hB hN hne hNB' h (hopen a) (hnon a h4 h2) (fun e he => he.2)
      (fun b hb c hc => 𝒞.corner _ _ _ _ k.1 h5.symm (j b hb).1 (j b hb).2 (j c hc).1 (j c hc).2)
      fun b hb c hc i => (j c hc).2 (𝒞.before_of_le_of_before _ _ _ (𝒞.trans _ _ _ k.1 (j b hb).1) i)
  · push Not at hc
    have j : ∀ b ∈ {e : ℝ × X | (Before p e ∧ Before e q) ∧ e.2 ∈ B} ∩ E, f b = f p := fun b hb =>
      hc b hb.2 hb.1.1 hb.1.2
    exact H.not_ray hE hS hNB h3 hB hN hne hNB' h (hopen p) (hnon p hpB hpq) (fun e he => he.2)
      (fun b hb c hc => .inl (by rw [j b hb, j c hc]; exact 𝒞.refl _))
      fun b hb c hc i => 𝒞.irrefl (f p) (by rwa [j b hb, j c hc] at i)

/-- If the strict relations are preserved over some nonempty open set of places, then they are preserved everywhere. -/
theorem WeakMap.strict [PreconnectedSpace X] (H : WeakMap 𝒞 f E) (hE : Dense E) (hS : ShortestPaths X)
    (hNB : NonBranching X) (h3 : ThreePoints X) (hX : LocallyExtendable X) (hN : IsOpen N) (hne : N.Nonempty)
    (h : StrictOver 𝒞 f E N) : ∀ p ∈ E, ∀ q ∈ E, Before p q → 𝒞.before (f p) (f q) := by
  set G : Set X := {x | ∃ N, IsOpen N ∧ x ∈ N ∧ StrictOver 𝒞 f E N}
  have hG : G = univ := by
    refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun x hx => ?_, isOpen_iff_mem_nhds.2 ?_⟩ ?_
    · obtain ⟨r, hr, hB⟩ := hX.exists_ball x
      obtain ⟨y, hy, N, hN, hyN, hNs⟩ := mem_closure_iff.1 hx _ isOpen_ball (mem_ball_self hr)
      exact ⟨ball x r, isOpen_ball, mem_ball_self hr, H.strictOver_of_subset hE hS hNB h3 isOpen_ball hB
        (hN.inter isOpen_ball) ⟨y, hyN, hy⟩ inter_subset_right (hNs.mono inter_subset_left)⟩
    · rintro x ⟨N, hN, hx, hNs⟩
      exact mem_of_superset (hN.mem_nhds hx) fun y hy => ⟨N, hN, hy, hNs⟩
    · obtain ⟨x, hx⟩ := hne; exact ⟨x, N, hN, hx, h⟩
  intro p hp q hq hpq
  obtain ⟨N, hN, hpN, hNs⟩ : p.2 ∈ G := hG ▸ mem_univ _
  -- a sample close to `p`
  obtain ⟨x, ⟨h1, h2⟩, h4⟩ := exists_after (p := p) (inter_mem hpq.eventually_left (eventually_place hN hpN))
  have h1 : Before x q := h1
  obtain ⟨U, hU, hUo, hUx⟩ := _root_.eventually_nhds_iff.1 (h1.eventually_left.and
    ((eventually_place hN h2).and h4.eventually_right))
  obtain ⟨a, a1, a2⟩ := hE.inter_open_nonempty U hUo ⟨x, hUx⟩
  obtain ⟨a3, a4, a5⟩ := hU a a1
  exact 𝒞.before_of_before_of_le _ _ _ (hNs p hp a a2 hpN a4 a5) (H.le a a2 q hq a3)

end PhysicalMemory
