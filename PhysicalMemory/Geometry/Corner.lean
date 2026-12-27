module

public import PhysicalMemory.Geometry.Direction

/-!
# Two directions at one point

The main step of Lemma 8.7 of the geometry paper. Finitely many sequences of events converge to one point `P` of the
limit. They are the vertices of three connected graphs. The events of two neighbors in the first graph are strictly
related, and the difference of two neighbors in the second and third graph is almost in the kernel of a direction at
`P`. Then the two directions are proportional. For the proof the differences are divided by the greatest of them.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- A function with equal values at neighbors is constant on a connected graph. -/
theorem eq_of_eqvGen {Z W : Type*} {r : Z → Z → Prop} {g : Z → W} (h : ∀ a b, r a b → g a = g b) {a b : Z}
    (hab : Relation.EqvGen r a b) : g a = g b := by
  induction hab with
  | rel a b k => exact h a b k
  | refl => rfl
  | symm _ _ _ k => exact k.symm
  | trans _ _ _ _ _ k k' => exact k.trans k'

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}
  [FiniteDimensional ℝ F]

theorem Magnified.proportional_of_connected (N : Magnified C A v₀ ρ K) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {P : ℝ × ℝ × F} (hP : P.2.1 ∈ N.dom) {f f' : ℝ × ℝ × F →L[ℝ] ℝ}
    (hf : N.IsDirection P f) (hf' : N.IsDirection P f') {Z : Type*} {S : Finset Z} (hS : S.Nonempty)
    {a : Z → ℕ → ℝ × ℝ × F} (ha : ∀ z ∈ S, Tendsto (a z) l (𝓝 P)) {r r₁ r₂ : Z → Z → Prop}
    (hr : ∀ z ∈ S, ∀ z' ∈ S, r z z' → (∀ᶠ n in (l : Filter ℕ), Before (N.event n (a z n)) (N.event n (a z' n))) ∨
      ∀ᶠ n in (l : Filter ℕ), Before (N.event n (a z' n)) (N.event n (a z n)))
    (hr₁ : ∀ z ∈ S, ∀ z' ∈ S, r₁ z z' → ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), |f (a z n - a z' n)| ≤ ε * ‖a z n - a z' n‖)
    (hr₂ : ∀ z ∈ S, ∀ z' ∈ S, r₂ z z' → ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), |f' (a z n - a z' n)| ≤ ε * ‖a z n - a z' n‖)
    (hr0 : ∀ z ∈ S, ∃ z' ∈ S, r z z')
    (hc : ∀ z ∈ S, ∀ z' ∈ S, Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) z z')
    (hc₁ : ∀ z ∈ S, ∀ z' ∈ S, Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ r₁ a b) z z')
    (hc₂ : ∀ z ∈ S, ∀ z' ∈ S, Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ r₂ a b) z z') :
    ∃ c > (0 : ℝ), f' = c • f := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  -- the pair with the greatest distance
  obtain ⟨p, hp, hmax⟩ : ∃ p ∈ S ×ˢ S, ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ S, ∀ z' ∈ S,
      ‖a z n - a z' n‖ ≤ ‖a p.1 n - a p.2 n‖ := by
    have h1 : ∀ᶠ n in (l : Filter ℕ), ∃ p ∈ (S ×ˢ S : Finset (Z × Z)), ∀ z ∈ S, ∀ z' ∈ S,
        ‖a z n - a z' n‖ ≤ ‖a p.1 n - a p.2 n‖ := .of_forall fun n => by
      obtain ⟨p, hp, h⟩ := (S ×ˢ S).exists_max_image (fun p => ‖a p.1 n - a p.2 n‖) (hS.product hS)
      exact ⟨p, hp, fun z hz z' hz' => h (z, z') (Finset.mk_mem_product hz hz')⟩
    exact (Ultrafilter.eventually_exists_mem_iff (S ×ˢ S).finite_toSet).1 h1
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
  have hpos : ∀ᶠ n in (l : Filter ℕ), 0 < ‖a p.1 n - a p.2 n‖ := by
    obtain ⟨z', hz', h⟩ := hr0 _ hp1
    have key : ∀ᶠ n in (l : Filter ℕ), a p.1 n ≠ a z' n := by
      rcases hr _ hp1 _ hz' h with h | h
      · exact h.mono fun n k e => Before.irrefl _ (e ▸ k)
      · exact h.mono fun n k e => Before.irrefl _ (e ▸ k)
    filter_upwards [key, hmax] with n k1 k2
    exact (norm_pos_iff.2 (sub_ne_zero.2 k1)).trans_le (k2 _ hp1 _ hz')
  let ε (n : ℕ) : ℝ := if 0 < ‖a p.1 n - a p.2 n‖ then ‖a p.1 n - a p.2 n‖ else 1
  have hε : ∀ n, 0 < ε n := fun n => by
    simp only [ε]; split_ifs with h
    · exact h
    · exact one_pos
  have hεe : ∀ᶠ n in (l : Filter ℕ), ε n = ‖a p.1 n - a p.2 n‖ := hpos.mono fun n h => ite_eq_left h
  -- the rescaled limits
  have hlim : ∀ z, ∃ w, z ∈ S → Tendsto (fun n => (ε n)⁻¹ • (a z n - a p.2 n)) l (𝓝 w) := fun z => by
    by_cases hz : z ∈ S
    · obtain ⟨w, -, hw⟩ := exists_tendsto_of_norm_le (l := l) (f := fun n => (ε n)⁻¹ • (a z n - a p.2 n)) (B := 1) (by
        filter_upwards [hmax, hεe] with n k1 k2
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hε n).le, inv_mul_le_one₀ (hε n), k2]
        exact k1 _ hz _ hp2)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun k => absurd k hz⟩
  choose w hw using hlim
  have hdiff : ∀ z ∈ S, ∀ z' ∈ S, Tendsto (fun n => (ε n)⁻¹ • (a z n - a z' n)) l (𝓝 (w z - w z')) :=
    fun z hz z' hz' => ((hw z hz).sub (hw z' hz')).congr fun n => by rw [← smul_sub, sub_sub_sub_cancel_right]
  have hw2 : w p.2 = 0 := tendsto_nhds_unique (hw _ hp2) (by simp)
  have hw1 : ‖w p.1‖ = 1 := by
    refine tendsto_nhds_unique (hw _ hp1).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hεe, hpos] with n k1 k2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hε n).le, k1, inv_mul_cancel₀ k2.ne']
  -- the directions are constant on the rescaled limits
  have hzero : ∀ {g : ℝ × ℝ × F →L[ℝ] ℝ} {r : Z → Z → Prop}, (∀ z ∈ S, ∀ z' ∈ S, r z z' → ∀ ε > 0,
      ∀ᶠ n in (l : Filter ℕ), |g (a z n - a z' n)| ≤ ε * ‖a z n - a z' n‖) →
      (∀ z ∈ S, ∀ z' ∈ S, Relation.EqvGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) z z') →
      ∀ z ∈ S, ∀ z' ∈ S, g (w z - w z') = 0 := fun {g r} h hc z hz z' hz' => by
    rw [map_sub, sub_eq_zero]
    refine eq_of_eqvGen (g := fun z => g (w z)) (fun z z' ⟨hz, hz', k⟩ => ?_) (hc z hz z' hz')
    have k1 : 0 ≤ g (w z - w z') := nonneg_of_rescaled (fun ε hε => (h z hz z' hz' k ε hε).mono fun n k =>
      (abs_le.1 k).1) hε (hdiff z hz z' hz')
    have k2 : 0 ≤ g (w z' - w z) := nonneg_of_rescaled (fun ε hε => (h z hz z' hz' k ε hε).mono fun n k => by
      have := (abs_le.1 k).2
      rw [← neg_sub (a z n), map_neg, norm_neg]; linarith) hε (hdiff z' hz' z hz)
    rw [map_sub] at k1 k2
    linarith
  by_contra hn
  -- the rescaled limits of related events agree
  have h0 : ∀ z ∈ S, ∀ z' ∈ S, (∀ᶠ n in (l : Filter ℕ), Before (N.event n (a z n)) (N.event n (a z' n))) → w z = w z' :=
    fun z hz z' hz' h => by
      by_contra k
      exact hn (hf.proportional hP hf' (sub_ne_zero.2 (Ne.symm k)) (N.cone_nonneg hl (ha z hz) (ha z' hz') hP hε
        (hdiff z' hz' z hz) (h.mono fun n k => k.causal)) (hzero hr₁ hc₁ z' hz' z hz) (hzero hr₂ hc₂ z' hz' z hz))
  have h1 : w p.1 = w p.2 := eq_of_eqvGen (fun z z' ⟨hz, hz', k⟩ => by
    rcases hr z hz z' hz' k with k | k
    · exact h0 z hz z' hz' k
    · exact (h0 z' hz' z hz k).symm) (hc _ hp1 _ hp2)
  rw [h1, hw2, norm_zero] at hw1
  exact zero_ne_one hw1

end PhysicalMemory
