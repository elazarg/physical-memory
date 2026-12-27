module

public import PhysicalMemory.Geometry.Transport

/-!
# The size of a field

The size of the velocity `(a, b)` of a family at an event is `|a| + |b|`. Its supremum over the places does not
depend on the time. So the velocities are bounded, and one that vanishes at one time vanishes everywhere.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
  {q : X}

/-- The size of a vector for a scalar product. -/
noncomputable def size (g : E →L[ℝ] E →L[ℝ] ℝ) (w : ℝ × E) : ℝ := |w.1| + √(g w.2 w.2)

theorem size_smul (g : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (w : ℝ × E) : size g (c • w) = |c| * size g w := by
  unfold size
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, smul_eq_mul, abs_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
  ring

theorem size_le [Nontrivial E] {g : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v ≠ 0, 0 < g v v) {w : ℝ × E}
    {B : ℝ} (h : ∀ v, g v v = 1 → |w.1 - g v w.2| ≤ B) : size g w ≤ B := by
  obtain ⟨e, he⟩ : ∃ e : E, g e e = 1 ∧ g e w.2 = √(g w.2 w.2) := by
    by_cases hw : w.2 = 0
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      obtain ⟨c, -, hc⟩ := exists_unit hpos hv
      exact ⟨_, hc, by rw [hw]; simp⟩
    · have h1 := hpos _ hw
      have h2 := Real.sqrt_pos.2 h1
      have h3 := Real.mul_self_sqrt h1.le
      refine ⟨(√(g w.2 w.2))⁻¹ • w.2, ?_, ?_⟩ <;> simp only [map_smul, smul_apply, smul_eq_mul] <;> field_simp <;>
        nlinarith
  have h1 := h e he.1
  have h2 := h (-e) (by simp [he.1])
  rw [map_neg, neg_apply, sub_neg_eq_add, he.2] at h2
  rw [he.2] at h1
  have h3 := Real.sqrt_nonneg (g w.2 w.2)
  unfold size
  rcases abs_cases w.1 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
  · exact (le_abs_self _).trans h2
  · linarith [neg_abs_le (w.1 - √(g w.2 w.2))]

theorem size_eq_zero {g : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v ≠ 0, 0 < g v v) {w : ℝ × E} (h : size g w = 0) : w = 0 := by
  have h1 := Real.sqrt_nonneg (g w.2 w.2)
  have h2 := abs_nonneg w.1
  unfold size at h
  refine Prod.ext (abs_eq_zero.1 (by linarith)) ?_
  by_contra hw
  have := Real.sqrt_pos.2 (hpos _ hw)
  linarith

section Form

variable {g : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ v w, g v w = g w v) (hpos : ∀ v ≠ 0, 0 < g v v)

include hsymm hpos

theorem sq_apply_le {v : E} (hv : g v v = 1) (w : E) : g v w ^ 2 ≤ g w w := by
  have h1 : 0 ≤ g (w - g v w • v) (w - g v w • v) := by
    by_cases h : w - g v w • v = 0
    · rw [h]; simp
    · exact (hpos _ h).le
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hv, hsymm w v] at h1
  linarith

theorem abs_sub_le_size {v : E} (hv : g v v = 1) (w : ℝ × E) : |w.1 - g v w.2| ≤ size g w :=
  (abs_sub _ _).trans (add_le_add_right (Real.abs_le_sqrt (sq_apply_le hsymm hpos hv w.2)) _)

theorem size_add [Nontrivial E] (w w' : ℝ × E) : size g (w + w') ≤ size g w + size g w' :=
  size_le hpos fun v hv => by
    have h1 := abs_sub_le_size hsymm hpos hv w
    have h2 := abs_sub_le_size hsymm hpos hv w'
    rw [Prod.fst_add, Prod.snd_add, map_add, show w.1 + w'.1 - (g v w.2 + g v w'.2) =
      (w.1 - g v w.2) + (w'.1 - g v w'.2) by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

end Form

/-- The size of a field at an event. -/
noncomputable def sizeAt (C : ∀ q : X, RayChart E q) (K : ℝ × X → ℝ × E) (p : ℝ × X) : ℝ :=
  size ((C p.2).g ((C p.2).coord p.2)) (K p)

variable [IsManifold 𝓘(ℝ, E) 2 X] (C : ∀ q : X, RayChart E q) {K : ℝ × X → ℝ × E}

/-- The size in another chart. -/
theorem sizeAt_eq {x : X} (hx : x ∈ ball q (C q).r) (K : ℝ × X → ℝ × E) (τ : ℝ) :
    sizeAt C K (τ, x) = size ((C q).g ((C q).coord x)) (inChart q K (τ, (C q).coord x)) := by
  simp only [sizeAt, size, inChart, (C q).symm_coord hx, (C q).apply_transition hx (C x)]

variable [FiniteDimensional ℝ E] [Nontrivial E] [CompactSpace X]

/-- A bound at one time holds for some time, the same for all fields. -/
theorem exists_propagate : ∃ ℓ > 0, ∀ K ∈ fields E X, ∀ (B T : ℝ), (∀ x, sizeAt C K (T, x) ≤ B) →
    ∀ s, |s| ≤ ℓ → ∀ x, sizeAt C K (T + s, x) ≤ B := by
  choose r₀ h0 h using fun q => (C q).exists_rayFrom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun q : X => ball q (min (r₀ q) (C q).r))
    (fun q => isOpen_ball) fun q _ => mem_iUnion.2 ⟨q, mem_ball_self (lt_min (h0 q) (C q).r_pos)⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ : ∃ ℓ > 0, ∀ q ∈ t, ℓ < r₀ q := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨q, hq, hq'⟩ := t.exists_min_image r₀ hne
      exact ⟨r₀ q / 2, half_pos (h0 q), fun q' h' => (half_lt_self (h0 q)).trans_le (hq' q' h')⟩
  refine ⟨ℓ, hℓ, fun K hK B T hB s hs x => ?_⟩
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have hx1 : x ∈ ball q (C q).r := ball_subset_ball (min_le_right _ _) hx
  rw [sizeAt_eq C hx1]
  have hpos : ∀ {y : X}, y ∈ ball q (C q).r → ∀ v ≠ 0, 0 < (C q).g ((C q).coord y) v v := fun hy v hv =>
    (C q).form_pos ((C q).near _ hy).2 hv
  have hsymm : ∀ {y : X}, y ∈ ball q (C q).r → ∀ v w, (C q).g ((C q).coord y) v w = (C q).g ((C q).coord y) w v :=
    fun hy => (C q).metric.symm _ ((C q).near _ hy).2
  refine size_le (hpos hx1) fun v hv => ?_
  obtain ⟨k1, k2, k3, k4, -⟩ := h q x (ball_subset_ball (min_le_left _ _) hx) (r₀ q) (h0 q) le_rfl v hv
  set σ := (C q).rayFrom x (r₀ q) v
  have hs' : -s ∈ Ioo (-(r₀ q)) (r₀ q) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    exact ⟨by linarith [hℓ' q hq], by linarith [hℓ' q hq]⟩
  have h00 : (0 : ℝ) ∈ Ioo (-(r₀ q)) (r₀ q) := ⟨by linarith [h0 q], h0 q⟩
  have h5 := (C q).pairing_eq hK k1 k2 h00 hs' (T + s)
  rw [add_zero, add_neg_cancel_right, RayChart.pairing, k3, k4] at h5
  have h6 := k2 _ (Ioo_subset_Icc_self hs')
  rw [h5]
  refine (abs_sub_le_size (hsymm h6) (hpos h6) ((C q).speed_ray k1 k2 hs') _).trans ?_
  rw [← sizeAt_eq C h6]
  exact hB _

theorem sizeAt_le_of_forall (hK : K ∈ fields E X) {B T : ℝ} (hB : ∀ x, sizeAt C K (T, x) ≤ B) (p : ℝ × X) :
    sizeAt C K p ≤ B := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_propagate C
  have key : ∀ n : ℕ, ∀ s, |s| ≤ n * ℓ → ∀ x, sizeAt C K (T + s, x) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro s hs x
      rw [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hs
      rw [hs, add_zero]; exact hB x
    | succ n ih =>
      intro s hs x
      have hn : (0 : ℝ) < n + 1 := by positivity
      have h1 : |s * (n / (n + 1))| ≤ n * ℓ := by
        push_cast at hs
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (n + 1)), mul_div_assoc', div_le_iff₀ hn]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h2 : |s / (n + 1)| ≤ ℓ := by
        push_cast at hs
        rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]; linarith
      have h3 := h K hK B _ (ih _ h1) _ h2 x
      rwa [add_assoc, show s * (n / (n + 1)) + s / (n + 1) = s by field_simp] at h3
  obtain ⟨n, hn⟩ := exists_nat_ge (|p.1 - T| / ℓ)
  have := key n (p.1 - T) (by rwa [div_le_iff₀ hℓ] at hn) p.2
  rwa [add_sub_cancel] at this

include C in
/-- A field that vanishes at one time vanishes. -/
theorem eq_zero_of_time (hK : K ∈ fields E X) {T : ℝ} (h : ∀ x, K (T, x) = 0) : K = 0 := funext fun p => by
  have h1 := sizeAt_le_of_forall C hK (B := 0) (T := T) (fun x => by simp [sizeAt, size, h x]) p
  refine size_eq_zero (fun v hv => (C p.2).form_pos ((C p.2).near _ (C p.2).center_mem).2 hv)
    (le_antisymm h1 ?_)
  exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- The fields are bounded. -/
theorem exists_sizeAt_le (hK : K ∈ fields E X) : ∃ B, ∀ p, sizeAt C K p ≤ B := by
  have h1 : ∀ q : X, ∃ B, ∀ᶠ x in 𝓝 q, sizeAt C K (0, x) ≤ B := fun q => by
    have hq := (C q).center_mem
    have hc : ContinuousAt (fun x => (C q).coord x) q := continuousAt_extChartAt q
    have k1 : ContinuousAt (fun x => inChart q K (0, (C q).coord x)) q :=
      ContinuousAt.comp (g := inChart q K) (f := fun x => ((0 : ℝ), (C q).coord x))
        (contDiffAt_inChart hK (z := ((0 : ℝ), (C q).coord q)) ((C q).coord_target hq)).continuousAt
        (continuousAt_const.prodMk hc)
    have k2 : ContinuousAt (fun x => (C q).g ((C q).coord x)) q :=
      ContinuousAt.comp (g := (C q).g) ((C q).contDiffOn.continuousOn.continuousAt
        (isOpen_ball.mem_nhds ((C q).near _ hq).2)) hc
    have k3 : ContinuousAt (fun x => size ((C q).g ((C q).coord x)) (inChart q K (0, (C q).coord x))) q :=
      k1.fst.abs.add ((k2.clm_apply k1.snd).clm_apply k1.snd).sqrt
    refine ⟨size ((C q).g ((C q).coord q)) (inChart q K (0, (C q).coord q)) + 1, ?_⟩
    filter_upwards [k3.eventually_lt continuousAt_const (lt_add_one _), ball_mem_nhds q (C q).r_pos] with x h2 h3
    rw [sizeAt_eq C h3]; exact h2.le
  choose B hB using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun q => {x | sizeAt C K (0, x) ≤ B q}) fun q _ => hB q
  refine ⟨∑ q ∈ t, |B q|, sizeAt_le_of_forall C hK (T := 0) fun x => ?_⟩
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  exact hx.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |B q|) (fun _ _ => abs_nonneg _) hq))

end PhysicalMemory
