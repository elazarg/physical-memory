module

public import Mathlib.Analysis.ODE.Gronwall
public import PhysicalMemory.Geometry.Web

/-!
# Fields that respect enough functions

The linear counterpart of `contDiffAt_of_clocks`. A field that changes each of `n + 1` functions in general position
at a rate that depends only on the value of the function vanishes close to a point, if these rates vanish there to
first order. The neighborhood does not depend on the field.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

/-- A solution of a linear equation that vanishes at one time. -/
theorem eq_zero_of_deriv_eq_mul {f c : ℝ → ℝ} {u₀ ε M : ℝ} (hd : ∀ u, |u - u₀| < ε → HasDerivAt f (c u * f u) u)
    (hc : ∀ u, |u - u₀| < ε → |c u| ≤ M) (h0 : f u₀ = 0) {u : ℝ} (hu : |u - u₀| < ε) : f u = 0 := by
  -- the times after `u₀`
  have key : ∀ {f c : ℝ → ℝ} {u₀ : ℝ}, (∀ u, |u - u₀| < ε → HasDerivAt f (c u * f u) u) →
      (∀ u, |u - u₀| < ε → |c u| ≤ M) → f u₀ = 0 → ∀ {u : ℝ}, |u - u₀| < ε → u₀ ≤ u → f u = 0 := by
    intro f c u₀ hd hc h0 u hu huu
    have hin : ∀ t ∈ Icc u₀ u, |t - u₀| < ε := fun t ht => by
      rw [abs_of_nonneg (by linarith [ht.1])]
      rw [abs_of_nonneg (by linarith)] at hu
      linarith [ht.2]
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := fun t => c t * f t) (δ := 0) (K := M)
      (ε := 0) (a := u₀) (b := u) (fun t ht => (hd t (hin t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hin t (Ico_subset_Icc_self ht))).hasDerivWithinAt) (by simp [h0])
      (fun t ht => by
        rw [norm_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (hc t (hin t (Ico_subset_Icc_self ht))) (norm_nonneg _))
      u ⟨huu, le_rfl⟩
    rw [gronwallBound_ε0, zero_mul] at h1
    exact norm_le_zero_iff.1 h1
  rcases le_total u₀ u with h | h
  · exact key hd hc h0 hu h
  · have hs : ∀ t, |t - -u₀| < ε → |-t - u₀| < ε := fun t ht => by rwa [← abs_neg, neg_sub, sub_neg_eq_add, add_comm,
      ← sub_neg_eq_add]
    have h1 := key (f := fun t => f (-t)) (c := fun t => -c (-t)) (u₀ := -u₀) (fun t ht => by
        have k := HasDerivAt.scomp (g₁ := f) t (hd _ (hs t ht)) (hasDerivAt_neg t)
        rw [neg_one_smul, ← neg_mul] at k
        exact k)
      (fun t ht => by rw [abs_neg]; exact hc _ (hs t ht)) (by rw [neg_neg]; exact h0)
      (u := -u) (by rwa [← abs_neg, neg_sub, neg_sub_neg, abs_sub_comm, abs_sub_comm]) (neg_le_neg h)
    rwa [neg_neg] at h1

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The argument in coordinates. -/
theorem web_zero_coordinates {n : ℕ} (hn2 : 2 ≤ n) {H : (Fin n → ℝ) → ℝ} {r₀ : Fin n → ℝ} (hH : ContDiffAt ℝ 2 H r₀)
    (hH' : ∀ j, fderiv ℝ H r₀ (Pi.single j 1) ≠ 0) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (k : Fin n → ℝ → ℝ) (l : ℝ → ℝ),
      (∀ r ∈ Metric.ball r₀ ε, (∀ j, DifferentiableAt ℝ (k j) (r j)) ∧ DifferentiableAt ℝ l (H r) ∧
        fderiv ℝ H r (fun j => k j (r j)) = l (H r)) → (∀ j, k j (r₀ j) = 0) → (∀ j, deriv (k j) (r₀ j) = 0) →
      ∀ r ∈ Metric.ball r₀ ε, ∀ j, k j (r j) = 0 := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn2
  let A (r : Fin n → ℝ) (j : Fin n) : ℝ := fderiv ℝ H r (Pi.single j 1)
  let B (r : Fin n → ℝ) (i j : Fin n) : ℝ := fderiv ℝ (fderiv ℝ H) r (Pi.single i 1) (Pi.single j 1)
  have hH1 : ContDiffAt ℝ 1 (fderiv ℝ H) r₀ := hH.fderiv_right (by norm_num)
  have hA : ∀ j, ContinuousAt (fun r => A r j) r₀ := fun j => hH1.continuousAt.clm_apply continuousAt_const
  have hB : ∀ i j, ContinuousAt (fun r => B r i j) r₀ := fun i j =>
    ((ContDiffAt.fderiv_right (m := 0) hH1 (by norm_num)).continuousAt.clm_apply continuousAt_const).clm_apply
      continuousAt_const
  let Q (r : Fin n → ℝ) (i j : Fin n) : ℝ := B r j i / A r j - B r i i / A r i
  have hQ : ∀ i j, ContinuousAt (fun r => Q r i j) r₀ := fun i j =>
    ((hB j i).div (hA j) (hH' j)).sub ((hB i i).div (hA i) (hH' i))
  have h1 : ∀ᶠ r in 𝓝 r₀, ContDiffAt ℝ 2 H r ∧ (∀ j, A r j ≠ 0) ∧
      ∀ i j, |Q r i j| < ∑ i, ∑ j, (|Q r₀ i j| + 1) := by
    refine (hH.eventually (by simp)).and ((eventually_all.2 fun j => (hA j).eventually_ne (hH' j)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    refine (hQ i j).abs.eventually_lt continuousAt_const ?_
    have k1 : |Q r₀ i j| + 1 ≤ ∑ j, (|Q r₀ i j| + 1) :=
      Finset.single_le_sum (f := fun j => |Q r₀ i j| + 1) (fun _ _ => by positivity) (Finset.mem_univ j)
    have k2 : ∑ j, (|Q r₀ i j| + 1) ≤ ∑ i, ∑ j, (|Q r₀ i j| + 1) :=
      Finset.single_le_sum (f := fun i => ∑ j, (|Q r₀ i j| + 1)) (fun _ _ => by positivity) (Finset.mem_univ i)
    linarith
  obtain ⟨ε₀, hε₀, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε₀, hε₀, fun ε hε hεε k l hk hk0 hk0' r hr i => ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  -- the axis
  let ρ (u : ℝ) : Fin n → ℝ := Function.update r₀ i u
  have hρ : ∀ u, |u - r₀ i| < ε → ρ u ∈ Metric.ball r₀ ε := fun u hu => by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro m
    by_cases hm : m = i
    · subst hm; simpa [ρ, Real.dist_eq] using hu
    · simpa [ρ, hm] using hε
  have hρk : ∀ u, (fun m => k m (ρ u m)) = k i u • Pi.single i (1 : ℝ) := fun u => funext fun m => by
    by_cases hm : m = i
    · subst hm; simp [ρ]
    · simp [ρ, hm, hk0]
  have hu : |r i - r₀ i| < ε := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist r r₀ i).trans_lt hr
  refine eq_zero_of_deriv_eq_mul (f := k i) (c := fun u => Q (ρ u) i j) (M := ∑ i, ∑ j, (|Q r₀ i j| + 1))
    (fun u hu => ?_) (fun u hu => ((h2 (lt_of_lt_of_le (hρ u hu) hεε)).2.2 i j).le) (hk0 i) hu
  obtain ⟨c1, c2, -⟩ := h2 (lt_of_lt_of_le (hρ u hu) hεε)
  obtain ⟨d1, d2, -⟩ := hk _ (hρ u hu)
  have hii : ρ u i = u := by simp [ρ]
  have hjj : ρ u j = r₀ j := by simp [ρ, hj]
  -- the derivative of the equation
  have e1 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (ρ u)) (ρ u) :=
    ((c1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have e2 : HasFDerivAt (fun r : Fin n → ℝ => fun m => k m (r m))
      (.pi fun m => (deriv (k m) (ρ u m)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) (ρ u) :=
    hasFDerivAt_pi.2 fun m => (d1 m).hasDerivAt.comp_hasFDerivAt (ρ u)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m).hasFDerivAt
  have e3 := e1.clm_apply e2
  have e4 : HasFDerivAt (fun r => l (H r)) (deriv l (H (ρ u)) • fderiv ℝ H (ρ u)) (ρ u) :=
    d2.hasDerivAt.comp_hasFDerivAt (ρ u) (c1.differentiableAt two_ne_zero).hasFDerivAt
  have e5 := e3.unique (e4.congr_of_eventuallyEq (by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hρ u hu)] with r hr using (hk r hr).2.2))
  have e6 : ∀ m, k i u * B (ρ u) m i + deriv (k m) (ρ u m) * A (ρ u) m = deriv l (H (ρ u)) * A (ρ u) m := fun m => by
    have k1 := congrArg (fun T => T (Pi.single m (1 : ℝ))) e5
    have k2 : (fun m' => deriv (k m') (ρ u m') * (Pi.single m (1 : ℝ) : Fin n → ℝ) m') =
        deriv (k m) (ρ u m) • Pi.single m (1 : ℝ) := funext fun m' => by
      by_cases hm : m' = m
      · subst hm; simp
      · simp [hm]
    have k3 : (ContinuousLinearMap.pi fun m => (deriv (k m) (ρ u m)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) m) (Pi.single m (1 : ℝ)) =
        deriv (k m) (ρ u m) • Pi.single m (1 : ℝ) := k2
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, k3, hρk, map_smul,
      smul_apply, smul_eq_mul] at k1
    simp only [A, B]
    linarith
  have e7 := e6 i
  have e8 := e6 j
  rw [hii] at e7
  rw [hjj, hk0' j, zero_mul, add_zero] at e8
  have a1 : A (ρ u) i ≠ 0 := c2 i
  have a2 : A (ρ u) j ≠ 0 := c2 j
  have e9 : deriv (k i) u = Q (ρ u) i j * k i u := by
    simp only [Q]
    field_simp
    linear_combination (A (ρ u) j) * e7 - (A (ρ u) i) * e8
  have e10 := (d1 i).hasDerivAt
  rw [hii] at e10
  rwa [← e9]

theorem web_zero {n : ℕ} (hn2 : 2 ≤ n) (hn : finrank ℝ W = n) {U : Fin (n + 1) → W → ℝ} {z₀ : W}
    (hU : ∀ i, ContDiffAt ℝ 2 (U i) z₀)
    (hli : ∀ s : Finset (Fin (n + 1)), s.card ≤ n → LinearIndepOn ℝ (fun i => fderiv ℝ (U i) z₀) (s : Set _))
    {O₀ : Set W} (hO₀ : O₀ ∈ 𝓝 z₀) {J : Fin (n + 1) → Set ℝ} (hJ : ∀ i, J i ∈ 𝓝 (U i z₀)) :
    ∃ O ∈ 𝓝 z₀, ∀ (K : W → W) (k : Fin (n + 1) → ℝ → ℝ), (∀ i, ∀ u ∈ J i, DifferentiableAt ℝ (k i) u) →
      (∀ i, k i (U i z₀) = 0) → (∀ i, deriv (k i) (U i z₀) = 0) →
      (∀ i, ∀ z ∈ O₀, fderiv ℝ (U i) z (K z) = k i (U i z)) → ∀ z ∈ O, K z = 0 := by
  obtain ⟨e, hz, he, he1, he2, hH, hH'⟩ := exists_coordinates hn hU hli
  obtain ⟨ε₀, hε₀, h1⟩ := web_zero_coordinates hn2 hH hH'
  have hs0 : e.symm (e z₀) = z₀ := e.left_inv hz
  have ht : Tendsto e.symm (𝓝 (e z₀)) (𝓝 z₀) := by
    have := he2.continuousAt.tendsto; rwa [hs0] at this
  have h2 : ∀ᶠ r in 𝓝 (e z₀), r ∈ e.target ∧ e.symm r ∈ O₀ ∧ ContDiffAt ℝ 2 e.symm r ∧
      (∀ i, ContDiffAt ℝ 2 (U i) (e.symm r)) ∧ ∀ i, U i (e.symm r) ∈ J i := by
    refine (e.open_target.eventually_mem (e.map_source hz)).and ((ht.eventually_mem hO₀).and
      ((he2.eventually (by simp)).and ((ht.eventually (eventually_all.2 fun i => (hU i).eventually (by simp))).and
        (eventually_all.2 fun i => ?_))))
    exact ((hU i).continuousAt.tendsto.comp ht).eventually_mem (hJ i)
  obtain ⟨ε₁, hε₁, h3⟩ := Metric.eventually_nhds_iff.1 h2
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e z₀) ε, inter_mem (e.open_source.mem_nhds hz)
    (he1.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), fun K k hk hk0 hk0' heq z hz' => ?_⟩
  -- the derivative of the coordinates
  have hz1 : ∀ r ∈ Metric.ball (e z₀) ε,
      HasFDerivAt e (.pi fun j => fderiv ℝ (U (Fin.castSucc j)) (e.symm r)) (e.symm r) :=
    fun r hr => by
      rw [show (e : W → Fin n → ℝ) = fun z j => U j.castSucc z from funext he]
      exact hasFDerivAt_pi.2 fun j =>
        (((h3 (lt_of_lt_of_le hr (min_le_right _ _))).2.2.2.1 _).differentiableAt two_ne_zero).hasFDerivAt
  have hcoord : ∀ r ∈ Metric.ball (e z₀) ε, ∀ j, U (Fin.castSucc j) (e.symm r) = r j := fun r hr j => by
    have := congrFun (he (e.symm r)) j
    rw [e.right_inv (h3 (lt_of_lt_of_le hr (min_le_right _ _))).1] at this
    exact this.symm
  have hK : ∀ r ∈ Metric.ball (e z₀) ε,
      (ContinuousLinearMap.pi fun j => fderiv ℝ (U (Fin.castSucc j)) (e.symm r)) (K (e.symm r)) =
        fun j => k j.castSucc (r j) := fun r hr => funext fun j => by
    have := heq j.castSucc _ (h3 (lt_of_lt_of_le hr (min_le_right _ _))).2.1
    rw [hcoord r hr j] at this
    exact this
  have h4 := h1 ε hε (min_le_left _ _) (fun j => k j.castSucc) (k (Fin.last n)) (fun r hr => ?_)
    (fun j => by have := hk0 j.castSucc; rwa [show U j.castSucc z₀ = e z₀ j by rw [he]] at this)
    (fun j => by have := hk0' j.castSucc; rwa [show U j.castSucc z₀ = e z₀ j by rw [he]] at this)
  · -- the coordinates of the field vanish
    have h5 := h4 _ hz'.2
    have h6 := hK _ hz'.2
    rw [e.left_inv hz'.1, show (fun j => k (Fin.castSucc j) (e z j)) = 0 from funext h5] at h6
    have h7 := hz1 _ hz'.2
    have h8 := ((h3 (lt_of_lt_of_le hz'.2 (min_le_right _ _))).2.2.1.differentiableAt two_ne_zero).hasFDerivAt
    rw [e.left_inv hz'.1] at h7
    have h9 := (HasFDerivAt.comp z h8 h7).unique ((hasFDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [e.open_source.mem_nhds hz'.1] with y hy using e.left_inv hy))
    have h10 := congrArg (fun T => T (K z)) h9
    simp only [ContinuousLinearMap.comp_apply, h6, map_zero] at h10
    exact h10.symm
  · obtain ⟨c1, c2, c3, c4, c5⟩ := h3 (lt_of_lt_of_le hr (min_le_right _ _))
    refine ⟨fun j => hk _ _ (by rw [← hcoord r hr j]; exact c5 _), hk _ _ (c5 _), ?_⟩
    have h5 : HasFDerivAt (U (Fin.last n) ∘ e.symm)
        ((fderiv ℝ (U (Fin.last n)) (e.symm r)).comp (fderiv ℝ e.symm r)) r :=
      HasFDerivAt.comp r ((c4 _).differentiableAt two_ne_zero).hasFDerivAt (c3.differentiableAt two_ne_zero).hasFDerivAt
    have h6 := (HasFDerivAt.comp (e.symm r) (g := e.symm) (by
      rw [e.right_inv c1]; exact (c3.differentiableAt two_ne_zero).hasFDerivAt) (hz1 r hr)).unique
        ((hasFDerivAt_id (e.symm r)).congr_of_eventuallyEq (by
          filter_upwards [e.open_source.mem_nhds (e.map_target c1)] with y hy using e.left_inv hy))
    have h7 := congrArg (fun T => T (K (e.symm r))) h6
    simp only [ContinuousLinearMap.comp_apply, hK r hr] at h7
    rw [h5.fderiv, ContinuousLinearMap.comp_apply, h7]
    exact heq _ _ c2

end PhysicalMemory
