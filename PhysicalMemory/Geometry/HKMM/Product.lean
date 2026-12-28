module

public import PhysicalMemory.Geometry.HKMM.Manifold
public import PhysicalMemory.Geometry.SimilaritySmooth

/-!
# The theorem on ultrastatic products

The squared interval is d² − Δt². Its smoothness at the diagonal follows
one finite order at a time from the short segment construction. This gives
the full smoothness and time orientation assertion of Lemma regular for the
given isomorphism, including when the spatial manifold is a round sphere.
-/

@[expose] public section

namespace PhysicalMemory

open Manifold Metric Set Filter Topology Module Bundle
open scoped ContDiff

theorem before_diamondBasis (X : Type) [MetricSpace X] :
    HKMM.DiamondBasis (Before (X := X)) where
  nhds _ _ _ h k := h.eventually_right.and k.eventually_left
  basis _ _ h := OrderMap.exists_between h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The local interval hypotheses follow from the Riemannian assumptions. -/
theorem product_intervals : HKMM.HasIntervals (𝓔 E) (Before (X := X)) lorentzForm := by
  rintro ⟨t,q⟩
  let φ := extChartAt 𝓘(ℝ, E) q
  let D (z : E × E) := dist (φ.symm z.1) (φ.symm z.2) ^ 2
  let σ (x y : ℝ × E) := D (x.2,y.2) - (y.1 - x.1) ^ 2
  have hD : ContDiffAt ℝ ∞ D (φ q, φ q) := contDiffAt_infty.mpr fun n => by
    obtain ⟨r,hr,h⟩ := exists_contDiffAt_sq_dist (E := E) q n
    exact (h q (by simpa using hr)).2
  have sm : ContDiffAt ℝ ∞ (Function.uncurry σ) ((t,φ q),(t,φ q)) := by
    let proj (z : (ℝ × E) × (ℝ × E)) := (z.1.2,z.2.2)
    have h1 : ContDiffAt ℝ ∞ (D ∘ proj) ((t,φ q),(t,φ q)) :=
      ContDiffAt.comp (g := D) (f := proj) _ hD (by unfold proj; fun_prop)
    exact h1.sub (show ContDiffAt ℝ ∞ (fun z : (ℝ × E) × (ℝ × E) => (z.2.1 - z.1.1) ^ 2) _ by fun_prop)
  refine ⟨σ, HKMM.WorldFunction.of_limit sm ?_ ?_ ?_ ?_ ?_⟩
  · exact Eventually.of_forall fun x => by simp [σ,D]
  · exact Eventually.of_forall fun z => by
      simp only [σ,D]
      rw [dist_comm, sub_sq_comm]
  · have h0 : speed q (0 : E) = 0 := norm_zero (E := TangentSpace 𝓘(ℝ, E) q)
    refine ⟨(1,0), by simp [lorentzForm,h0], ?_⟩
    rintro ⟨s,v⟩ hne he
    have hn : speed q (-v) = speed q v := norm_neg (show TangentSpace 𝓘(ℝ, E) q from v)
    simp only [lorentzForm, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, zero_add,
      zero_sub, hn] at he
    have hs : s = 0 := by linarith
    have hv : v ≠ 0 := fun h => hne (Prod.ext hs h)
    have hp : 0 < speed q v := norm_pos_iff (E := TangentSpace 𝓘(ℝ, E) q).mpr hv
    simp only [lorentzForm, hs, zero_pow two_ne_zero, sub_zero]
    exact pow_pos hp 2
  · rintro ⟨s,v⟩
    let l (r : ℝ) := φ q + r • v
    let γ := φ.symm ∘ l
    have l0 : l 0 = φ q := by simp [l]
    have hl : HasDerivAt l v 0 := by simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (φ q)
    have e0 : γ 0 = q := by simp only [γ, Function.comp_apply, l0, φ, extChartAt_to_inv]
    have hc : ContinuousAt γ 0 :=
      ContinuousAt.comp (g := φ.symm) (by rw [l0]; exact continuousAt_extChartAt_symm q) hl.continuousAt
    have hd : HasDerivAt (φ ∘ γ) v 0 := hl.congr_of_eventuallyEq (by
      filter_upwards [hl.continuousAt.eventually_mem (by rw [l0]; exact extChartAt_target_mem_nhds q)] with r hr
      exact φ.right_inv hr)
    have h := tendsto_dist_div (E := E) (c := γ) (w := v) (S := univ) (s₀ := 0) hc.continuousWithinAt
      (by rw [e0]; exact hd.hasDerivWithinAt)
    rw [e0, ← compl_eq_univ_sdiff] at h
    refine (((h.mono_left (nhdsGT_le_nhdsNE _)).pow 2).sub_const (s^2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change (dist q (γ r) / |r - 0|) ^ 2 - s ^ 2 =
      (dist (γ r) (φ.symm (φ q)) ^ 2 - (t - (t + r * s)) ^ 2) / r ^ 2
    rw [φ.left_inv (mem_extChartAt_source _), dist_comm, div_pow, sub_zero, sq_abs]
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
    ring
  · refine Eventually.of_forall fun z => ?_
    set a := dist (φ.symm z.1.2) (φ.symm z.2.2)
    change a ^ 2 - (z.2.1 - z.1.1) ^ 2 < 0 ↔ a < z.2.1 - z.1.1 ∨
      dist (φ.symm z.2.2) (φ.symm z.1.2) < z.1.1 - z.2.1
    rw [dist_comm, sub_neg, ← sq_abs (z.2.1 - z.1.1),
      sq_lt_sq₀ (show 0 ≤ a from dist_nonneg) (abs_nonneg _), lt_abs]
    simp only [neg_sub, a]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Y : Type} [MetricSpace Y] [CompactSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E') y)] [IsRiemannianManifold 𝓘(ℝ, E') Y]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : Y => TangentSpace 𝓘(ℝ, E') y)]

theorem hkmm_product (hn : 2 ≤ finrank ℝ E) (he : finrank ℝ E' = finrank ℝ E)
    (f : ℝ × X ≃ ℝ × Y) (h : ∀ p q, Before p q ↔ Before (f p) (f q)) :
    IsConformalIsometry E E' ∞ f ∧ ∀ p v, speed p.2 v.2 < v.1 →
      speed (f p).2 (differential E E' f p v).2 < (differential E E' f p v).1 := by
  obtain ⟨hf,hg,hm⟩ := HKMM.hkmm (product_intervals (E := E)) (product_intervals (E := E'))
    (before_diamondBasis X) (before_diamondBasis Y) (by rw [finrank_prod, finrank_self]; omega)
    (by rw [finrank_prod, finrank_prod, he]) f h
  have hc : IsConformalIsometry E E' ∞ f := ⟨hf,hg,hm⟩
  refine ⟨hc, fun p v hv => ?_⟩
  have ht : HasDerivAt (fun s => (f (s,p.2)).1) (differential E E' f p (1,0)).1 p.1 := by
    let a := extChartAt 𝓘(ℝ,E) p.2 p.2
    have hd : HasDerivAt (fun s => (s,a)) (1,(0 : E)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
    have e := hasFDerivAt_inCharts ((hf p).mdifferentiableAt (by simp))
    have k := hasDerivAt_fst' (e.comp_hasDerivAt (f := fun s => (s,a)) p.1 hd)
    simpa only [Function.comp_def, inCharts, a, extChartAt_to_inv] using k
  have ht' := ht.nonneg_of_monotone (by
    intro s t hst
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    have e := (h (s,p.2) (t,p.2)).mp (by simpa [Before] using hst)
    exact (sub_pos.mp (dist_nonneg.trans_lt e)).le)
  have hpos := pos_of_mul_pos_right (hc.mul_pos_of_timelike (p := p) hv) ht'
  have hs := hc.speed_lt (p := p) (hv.trans_le (le_abs_self _))
  rwa [abs_of_pos hpos] at hs

end PhysicalMemory
