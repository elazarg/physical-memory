module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A barrier for the first eigenvalue

Shift a self-adjoint family by a small positive multiple of the identity.
The shift is positive definite near zero, since every eigenvalue is bounded
in absolute value by the operator norm. At a first loss of positivity the
null vector would give a nonpositive left derivative. The argument uses
only the values of the varying metric at positive times.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem nonneg_of_unit_nonneg {g : E →L[ℝ] E →L[ℝ] ℝ} {N : E →L[ℝ] E} {ε : ℝ}
    (h : ∀ v ∈ sphere (0 : E) 1, 0 ≤ g (N v) v + ε * g v v) (v : E) :
    0 ≤ g (N v) v + ε * g v v := by
  by_cases hv : v = 0
  · simp [hv]
  have h₀ := norm_pos_iff.mpr hv
  have hs := h (‖v‖⁻¹ • v) (by simp [norm_smul, h₀.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at hs
  have hi : 0 < (‖v‖⁻¹)^2 := by positivity
  apply nonneg_of_mul_nonneg_right _ hi
  linarith only [hs]

/-- A null direction of the positive semidefinite shifted form is an
eigenvector. Along an affine line parallel to it, the quadratic part
vanishes, so the linear part must vanish too. -/
private theorem eigen_of_zero {g : E →L[ℝ] E →L[ℝ] ℝ} {N : E →L[ℝ] E} {ε : ℝ} {w : E}
    (hpos : ∀ v : E, v ≠ 0 → 0 < g v v)
    (hsym : ∀ v w, g (N v) w = g (N w) v) (hgsym : ∀ v w, g v w = g w v)
    (hz : g (N w) w + ε * g w w = 0)
    (hn : ∀ v ∈ sphere (0 : E) 1, 0 ≤ g (N v) v + ε * g v v) :
    N w = (-ε) • w := by
  rw [neg_smul, ← add_eq_zero_iff_eq_neg]
  by_contra hne
  let v := N w + ε • w
  have hv : 0 < g (N w) v + ε * g w v := by
    simpa only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] using
      (show 0 < g (N w + ε • w) v from hpos v hne)
  let r := -(g (N v) v + ε * g v v + 1) / (2 * (g (N w) v + ε * g w v))
  have hr : r * (2 * (g (N w) v + ε * g w v)) = -(g (N v) v + ε * g v v + 1) :=
    div_mul_cancel₀ _ (by positivity)
  have ht := nonneg_of_unit_nonneg hn (v + r • w)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at ht
  rw [hsym v w, hgsym v w] at ht
  linarith only [ht, hr, congrArg (fun x : ℝ => r^2 * x) hz]

variable [FiniteDimensional ℝ E]

/-- Maximizing the negative Rayleigh quotient on the unit sphere
bounds it by the operator norm for the original norm on E. -/
private theorem pos_of_norm_lt {g : E →L[ℝ] E →L[ℝ] ℝ} {N : E →L[ℝ] E} {ε : ℝ}
    (hpos : ∀ v : E, v ≠ 0 → 0 < g v v)
    (hsym : ∀ v w, g (N v) w = g (N w) v) (hgsym : ∀ v w, g v w = g w v)
    (hε : ‖N‖ < ε) (u : E) (hu : u ∈ sphere (0 : E) 1) :
    0 < g (N u) u + ε * g u u := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hp (v : E) (hv : v ∈ sphere (0 : E) 1) := hpos v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  let f (v : E) := -g (N v) v / g v v
  have hf : ContinuousOn f (sphere (0 : E) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => (hp v hv).ne')
  obtain ⟨w, hw, hm⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨u, hu⟩ hf
  have hmax (v : E) (hv : v ∈ sphere (0 : E) 1) :
      0 ≤ g (N v) v + f w * g v v := by
    linarith only [(div_le_iff₀ (hp v hv)).mp (hm hv)]
  have hw₀ : g (N w) w + f w * g w w = 0 := by
    unfold f
    rw [div_mul_cancel₀ _ (hp w hw).ne', add_neg_cancel]
  have he := eigen_of_zero hpos hsym hgsym hw₀ hmax
  have hb := N.le_opNorm w
  rw [he, norm_smul, show ‖w‖ = 1 by simpa using hw, mul_one, mul_one, norm_neg,
    Real.norm_eq_abs] at hb
  have hu' := mul_lt_mul_of_pos_right ((le_abs_self (f w)).trans_lt (hb.trans_lt hε)) (hp u hu)
  linarith only [hu', hmax u hu]

/-- At the first nonpositive value on the sphere all values are still
nonnegative. The derivative in the first null direction cannot be positive. -/
private theorem positive_of_first_zero {a b : ℝ} (hab : a ≤ b) {F : ℝ × E → ℝ}
    (hc : ContinuousOn F (Icc a b ×ˢ sphere (0 : E) 1))
    (ha : ∀ v ∈ sphere (0 : E) 1, 0 < F (a, v))
    (hd : ∀ t ∈ Ioc a b, ∀ w ∈ sphere (0 : E) 1, F (t, w) = 0 →
      (∀ v ∈ sphere (0 : E) 1, 0 ≤ F (t, v)) →
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => F (s, w)) d t) :
    ∀ u ∈ sphere (0 : E) 1, 0 < F (b, u) := by
  intro u hu
  by_contra! h
  have : ProperSpace E := FiniteDimensional.proper_real E
  let S := Icc a b ×ˢ sphere (0 : E) 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
  have hK : IsCompact {z ∈ S | F z ≤ 0} :=
    hS.of_isClosed_subset (hS.isClosed.isClosed_le hc continuousOn_const) fun _ hz => hz.1
  obtain ⟨⟨t, w⟩, ⟨⟨ht, hw⟩, hle⟩, hmin⟩ :=
    hK.exists_isMinOn ⟨(b, u), ⟨⟨hab, le_rfl⟩, hu⟩, h⟩ continuousOn_fst
  change t ∈ Icc a b at ht
  change F (t, w) ≤ 0 at hle
  have hat : a < t := ht.1.lt_of_ne (by intro he; subst t; exact (ha _ hw).not_ge hle)
  have hbefore : ∀ᶠ s in 𝓝[<] t, ∀ v ∈ sphere (0 : E) 1, 0 < F (s, v) := by
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs v hv
    by_contra! hf
    have hz : (s, v) ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hv⟩
    exact hs.2.not_ge (hmin (show (s, v) ∈ {z ∈ S | F z ≤ 0} from ⟨hz, hf⟩))
  have hn (v : E) (hv : v ∈ sphere (0 : E) 1) : 0 ≤ F (t, v) := by
    have htend : Tendsto (fun s => (s, v)) (𝓝[<] t) (𝓝[S] (t, v)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
      · exact tendsto_id.prodMk_nhds tendsto_const_nhds
      · filter_upwards [Ioo_mem_nhdsLT hat] with s hs
        exact ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, hv⟩
    exact ge_of_tendsto ((hc (t, v) ⟨ht, hv⟩).tendsto.comp htend)
      (hbefore.mono fun _ hs => (hs v hv).le)
  obtain ⟨d, hdpos, hder⟩ := hd t ⟨hat, ht.2⟩ w hw (hle.antisymm (hn w hw)) hn
  apply hdpos.not_ge
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hder).1
  filter_upwards [self_mem_nhdsWithin, hbefore] with s hs hp
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hle.trans (hp w hw).le))
    (sub_nonpos.mpr (le_of_lt hs))

/-- A family of self-adjoint operators tending to zero stays positive
semidefinite if, at every eigenvalue in (−δ, 0), the corresponding
shifted form has strictly positive time derivative on each eigenvector.
The form g need not have a limit at zero. -/
theorem nonneg_of_first_eigenvalue
    {g : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {N : ℝ → E →L[ℝ] E} {L δ : ℝ} (hδ : 0 < δ)
    (hg : ContinuousOn g (Ioc 0 L)) (hN : ContinuousOn N (Ioc 0 L))
    (h0 : Tendsto N (𝓝[>] 0) (𝓝 0))
    (hpos : ∀ t ∈ Ioc 0 L, ∀ w : E, w ≠ 0 → 0 < g t w w)
    (hsym : ∀ t ∈ Ioc 0 L, ∀ v w, g t (N t v) w = g t (N t w) v)
    (hgsym : ∀ t ∈ Ioc 0 L, ∀ v w, g t v w = g t w v)
    (hd : ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Ioc 0 L, ∀ w : E, w ≠ 0 → N t w = (-ε) • w →
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => g s (N s w) w + ε * g s w w) d t) :
    ∀ t ∈ Ioc 0 L, ∀ v : E, 0 ≤ g t (N t v) v := by
  intro t ht v
  have hlim : Tendsto (fun ε => g t (N t v) v + ε * g t v v) (𝓝[>] (0 : ℝ))
      (𝓝 (g t (N t v) v)) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.mul_const (g t v v)).const_add (g t (N t v) v)
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), ‖N a‖ < ε :=
    h0.norm.eventually (gt_mem_nhds (by simpa using hε.1))
  obtain ⟨a, ha, ha'⟩ := (hsmall.and (Ioo_mem_nhdsGT ht.1)).exists
  have hsub : Icc a t ⊆ Ioc 0 L := fun _ hr => ⟨ha'.1.trans_le hr.1, hr.2.trans ht.2⟩
  let S := Icc a t ×ˢ sphere (0 : E) 1
  let F (z : ℝ × E) := g z.1 (N z.1 z.2) z.2 + ε * g z.1 z.2 z.2
  have hg' : ContinuousOn (fun z => g z.1) S := hg.comp continuousOn_fst fun _ hz => hsub hz.1
  have hN' : ContinuousOn (fun z => N z.1) S := hN.comp continuousOn_fst fun _ hz => hsub hz.1
  have hc : ContinuousOn F S :=
    ((hg'.clm_apply (hN'.clm_apply continuousOn_snd)).clm_apply continuousOn_snd).add
      (continuousOn_const.mul ((hg'.clm_apply continuousOn_snd).clm_apply continuousOn_snd))
  have haL := hsub (left_mem_Icc.mpr ha'.2.le)
  apply nonneg_of_unit_nonneg _ v
  intro u hu
  refine (positive_of_first_zero ha'.2.le hc
    (pos_of_norm_lt (hpos a haL) (hsym a haL) (hgsym a haL) ha) ?_ u hu).le
  intro r hr w hw hz hn
  have hrL := hsub (Ioc_subset_Icc_self hr)
  exact hd ε hε r hrL w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩)
    (eigen_of_zero (hpos r hrL) (hsym r hrL) (hgsym r hrL) hz hn)

end PhysicalMemory
