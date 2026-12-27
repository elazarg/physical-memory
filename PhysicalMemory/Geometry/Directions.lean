module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicalMemory.Geometry.Position

/-!
# Unit vectors in general position

The covectors `dt - g v` at the unit vectors `v` of a scalar product `g` are generic if the dimension is at least two.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unit vectors of a form. -/
abbrev UnitVector (g : E →L[ℝ] E →L[ℝ] ℝ) : Type _ := {v : E // g v v = 1}

/-- The differential of the clock on the ray with velocity `v`, up to a factor. -/
def covector (g : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : ℝ × E →L[ℝ] ℝ := .fst ℝ ℝ E - (g v).comp (.snd ℝ ℝ E)

omit [FiniteDimensional ℝ E] in
@[simp] theorem covector_apply (g : E →L[ℝ] E →L[ℝ] ℝ) (v : E) (w : ℝ × E) : covector g v w = w.1 - g v w.2 := rfl

omit [FiniteDimensional ℝ E] in
theorem exists_unit {g : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v ≠ 0, 0 < g v v) {v : E} (hv : v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ g (c • v) (c • v) = 1 := by
  have h := hpos v hv
  refine ⟨(√(g v v))⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.2 h), ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

omit [FiniteDimensional ℝ E] in
/-- There is a unit vector orthogonal to a given one. -/
theorem exists_orthogonal {g : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ v ≠ 0, 0 < g v v) (h2 : 2 ≤ finrank ℝ E) (v : E) :
    ∃ e, g e e = 1 ∧ g v e = 0 := by
  have h1 : (g v).toLinearMap.ker ≠ ⊥ := fun h => by
    have h3 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h)
    rw [finrank_self] at h3
    omega
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  obtain ⟨c, -, hc⟩ := exists_unit hpos he0
  refine ⟨c • e, hc, ?_⟩
  rw [map_smul, show g v e = 0 from he, smul_zero]

theorem generic_covector {g : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ v w, g v w = g w v) (hpos : ∀ v ≠ 0, 0 < g v v)
    (h2 : 2 ≤ finrank ℝ E) : Generic fun v : UnitVector g => covector g v.1 := by
  intro p hp
  have hc : Continuous fun v : UnitVector g => covector g v.1 := by unfold covector; fun_prop
  refine ⟨((Submodule.isClosed_of_finiteDimensional p).preimage hc).isOpen_compl, ?_⟩
  -- a vector on which `p` vanishes
  obtain ⟨⟨τ, ξ⟩, hw0, hw⟩ : ∃ w : ℝ × E, w ≠ 0 ∧ ∀ a ∈ p, a w = 0 := by
    let L := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := ℝ × E) (F' := ℝ)).symm
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (p.map L.toLinearMap)
    have h2 : finrank ℝ (p.map L.toLinearMap) < finrank ℝ (ℝ × E) := by
      rw [LinearEquiv.finrank_map_eq L p, ← Subspace.dual_finrank_eq (K := ℝ) (V := ℝ × E), ← L.finrank_eq]
      exact Submodule.finrank_lt hp
    have h3 : (p.map L.toLinearMap).dualCoannihilator ≠ ⊥ := fun h => by
      rw [h, finrank_bot, add_zero] at h1
      exact h2.ne h1
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
    exact ⟨w, hw0, fun a ha => (Submodule.mem_dualCoannihilator _).1 hw _ (Submodule.mem_map_of_mem ha)⟩
  intro v
  by_contra hv
  rw [mem_closure_iff_frequently, not_frequently] at hv
  have hv' : ∀ᶠ u : UnitVector g in 𝓝 v, g u.1 ξ = τ := hv.mono fun u hu => by
    have h3 := hw _ (not_not.1 hu)
    rw [covector_apply] at h3
    exact (sub_eq_zero.1 h3).symm
  have key : ∀ e, g e e = 1 → g v.1 e = 0 → g e ξ = 0 ∧ τ = 0 := by
    intro e he hve
    let c (s : ℝ) : UnitVector g := ⟨Real.cos s • v.1 + Real.sin s • e, by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, v.2, he, hve, hsymm e v.1]
      linear_combination Real.cos_sq_add_sin_sq s⟩
    have hcc : Continuous c := Continuous.subtype_mk (by fun_prop) _
    have hc0 : c 0 = v := Subtype.ext (by simp [c])
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), g (c s).1 ξ = τ := (hcc.tendsto' 0 v hc0).eventually hv'
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have hτ := hv'.self_of_nhds
    set s := min (ε / 2) 1
    have hs : 0 < s := lt_min (by linarith) one_pos
    have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
    have hsπ : s < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
    have h5 := h4 (y := s) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hs])
    have h6 := h4 (y := -s) (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs])
    simp only [c, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hτ, Real.cos_neg, Real.sin_neg] at h5 h6
    have h7 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs hsπ
    have h8 : Real.cos s < 1 := by
      rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hsπ.le hs
    have h9 : g e ξ = 0 := by
      have : Real.sin s * g e ξ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h7.ne'
    refine ⟨h9, ?_⟩
    rw [h9] at h5
    have : (1 - Real.cos s) * τ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  obtain ⟨e, he, hve⟩ := exists_orthogonal hpos h2 v.1
  have hτ := (key e he hve).2
  have hvξ : g v.1 ξ = 0 := by rw [hv'.self_of_nhds, hτ]
  have hξ : ξ = 0 := by
    by_contra h
    obtain ⟨c, hc0, hc⟩ := exists_unit hpos h
    have h3 := (key (c • ξ) hc (by rw [map_smul, hvξ, smul_zero])).1
    rw [map_smul, smul_apply, smul_eq_mul] at h3
    exact (hpos ξ h).ne' ((mul_eq_zero.1 h3).resolve_left hc0)
  exact hw0 (by rw [hτ, hξ]; rfl)

end PhysicalMemory
