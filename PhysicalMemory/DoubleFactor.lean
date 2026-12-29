module

public import PhysicalMemory.Geometry.Taylor

/-!
# A quadratic factor in each of two variables

For the small hinges in `notes/BEND.md`, the defect vanishes to first
order both at zero radius and at zero transverse displacement. Dividing
out each square costs two derivatives. The continuous quotient controls
the error even as the angles and the radii go to zero at different rates.
-/

@[expose] public section

namespace PhysicalMemory

open Filter Topology Metric Set

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem slice_deriv {f : P × ℝ → ℝ} {p : P} (h : DifferentiableAt ℝ f (p, 0)) :
    HasDerivAt (fun u => f (p,u)) (fderiv ℝ f (p,0) (0,1)) 0 := by
  have h₁ : HasDerivAt (fun u : ℝ => (p,u)) (0,1) 0 := by
    have h₂ := (hasFDerivAt_const (𝕜 := ℝ) p (0 : ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
    exact h₂.hasDerivAt.congr_deriv (by simp)
  exact HasFDerivAt.comp_hasDerivAt (f := fun u => (p,u)) 0 h.hasFDerivAt h₁

/-- Divide out a double zero with smooth dependence on auxiliary parameters. -/
theorem factor_square {k : ℕ} (f : P × ℝ → ℝ)
    (hf : ContDiffAt ℝ (k + 2) f 0)
    (hz : ∀ᶠ p in 𝓝 (0 : P), f (p,0) = 0 ∧ HasDerivAt (fun u => f (p,u)) 0 0) :
    ∃ c : P × ℝ → ℝ, ContDiffAt ℝ k c 0 ∧ ∀ᶠ x in 𝓝 0, f x = x.2 ^ 2 * c x := by
  obtain ⟨U, hU, h⟩ := hf.contDiffOn (m := ↑(k+2 : ℕ)) (by simp)
    (fun ht => ((ENat.natCast_ne_top (k+2)) (WithTop.coe_injective ht)).elim)
  rw [Nat.cast_add, Nat.cast_ofNat] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hs := h.mono hball
  have hs' : ContDiffOn ℝ 2 f (ball 0 r) := hs.of_le (by simp)
  have hc : ContDiffAt ℝ k (remainder f) 0 :=
    contDiffAt_remainder isOpen_ball hs (by intro τ _; simpa using hr)
  refine ⟨fun x => remainder f x 1 1, (hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const, ?_⟩
  have hp : Tendsto (Prod.fst : P × ℝ → P) (𝓝 0) (𝓝 0) := continuousAt_fst
  filter_upwards [ball_mem_nhds (0 : P × ℝ) hr, hp.eventually hz] with x hx hz'
  have seg : ∀ τ ∈ Icc (0 : ℝ) 1, (x.1, τ • x.2) ∈ ball (0 : P × ℝ) r := by
    intro τ hτ
    simp only [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hτ.1]
    exact ⟨hx.1, lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hτ.2) hx.2⟩
  have h0 : (x.1, 0) ∈ ball (0 : P × ℝ) r := by simpa using seg 0 (left_mem_Icc.mpr zero_le_one)
  have hd := slice_deriv ((hs'.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt two_ne_zero)
  have de := hd.unique hz'.2
  have e : (0, x.2) = x.2 • ((0 : P), (1 : ℝ)) := by simp
  rw [eq_add_remainder isOpen_ball hs' seg, hz'.1, e, map_smul, de, smul_zero, zero_add, zero_add]
  calc
    _ = remainder f x (x.2 • (1 : ℝ)) (x.2 • (1 : ℝ)) := by simp
    _ = _ := by rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      sq, mul_assoc]

omit [NormedSpace ℝ P] in
/-- At a point on the missing axis, take a limit in the second variable. -/
private theorem fill_axis {φ : P × ℝ → ℝ}
    (hc : ∀ᶠ x in 𝓝 (0 : P × ℝ), ContinuousAt φ x)
    (hz : ∀ᶠ x in 𝓝 (0 : P × ℝ), x.2 ≠ 0 → φ x = 0) : ∀ᶠ x in 𝓝 0, φ x = 0 := by
  filter_upwards [hc, hz.eventually_nhds] with x hx h
  by_cases h₀ : x.2 = 0
  · have ht : Tendsto (fun u : ℝ => (x.1,u)) (𝓝[≠] 0) (𝓝 x) := by
      have hd : ContinuousAt (fun u : ℝ => (x.1,u)) 0 := by fun_prop
      have ht := hd.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [show (x.1, (0 : ℝ)) = x from Prod.ext rfl h₀.symm] at ht
    refine tendsto_nhds_unique_of_eventuallyEq (hx.tendsto.comp ht) tendsto_const_nhds ?_
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with u hu hu'
    exact hu hu'
  · exact h.self_of_nhds h₀

private theorem divide_axis (g : (P × ℝ) × ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0)
    (hz : ∀ᶠ p in 𝓝 (0 : P × ℝ), p.2 ≠ 0 → g (p,0) = 0 ∧
      HasDerivAt (fun u => g (p,u)) 0 0) :
    ∀ᶠ p in 𝓝 (0 : P × ℝ), g (p,0) = 0 ∧ HasDerivAt (fun u => g (p,u)) 0 0 := by
  have hi : Continuous (fun p : P × ℝ => (p, (0 : ℝ))) := by fun_prop
  have ht : Tendsto (fun p : P × ℝ => (p, (0 : ℝ))) (𝓝 0) (𝓝 0) := hi.continuousAt
  have h₂ : ∀ᶠ p in 𝓝 (0 : P × ℝ), ContDiffAt ℝ 2 g (p,0) :=
    ht.eventually (hg.eventually (by simp))
  have hd : ∀ᶠ p in 𝓝 (0 : P × ℝ), HasDerivAt (fun u => g (p,u)) (fderiv ℝ g (p,0) (0,1)) 0 :=
    h₂.mono fun _ hp => slice_deriv (hp.differentiableAt two_ne_zero)
  have h₀ := fill_axis (φ := fun p => g (p,0))
    (h₂.mono fun p hp => hp.continuousAt.comp (f := fun p : P × ℝ => (p, (0 : ℝ))) (hi.continuousAt (x := p)))
    (hz.mono fun p hp hn => (hp hn).1)
  have h₁ := fill_axis (φ := fun p => fderiv ℝ g (p,0) (0,1))
    (h₂.mono fun p hp => ((hp.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
      (f := fun p : P × ℝ => (p, (0 : ℝ))) (hi.continuousAt (x := p))).clm_apply continuousAt_const)
    ((hd.and hz).mono fun p hp hn => hp.1.unique (hp.2 hn).2)
  filter_upwards [hd,h₀,h₁] with p hp hz hd'
  exact ⟨hz,hp.congr_deriv hd'⟩

/-- Vanishing of the values and first derivatives on two coordinate axes
gives a continuous coefficient of the product of the squares. The first
two coordinates are free parameters. -/
theorem double_factor (f : (ℝ × ℝ) × ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ 4 f 0)
    (hr : ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 0, f (x.1,0,x.2) = 0 ∧ HasDerivAt (fun r => f (x.1,r,x.2)) 0 0)
    (hh : ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 0, f (x.1,x.2,0) = 0 ∧ HasDerivAt (fun h => f (x.1,x.2,h)) 0 0) :
    ∃ c : (ℝ × ℝ) × ℝ × ℝ → ℝ, ContinuousAt c 0 ∧
      ∀ᶠ x in 𝓝 0, f x = x.2.1^2 * x.2.2^2 * c x := by
  -- Treat the first three coordinates as parameters to divide by the square of h.
  let a := fun x : ((ℝ × ℝ) × ℝ) × ℝ => (x.1.1, x.1.2, x.2)
  have ha : ContDiffAt ℝ 4 (f ∘ a) 0 := hf.comp (f := a) _ (by unfold a; fun_prop)
  obtain ⟨g, hg, he⟩ := factor_square (k := 2) (f ∘ a) (by norm_num; exact ha) hh
  -- Bring r to the last place. Away from h = 0 the quotient inherits
  -- vanishing in r, then continuity fills the missing axis.
  let b := fun x : ((ℝ × ℝ) × ℝ) × ℝ => ((x.1.1,x.2),x.1.2)
  have hg' : ContDiffAt ℝ 2 (g ∘ b) 0 := by
    have hg₂ : ContDiffAt ℝ 2 g 0 := by simpa using hg
    exact hg₂.comp (f := b) _ (by unfold b; fun_prop)
  have hz : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 0, (g ∘ b) (p,0) = 0 ∧
      HasDerivAt (fun u => (g ∘ b) (p,u)) 0 0 := by
    apply divide_axis _ hg'
    have hb : Tendsto (fun p : (ℝ × ℝ) × ℝ => b (p,0)) (𝓝 0) (𝓝 0) :=
      (by unfold b; fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => b (p,0))).continuousAt
    filter_upwards [hr, hb.eventually he.eventually_nhds] with p hf' h hp
    have hb' : Tendsto (fun u => b (p,u)) (𝓝 0) (𝓝 (b (p,0))) :=
      (by unfold b; fun_prop : Continuous (fun u => b (p,u))).continuousAt
    have eq : (fun u => (g ∘ b) (p,u)) =ᶠ[𝓝 0]
        (fun u => (p.2^2)⁻¹ * f (p.1,u,p.2)) := by
      filter_upwards [hb'.eventually h] with u hu
      change f (p.1,u,p.2) = p.2^2 * (g ∘ b) (p,u) at hu
      rw [hu, inv_mul_cancel_left₀ (pow_ne_zero 2 hp)]
    exact ⟨eq.self_of_nhds.trans (by simp [hf'.1]),
      ((hf'.2.const_mul _).congr_of_eventuallyEq eq).congr_deriv (mul_zero _)⟩
  -- Divide by the square of r and restore the original coordinates.
  obtain ⟨c, hc, hc'⟩ := factor_square (k := 0) (g ∘ b) (by simpa using hg') hz
  let d := fun x : (ℝ × ℝ) × ℝ × ℝ => ((x.1,x.2.2),x.2.1)
  have hd : Tendsto d (𝓝 0) (𝓝 0) := (by unfold d; fun_prop : Continuous d).continuousAt
  have hb : Tendsto (b ∘ d) (𝓝 0) (𝓝 0) := (by unfold b d; fun_prop : Continuous (b ∘ d)).continuousAt
  refine ⟨c ∘ d, hc.continuousAt.tendsto.comp hd, ?_⟩
  filter_upwards [hd.eventually hc', hb.eventually he] with x h₁ h₂
  change f x = x.2.2^2 * (g ∘ b) (d x) at h₂
  rw [h₂, h₁]
  change x.2.2^2 * (x.2.1^2 * c (d x)) = x.2.1^2 * x.2.2^2 * c (d x)
  ring

end PhysicalMemory
