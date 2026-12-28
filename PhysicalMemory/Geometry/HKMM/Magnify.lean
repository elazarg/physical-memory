module

public import PhysicalMemory.Geometry.HKMM.Wave
public import PhysicalMemory.Geometry.Between

/-!
# Conformality of the map obtained by magnification

The two arguments of the wave separation function can be interchanged
because the finite scale signed squared distances can be interchanged.
This gives the symmetry needed for the metric comparison even though
the definition of a general wave order only uses increasing pairs.
-/

@[expose] public section

namespace PhysicalMemory.Magnified

open Set Filter Topology Module Bundle Manifold
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Type} [MetricSpace X] [ChartedSpace E X]
  {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ} (N : Magnified C A v₀ ρ K)

theorem symmetricSep : N.wave.SymmetricSep := by
  intro P Q hP hQ
  have hp : Tendsto (fun _ : ℕ => P) atTop (𝓝 P) := tendsto_const_nhds
  have hq : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q) := tendsto_const_nhds
  have e : (fun n => N.val n P Q) =ᶠ[atTop] (fun n => N.val n Q P) := by
    filter_upwards [N.eventually_mem le_rfl hp hq hP hQ,
      N.eventually_mem le_rfl hq hp hQ hP] with n hn hn'
    have e₁ := N.sq_sub_sq hn
    have e₂ := N.sq_sub_sq hn'
    rw [dist_comm, sub_sq_comm] at e₂
    have he := mul_left_cancel₀ (pow_ne_zero 2 (N.a_pos n).ne') (e₁.symm.trans e₂)
    linarith
  have eq := tendsto_nhds_unique (N.tendsto_val le_rfl hp hq hP hQ)
    ((N.tendsto_val le_rfl hq hp hQ hP).congr' e.symm)
  unfold WaveForm.sep
  rw [eq]
  ring

set_option maxSynthPendingDepth 5 in
/-- The embedding of the open region in Proposition magnify, with no
additional assumptions on regularity of the limiting coefficients. -/
theorem conformal [FiniteDimensional ℝ F] (hX : ShortestPaths X)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {W : Type} [MetricSpace W] [CompactSpace W] [Nonempty W] [ChartedSpace D W]
    [IsManifold 𝓘(ℝ,D) ∞ W] [RiemannianBundle (fun x : W => TangentSpace 𝓘(ℝ,D) x)]
    [IsRiemannianManifold 𝓘(ℝ,D) W]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,D) ∞ D (fun x : W => TangentSpace 𝓘(ℝ,D) x)]
    {O : Set (ℝ × W)} (hO : IsOpen O) {Ψ : ℝ × W → N.wave.Point}
    (hc : ContinuousOn Ψ O) (hi : InjOn Ψ O)
    (h : ∀ a ∈ O, ∀ b ∈ O, Before a b ↔ N.wave.Before (Ψ a).1 (Ψ b).1)
    (hn : 2 ≤ finrank ℝ D) (hd : finrank ℝ D = finrank ℝ F + 1) :
    WaveMap.ConformalOn D N.wave O (fun a => (Ψ a).1) 2 := by
  have hm : WaveMap N.wave O (fun a => (Ψ a).1) := by
    refine ⟨N.isOrder hX,fun x hx => ?_,hO,continuous_subtypeVal.comp_continuousOn hc,
      fun _ ha _ hb e => hi ha hb (Subtype.ext e),fun a _ => (Ψ a).2,h⟩
    exact (ContDiffAt.comp (g := C.form A) (f := fun x : ℝ × ℝ => N.args₀ x.1 x.2) x
      (N.good.contDiffAt _ (N.args₀_mem hx.1 hx.2)) (by unfold args₀; fun_prop)).contDiffWithinAt
  exact hm.conformal N.symmetricSep hn hd

end PhysicalMemory.Magnified
