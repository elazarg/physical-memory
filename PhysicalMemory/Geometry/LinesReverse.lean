module

public import PhysicalMemory.Geometry.Lines

/-!
# Null lines and time reversal

The statements of `Lines.lean` for limits of futures. The order of the reversed region is the reversed order, because
both orders are the limits of the same events.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- The limits of the same events give the same order. -/
theorem OrderLimit.transfer {X : Type} [MetricSpace X] {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {before le : M → M → Prop} {before' le' : M' → M' → Prop} {χ : ℕ → M → ℝ × X} {χ' : ℕ → M' → ℝ × X} {l : Filter ℕ}
    [l.NeBot] (h : OrderLimit before le χ l) (h' : OrderLimit before' le' χ' l) (j : M ≃ₜ M')
    (hj : ∀ n A, χ' n (j A) = χ n A) {A B : M} : (le A B → le' (j A) (j B)) ∧ (before A B → before' (j A) (j B)) := by
  have key : ∀ {A B}, before A B → le' (j A) (j B) := fun {A B} k =>
    h'.le_of_causal tendsto_const_nhds tendsto_const_nhds
      ((h.eventually_before (tendsto_const_nhds (x := A)) (tendsto_const_nhds (x := B)) k).mono fun n k => by
        rw [hj, hj]; exact k.causal)
  constructor
  · intro k
    have k1 : {D | before D B} ⊆ {D | le' (j D) (j B)} := fun D hD => key hD
    exact closure_minimal k1 (h'.isClosed_le.preimage (by fun_prop : Continuous fun D => (j D, j B)))
      (closure_mono (fun D hD => h.before_of_before_of_le hD k) (h.mem_closure_past A))
  · intro k
    obtain ⟨D, k1, k2⟩ := mem_closure_iff.1 (h'.mem_closure_past (j B)) _
      ((h.isOpen_future A).preimage j.symm.continuous) (by simpa using k)
    have k3 := key (show before A (j.symm D) from k1)
    rw [j.apply_symm_apply] at k3
    exact h'.before_of_le_of_before k3 k2

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}
  [FiniteDimensional ℝ F]

namespace Magnified

variable (N : Magnified C A v₀ ρ K)

/-- The reversed coordinates of the points of the limit. -/
def flipPoint : N.wave.Point ≃ₜ N.reverse.wave.Point where
  toFun P := ⟨flip P.1, N.reverse_mem_dom.2 P.2⟩
  invFun P := ⟨flip P.1, N.reverse_mem_dom.1 (by rw [flip_apply, neg_neg]; exact P.2)⟩
  left_inv P := Subtype.ext (flip_flip P.1)
  right_inv P := Subtype.ext (flip_flip P.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {N} {P Q R T : N.wave.Point}

theorem reverse_le (hX : ShortestPaths X) :
    N.reverse.wave.Le (flip Q.1) (flip P.1) ↔ N.wave.Le P Q := by
  have := FiniteDimensional.proper ℝ F
  have h1 := N.orderLimit hX (l := atTop) le_rfl
  have h2 := (N.reverse.orderLimit hX (l := atTop) le_rfl).reverse
  have hj : ∀ n (A : N.wave.Point), reflect (N.reverse.event n (N.flipPoint A).1) = N.event n A.1 := fun n A => by
    change reflect (N.reverse.event n (flip A.1)) = _
    rw [N.reverse_event, reflect_reflect]
  refine ⟨fun k => ?_, (h1.transfer h2 N.flipPoint hj).1⟩
  have k1 := (h2.transfer h1 N.flipPoint.symm (fun n A => by
    rw [← hj, N.flipPoint.apply_symm_apply]) (A := N.flipPoint P) (B := N.flipPoint Q)).1 k
  exact (by simpa using k1 : (N.order hX).le P Q)

theorem reverse_before (hX : ShortestPaths X) :
    N.reverse.wave.Before (flip Q.1) (flip P.1) ↔ N.wave.Before P Q := by
  have := FiniteDimensional.proper ℝ F
  have h1 := N.orderLimit hX (l := atTop) le_rfl
  have h2 := (N.reverse.orderLimit hX (l := atTop) le_rfl).reverse
  have hj : ∀ n (A : N.wave.Point), reflect (N.reverse.event n (N.flipPoint A).1) = N.event n A.1 := fun n A => by
    change reflect (N.reverse.event n (flip A.1)) = _
    rw [N.reverse_event, reflect_reflect]
  refine ⟨fun k => ?_, (h1.transfer h2 N.flipPoint hj).2⟩
  have k1 := (h2.transfer h1 N.flipPoint.symm (fun n A => by
    rw [← hj, N.flipPoint.apply_symm_apply]) (A := N.flipPoint P) (B := N.flipPoint Q)).2 k
  exact (by simpa using k1 : (N.order hX).before P Q)

theorem reverse_null (hX : ShortestPaths X) : N.reverse.wave.Null (flip P.1) (flip Q.1) ↔ N.wave.Null P Q := by
  simp only [WaveForm.Null, reverse_le hX, reverse_before hX]
  tauto

/-- The function `f` in the reversed coordinates, with the sign of a direction. -/
def flipDirection (f : ℝ × ℝ × F →L[ℝ] ℝ) : ℝ × ℝ × F →L[ℝ] ℝ :=
  -(f.comp (flip (F := F)).toContinuousLinearMap)

omit [FiniteDimensional ℝ F] in
theorem flipDirection_apply (f : ℝ × ℝ × F →L[ℝ] ℝ) (w : ℝ × ℝ × F) : flipDirection f w = -f (flip w) := rfl

variable {f : ℝ × ℝ × F →L[ℝ] ℝ}

omit [FiniteDimensional ℝ F] in
theorem flipDirection_ne_zero (hf : f ≠ 0) : flipDirection f ≠ 0 := fun h => hf (ContinuousLinearMap.ext fun w => by
  have k := congrArg (fun f : ℝ × ℝ × F →L[ℝ] ℝ => f (flip w)) h
  simpa [flipDirection_apply] using k)

theorem reverse_up (hX : ShortestPaths X) : N.reverse.Up (flip P.1) (flipDirection f) (flip T.1) ↔ N.Down P f T := by
  have key : ∀ w, (∀ᶠ τ : ℝ in 𝓝[>] 0, N.reverse.wave.Before (flip P.1 + τ • w) (flip T.1)) ↔
      ∀ᶠ τ : ℝ in 𝓝[>] 0, N.wave.Before T (P.1 + τ • flip w) := fun w => by
    refine eventually_congr ?_
    filter_upwards [eventually_dom P.2 (flip w)] with τ k
    have e : flip P.1 + τ • w = flip (P.1 + τ • flip w) := by rw [map_add, map_smul, flip_flip]
    rw [e]; exact reverse_before hX (P := T) (Q := ⟨_, k⟩)
  refine and_congr (reverse_le hX) ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · have k := h (flip w) ((key _).2 (by rwa [flip_flip]))
    rw [flipDirection_apply, flip_flip] at k
    linarith
  · rw [flipDirection_apply]
    linarith [h (flip w) ((key w).1 hw)]

theorem reverse_down (hX : ShortestPaths X) : N.reverse.Down (flip P.1) (flipDirection f) (flip T.1) ↔ N.Up P f T := by
  have key : ∀ w, (∀ᶠ τ : ℝ in 𝓝[>] 0, N.reverse.wave.Before (flip T.1) (flip P.1 + τ • w)) ↔
      ∀ᶠ τ : ℝ in 𝓝[>] 0, N.wave.Before (P.1 + τ • flip w) T := fun w => by
    refine eventually_congr ?_
    filter_upwards [eventually_dom P.2 (flip w)] with τ k
    have e : flip P.1 + τ • w = flip (P.1 + τ • flip w) := by rw [map_add, map_smul, flip_flip]
    rw [e]; exact reverse_before hX (P := ⟨_, k⟩) (Q := T)
  refine and_congr (reverse_le hX) ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · have k := h (flip w) ((key _).2 (by rwa [flip_flip]))
    rw [flipDirection_apply, flip_flip] at k
    linarith
  · rw [flipDirection_apply]
    linarith [h (flip w) ((key w).1 hw)]

theorem reverse_line (hX : ShortestPaths X) :
    flip T.1 ∈ N.reverse.line (flip P.1) (flipDirection f) ↔ T.1 ∈ N.line P f := by
  change _ ∧ _ ↔ _ ∧ _
  rw [reverse_up hX, reverse_down hX, or_comm]
  exact and_congr N.reverse_mem_dom Iff.rfl

end Magnified

end PhysicalMemory
