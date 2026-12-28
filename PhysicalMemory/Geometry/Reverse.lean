module

public import PhysicalMemory.Geometry.Direction

/-!
# Time reversal of the magnified coordinates

Reversing the time and the geodesic turns magnified coordinates into magnified coordinates. The point `(u, v, ζ)` has
the new coordinates `(-u, -v, ζ)`. So the statements about later events in Section 7 of the geometry paper hold for
earlier events too.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-! ### The remainder and linear maps of the parameters -/

section Remainder

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem hessian_comp (J : P ≃L[ℝ] P) (f : P × F → ℝ) (x : P × F) :
    hessian (fun x => f (J x.1, x.2)) x = hessian f (J x.1, x.2) := by
  let T : (P × F) ≃L[ℝ] P × F := J.prodCongr (.refl ℝ F)
  have h1 : fderiv ℝ (fun x => f (J x.1, x.2)) = fun x => (fderiv ℝ f (T x)).comp (T : P × F →L[ℝ] P × F) :=
    funext fun x => T.comp_right_fderiv (f := f) (x := x)
  let L : (P × F →L[ℝ] ℝ) ≃L[ℝ] (P × F →L[ℝ] ℝ) := T.symm.arrowCongr (.refl ℝ ℝ)
  have h2 : (fun x => (fderiv ℝ f (T x)).comp (T : P × F →L[ℝ] P × F)) = fun x => L (fderiv ℝ f (T x)) := by
    ext x v <;> simp [L]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [hessian_apply, hessian_apply, h1, h2]
  have h3 : fderiv ℝ (fun x => L (fderiv ℝ f (T x))) x =
      (L : (P × F →L[ℝ] ℝ) →L[ℝ] (P × F →L[ℝ] ℝ)).comp (fderiv ℝ (fun x => fderiv ℝ f (T x)) x) :=
    L.comp_fderiv (f := fun x => fderiv ℝ f (T x)) (x := x)
  have h4 : fderiv ℝ (fun x => fderiv ℝ f (T x)) x =
      (fderiv ℝ (fderiv ℝ f) (T x)).comp (T : P × F →L[ℝ] P × F) := T.comp_right_fderiv (f := fderiv ℝ f) (x := x)
  rw [h3, h4]
  simp [L, T]

omit [FiniteDimensional ℝ F] [NormedSpace ℝ P] [NormedSpace ℝ F] in
theorem superpose_congr {α Z : Type*} [TopologicalSpace α] [CompactSpace α] [NormedAddCommGroup Z]
    {f g : Z → F} {p p' : C(α, Z)} (h : f ∘ p = g ∘ p') : superpose α f p = superpose α g p' := by
  by_cases hc : Continuous (f ∘ p)
  · rw [superpose, superpose, dite_eq_left hc, dite_eq_left (h ▸ hc)]
    exact ContinuousMap.ext (congrFun h)
  · rw [superpose, superpose, dite_eq_right hc, dite_eq_right (h ▸ hc)]

omit [FiniteDimensional ℝ F] in
theorem remainder_comp (J : P ≃L[ℝ] P) (f : P × F → ℝ) (x : P × F) :
    remainder (fun x => f (J x.1, x.2)) x = remainder f (J x.1, x.2) := by
  have h : hessian (fun x => f (J x.1, x.2)) ∘ segmentTo P F x = hessian f ∘ segmentTo P F (J x.1, x.2) :=
    funext fun τ => hessian_comp J f _
  simp only [remainder, superpose_congr h]

end Remainder

/-! ### The reversed geodesic -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

namespace RayChart

theorem axis_neg (x v : E) (s : ℝ) : C.axis (x, -v) (-s) = C.axis (x, v) s := by simp [axis]

theorem axisVelocity_neg (x v : E) (s : ℝ) : C.axisVelocity (x, -v) (-s) = -C.axisVelocity (x, v) s := by
  have e : ((0 : E), -v) = -(0, v) := by simp
  simp only [axisVelocity, neg_smul_neg]
  rw [e, map_neg, Prod.snd_neg]

theorem point_neg (x v : E) (s : ℝ) (z : F) : C.point A (x, -v) (-s) z = C.point A (x, v) s z := by
  simp only [point, normalPart, axis_neg, axisVelocity_neg, map_neg, neg_apply, smul_neg, neg_smul, neg_neg]

variable (E F) in
/-- Reverses the geodesic and the times on it. -/
noncomputable def flipArgs : Args E F ≃ₗᵢ[ℝ] Args E F where
  toLinearEquiv := (((LinearEquiv.refl ℝ E).prodCongr (.neg ℝ)).prodCongr (.neg ℝ)).prodCongr (.refl ℝ (F × F))
  norm_map' x := by simp [Prod.norm_def]

theorem flipArgs_apply (x : Args E F) :
    flipArgs E F x = (((x.1.1.1, -x.1.1.2), (-x.1.2.1, -x.1.2.2)), x.2) := rfl

theorem points_flip (x : Args E F) : C.points A (flipArgs E F x) = C.points A x := by
  simp only [points, flipArgs_apply, point_neg]

theorem form_flip [FiniteDimensional ℝ F] (x : Args E F) : C.form A (flipArgs E F x) = C.form A x := by
  let J : ((E × E) × (ℝ × ℝ)) ≃L[ℝ] (E × E) × (ℝ × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr (.neg ℝ)).prodCongr (.neg ℝ)
  have h := remainder_comp J (fun x : Args E F => C.sqDist (C.points A x)) x
  have h1 : (fun x : Args E F => C.sqDist (C.points A (J x.1, x.2))) = fun x => C.sqDist (C.points A x) :=
    funext fun x => congrArg _ (points_flip x)
  rw [h1] at h
  exact h.symm

theorem flipArgs_mem {x : Args E F} : flipArgs E F x ∈ ball (C.base F v₀) ρ ↔ x ∈ ball (C.base F (-v₀)) ρ := by
  have e : C.base F v₀ = flipArgs E F (C.base F (-v₀)) := by
    simp only [flipArgs_apply, base, neg_neg, neg_zero]
  rw [mem_ball, mem_ball, e, LinearIsometryEquiv.dist_map]

theorem Good.neg [FiniteDimensional ℝ F] (h : C.Good A v₀ ρ K) : C.Good A (-v₀) ρ K := by
  have hc : C.form A ∘ flipArgs E F = C.form A := funext form_flip
  refine ⟨h.pos, fun x hx => ?_, fun x hx hu => ?_, fun x hx w => ?_, fun x hx => ?_, fun x hx => ?_, h.small,
    fun y hy => ?_⟩
  · rw [← hc]
    exact (h.contDiffAt _ (flipArgs_mem.2 hx)).comp x (flipArgs E F).contDiff.contDiffAt
  · have k := h.sqDist_eq _ (flipArgs_mem.2 hx) (by simpa [flipArgs_apply] using hu)
    rw [points_flip, form_flip] at k
    rw [k, flipArgs_apply]
    ring
  · have k := h.near _ (flipArgs_mem.2 hx) w
    rwa [form_flip] at k
  · have k := (flipArgs E F).norm_iteratedFDeriv_comp_right (C.form A) x 1
    rw [hc, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at k
    rw [k]
    exact h.bound _ (flipArgs_mem.2 hx)
  · have k := (flipArgs E F).norm_iteratedFDeriv_comp_right (C.form A) x 2
    have e : ∀ x, ‖iteratedFDeriv ℝ 2 (C.form A) x‖ = ‖fderiv ℝ (fderiv ℝ (C.form A)) x‖ := fun x => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [hc, e, e] at k
    rw [k]
    exact h.bound₂ _ (flipArgs_mem.2 hx)
  · let T (y : (E × E) × (ℝ × F)) : (E × E) × (ℝ × F) := ((y.1.1, -y.1.2), (-y.2.1, y.2.2))
    have e : (fun y => C.point A (T y).1 (T y).2.1 (T y).2.2) = fun y => C.point A y.1 y.2.1 y.2.2 :=
      funext fun y => point_neg y.1.1 y.1.2 y.2.1 y.2.2
    have k := h.point (T y) (by
      rw [mem_ball] at hy ⊢
      have e1 : dist (-y.1.2) v₀ = dist y.1.2 (-v₀) := by rw [← dist_neg_neg, neg_neg]
      have e2 : ‖((-y.2.1, y.2.2) : ℝ × F)‖ = ‖y.2‖ := by simp [Prod.norm_def]
      simp only [T, Prod.dist_eq (α := E × E), Prod.dist_eq (α := E), dist_zero_right, e1, e2] at hy ⊢
      exact hy)
    refine ⟨?_, (congrFun e y) ▸ k.2⟩
    rw [← e]
    exact ContDiffAt.comp (g := fun y : (E × E) × (ℝ × F) => C.point A y.1 y.2.1 y.2.2) (f := T) y k.1 (by fun_prop)

end RayChart

variable [FiniteDimensional ℝ F]

namespace Magnified

variable (N : Magnified C A v₀ ρ K) {P Q w : ℝ × ℝ × F} {n : ℕ}

/-- The same region with time and the geodesic reversed. -/
def reverse : Magnified C A (-v₀) ρ K where
  good := N.good.neg
  θ n := ((N.θ n).1, -(N.θ n).2)
  θ₀ := (N.θ₀.1, -N.θ₀.2)
  μ := N.μ
  ν := N.ν
  ν₀ := N.ν₀
  β := N.β
  tendsto_θ := N.tendsto_θ.fst_nhds.prodMk_nhds N.tendsto_θ.snd_nhds.neg
  unit n := by simpa using N.unit n
  unit₀ := by simpa using N.unit₀
  mem₀ := by
    have h := N.mem₀
    simp only [mem_ball, Prod.dist_eq] at h ⊢
    rwa [dist_neg_neg]
  μ_pos := N.μ_pos
  μ_le := N.μ_le
  tendsto_μ := N.tendsto_μ
  tendsto_ν := N.tendsto_ν
  β_pos := N.β_pos
  β_le := N.β_le
  cover := N.cover.mono fun n h x hx => by
    have e : C.axis ((N.θ n).1, -(N.θ n).2) 0 = C.axis (N.θ n) 0 := by
      have := C.axis_neg (N.θ n).1 (N.θ n).2 0; rwa [neg_zero] at this
    rw [e] at hx
    obtain ⟨s, z, h1, h2, h3⟩ := h x hx
    exact ⟨-s, z, by rwa [abs_neg], h2, by rw [RayChart.point_neg]; exact h3⟩

/-- The coordinates in the reversed region. -/
def flip : (ℝ × ℝ × F) ≃L[ℝ] ℝ × ℝ × F :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr ((ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ F))

omit [FiniteDimensional ℝ F] in
@[simp]
theorem flip_apply (P : ℝ × ℝ × F) : flip P = (-P.1, -P.2.1, P.2.2) := rfl

omit [FiniteDimensional ℝ F] in
theorem flip_flip (P : ℝ × ℝ × F) : flip (flip P) = P := by simp

omit [FiniteDimensional ℝ F] in
theorem norm_flip (P : ℝ × ℝ × F) : ‖flip P‖ = ‖P‖ := by simp [Prod.norm_def]

theorem reverse_s : N.reverse.s n (flip P) = -N.s n P := by simp only [s, reverse, flip_apply]; ring

theorem reverse_t : N.reverse.t n (flip P) = -N.t n P := by simp only [t, reverse, flip_apply]; ring

theorem reverse_event : N.reverse.event n (flip P) = reflect (N.event n P) := by
  have h := C.point_neg (A := A) (N.θ n).1 (N.θ n).2 (N.s n P) (N.a n • P.2.2)
  rw [event, N.reverse_s, N.reverse_t]
  exact Prod.ext rfl (congrArg (extChartAt 𝓘(ℝ, E) q).symm h)

theorem reverse_mem_dom {v : ℝ} : -v ∈ N.reverse.dom ↔ v ∈ N.dom := by
  change |N.ν₀ * -v| < N.β ↔ |N.ν₀ * v| < N.β
  rw [mul_neg, abs_neg]

theorem reverse_sep : N.reverse.wave.sep (flip P) (flip Q) = N.wave.sep P Q := by
  have h : N.reverse.wave.form (-P.2.1) (-Q.2.1) = N.wave.form P.2.1 Q.2.1 := by
    have e : N.reverse.args₀ (-P.2.1) (-Q.2.1) = RayChart.flipArgs E F (N.args₀ P.2.1 Q.2.1) := by
      simp only [args₀, reverse, RayChart.flipArgs_apply, mul_neg, neg_div]
    change C.form A _ = C.form A _
    rw [e, RayChart.form_flip]
  simp only [WaveForm.sep, flip_apply, h]
  ring

theorem reverse_cone (hP : P.2.1 ∈ N.dom) : N.reverse.cone (flip P) (flip w) = N.cone P w := by
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hτ0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≠ 0 := by filter_upwards [self_mem_nhdsWithin] with τ h using (ne_of_gt h)
  have h1 := N.tendsto_wave_sep (D := fun _ => P) hP tendsto_const_nhds hτ hτ0 w
  have h2 := N.reverse.tendsto_wave_sep (D := fun _ => flip P) (N.reverse_mem_dom.2 hP) tendsto_const_nhds hτ hτ0
    (flip w)
  simp only [← map_smul, ← map_add, reverse_sep] at h2
  exact tendsto_nhds_unique h2 h1

/-- A direction for the reversed time, in the coordinates of the region. -/
theorem IsDirection.of_reverse (hP : P.2.1 ∈ N.dom) {f : ℝ × ℝ × F →L[ℝ] ℝ} (hf : N.reverse.IsDirection (flip P) f) :
    N.IsDirection P (-(f.comp (flip (F := F)).toContinuousLinearMap)) := by
  refine ⟨fun h => hf.ne_zero (ContinuousLinearMap.ext fun w => ?_), fun w hv hw => ?_⟩
  · have k := congrArg (fun f : ℝ × ℝ × F →L[ℝ] ℝ => f (flip w)) h
    simpa using k
  · have e : -flip w = (w.1, w.2.1, -w.2.2) := by simp
    have k := hf.nonpos (-flip w) (by rw [e]; exact hv) (by rw [cone_neg, N.reverse_cone hP]; exact hw)
    rw [map_neg] at k
    exact k

end Magnified

end PhysicalMemory
