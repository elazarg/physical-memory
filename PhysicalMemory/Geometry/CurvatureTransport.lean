module

public import PhysicalMemory.Geometry.Christoffel

/-!
# Transporting curvature across a change of coordinates

Differentiate the metric identity to obtain the transformation rule for
the Christoffel symbols. Differentiating that rule and alternating the
first two directions cancels the third derivatives of the coordinate
change. The resulting identity transports the curvature tensor.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g G : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → E} {x : E} {U V : Set E}

/-- The first derivative of the metric identity. -/
private theorem metric_transport_deriv (hg : DifferentiableAt ℝ g x)
    (hG : DifferentiableAt ℝ G (F x)) (hF : ContDiffAt ℝ 2 F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = G (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    (u v w : E) :
    fderiv ℝ g x u v w =
      G (F x) (fderiv ℝ F x v) (fderiv ℝ (fderiv ℝ F) x u w) +
      (G (F x) (fderiv ℝ (fderiv ℝ F) x u v) (fderiv ℝ F x w) +
        fderiv ℝ G (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w)) := by
  have hj := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hl := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hr := hG.hasFDerivAt.comp x (hF.differentiableAt two_ne_zero).hasFDerivAt
  have hd := (hr.clm_apply (hj.clm_apply (hasFDerivAt_const v x))).clm_apply
    (hj.clm_apply (hasFDerivAt_const w x))
  have he := hl.unique (hd.congr_of_eventuallyEq (h.mono fun y hy => hy v w))
  simpa using congrArg (fun L : E →L[ℝ] ℝ => L u) he

variable [FiniteDimensional ℝ E]

/-- The derivative preserves lengths, so is an isomorphism in equal dimensions. -/
private theorem surj_of_metric (hp : ∀ v, v ≠ 0 → 0 < g x v v)
    (h : ∀ u v, g x u v = G (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)) :
    Function.Surjective (fderiv ℝ F x) := by
  apply LinearMap.surjective_of_injective (f := (fderiv ℝ F x).toLinearMap)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have hpos := hp v hn
  rw [h v v, show fderiv ℝ F x v = 0 from hv, map_zero] at hpos
  exact hpos.false

/-- The Hessian is the difference of the two connection terms. -/
theorem christoffel_transport (hu : x ∈ U) (hv : F x ∈ V)
    (hg : LeviCivita g (christoffel g) U) (hG : LeviCivita G (christoffel G) V)
    (hF : ContDiffAt ℝ 2 F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = G (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    (u v : E) :
    fderiv ℝ F x (christoffel g x u v) =
      fderiv ℝ (fderiv ℝ F) x u v + christoffel G (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  have h0 := h.self_of_nhds
  have hd := metric_transport_deriv (hg.metric _ hu).differentiableAt (hG.metric _ hv).differentiableAt hF h
  have hs := hF.isSymmSndFDerivAt (by norm_num)
  have ht := hG.symm _ hv
  refine sub_eq_zero.mp (eq_zero_of_forall (hG.pos _ hv) fun w => ?_)
  obtain ⟨w, rfl⟩ := surj_of_metric (hg.pos _ hu) h0 w
  rw [ht, map_sub, sub_apply, map_add, add_apply, ← h0,
    apply_christoffel (hg.pos _ hu), apply_christoffel (hG.pos _ hv),
    hd, hd, hd, hs v u, hs w u, hs w v,
    ht (fderiv ℝ F x v), ht (fderiv ℝ F x u)]
  ring

section Connection

variable {Γ Δ : E → E →L[ℝ] E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
private theorem connection_transport_deriv (hd : DifferentiableAt ℝ Γ x)
    (hD : DifferentiableAt ℝ Δ (F x)) (hF : ContDiffAt ℝ 3 F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, fderiv ℝ F y (Γ y v w) =
      fderiv ℝ (fderiv ℝ F) y v w + Δ (F y) (fderiv ℝ F y v) (fderiv ℝ F y w))
    (u v w : E) :
    fderiv ℝ F x (fderiv ℝ Γ x u v w) + fderiv ℝ (fderiv ℝ F) x u (Γ x v w) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u v w +
      (Δ (F x) (fderiv ℝ F x v) (fderiv ℝ (fderiv ℝ F) x u w) +
      (Δ (F x) (fderiv ℝ (fderiv ℝ F) x u v) (fderiv ℝ F x w) +
       fderiv ℝ Δ (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w))) := by
  have h2 := hF.fderiv_right (m := 2) (by norm_num)
  have hj := (h2.differentiableAt two_ne_zero).hasFDerivAt
  have hh := ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dv := hasFDerivAt_const (𝕜 := ℝ) v x
  have dw := hasFDerivAt_const (𝕜 := ℝ) w x
  have hl := hj.clm_apply ((hd.hasFDerivAt.clm_apply dv).clm_apply dw)
  have hr := hD.hasFDerivAt.comp x (hF.differentiableAt (by norm_num)).hasFDerivAt
  have ha := ((hh.clm_apply dv).clm_apply dw).add
    ((hr.clm_apply (hj.clm_apply dv)).clm_apply (hj.clm_apply dw))
  have he := hl.unique (ha.congr_of_eventuallyEq (h.mono fun y hy => hy v w))
  simpa using congrArg (fun L : E →L[ℝ] E => L u) he

omit [FiniteDimensional ℝ E] in
/-- Alternating the derivative of the connection identity eliminates the third
derivatives of the map and gives the transformation rule for curvature. -/
theorem curv_transport_of_connection (hd : DifferentiableAt ℝ Γ x)
    (hD : DifferentiableAt ℝ Δ (F x)) (hF : ContDiffAt ℝ 3 F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w, fderiv ℝ F y (Γ y v w) =
      fderiv ℝ (fderiv ℝ F) y v w + Δ (F y) (fderiv ℝ F y v) (fderiv ℝ F y w))
    (u v w : E) :
    fderiv ℝ F x (curv Γ x u v w) =
      curv Δ (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have hs := hF.isSymmSndFDerivAt (by norm_num) v u
  have ht := (hF.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num) v u
  have he (a b : E) := eq_sub_of_add_eq (connection_transport_deriv hd hD hF h a b w)
  simp only [curv, map_add, map_sub, he, h.self_of_nhds, hs, ht]
  abel

end Connection

/-- A local isometry transports the curvature tensor. Positive definiteness
and equal dimension give the required surjectivity of the derivative. -/
theorem curv_transport (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 (F x))
    (hg : LeviCivita g (christoffel g) U) (hG : LeviCivita G (christoffel G) V)
    (hd : DifferentiableAt ℝ (christoffel g) x)
    (hD : DifferentiableAt ℝ (christoffel G) (F x)) (hF : ContDiffAt ℝ 3 F x)
    (h : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = G (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    (u v w : E) :
    fderiv ℝ F x (curv (christoffel g) x u v w) =
      curv (christoffel G) (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  refine curv_transport_of_connection hd hD hF ?_ u v w
  filter_upwards [hu, hF.continuousAt.preimage_mem_nhds hv,
    hF.eventually (by norm_num), h.eventually_nhds] with y hy hy' hFy h'
  exact christoffel_transport hy hy' hg hG (hFy.of_le (by norm_num)) h'

end PhysicalMemory
