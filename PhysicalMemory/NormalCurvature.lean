module

public import PhysicalMemory.RadialJet
public import PhysicalMemory.NormalMetric
public import PhysicalMemory.JetPolar
public import PhysicalMemory.SecondLimit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The transverse length coefficient of an exponential map

Along the geodesic with initial velocity u, differentiate the squared
length of the vector obtained by applying the derivative of the exponential
map to v. Its covariant derivative vanishes at the origin. Its next
derivative is R(u,v)u/3 by the polarized geodesic equation.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory.RayChart

open Set Filter Topology Metric Manifold Bundle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {q : X} (C : RayChart E q)
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [FiniteDimensional ℝ E] in
private theorem curve {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    {u : E} {t : ℝ} (h : DifferentiableAt ℝ f (t • u)) :
    HasDerivAt (fun s : ℝ => f (s • u)) (fderiv ℝ f (t • u) u) t :=
  h.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun s : ℝ => s • u) u t from
    by simpa using (hasDerivAt_id t).smul_const u)

private noncomputable def transverseVec (u v : E) (t : ℝ) : E :=
  fderiv ℝ C.expMap (t • u) v

private noncomputable def change (u v : E) (t : ℝ) : E :=
  fderiv ℝ (fderiv ℝ C.expMap) (t • u) u v +
    christoffel C.g (C.expMap (t • u)) (C.transverseVec u u t) (C.transverseVec u v t)

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
private theorem transverseVec_zero (u v : E) : C.transverseVec u v 0 = v := by
  simp [transverseVec, C.fderiv_expMap]

private theorem exp_mixed (hg : IsForm q C.g) (u v : E) :
    fderiv ℝ (fderiv ℝ C.expMap) 0 u v = -christoffel C.g (C.coord q) u v :=
  jet_polar_two C.contDiffAt_expMap ((C.leviCivita hg).torsion _ C.center_mem_ball) C.expMap_second u v

private theorem change_zero (hg : IsForm q C.g) (u v : E) : C.change u v 0 = 0 := by
  simp [change, transverseVec_zero, C.exp_mixed hg, C.expMap_zero]

private theorem field_deriv (hg : IsForm q C.g) (u v : E) :
    HasDerivAt (C.transverseVec u v) (-christoffel C.g (C.coord q) u v) 0 := by
  have hd : ContDiffAt ℝ 4 C.expMap ((0 : ℝ) • u) := by rw [zero_smul]; exact C.contDiffAt_expMap
  have hh := curve ((hd.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num))
  simpa only [transverseVec, zero_smul, C.exp_mixed hg, map_zero, add_zero] using!
    hh.clm_apply (hasDerivAt_const (0 : ℝ) v)

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
private theorem base_deriv (u : E) : HasDerivAt (fun t : ℝ => C.expMap (t • u)) u 0 := by
  have hd : ContDiffAt ℝ 4 C.expMap ((0 : ℝ) • u) := by rw [zero_smul]; exact C.contDiffAt_expMap
  simpa [C.fderiv_expMap] using curve (hd.differentiableAt (by norm_num))

private theorem change_deriv (hg : IsForm q C.g) (u v : E) :
    HasDerivAt (C.change u v)
      ((1/3 : ℝ) • curv (christoffel C.g) (C.coord q) u v u) 0 := by
  let Γ := christoffel C.g
  let a := C.coord q
  have hg' : DifferentiableAt ℝ Γ a := C.differentiableAt_christoffel hg C.center_mem_ball
  have hΓ : HasDerivAt (fun t : ℝ => Γ (C.expMap (t • u))) (fderiv ℝ Γ a u) 0 := by
    have hd : DifferentiableAt ℝ Γ (C.expMap ((0:ℝ) • u)) := by
      rw [zero_smul, C.expMap_zero]
      exact hg'
    simpa [a, Function.comp_def, C.expMap_zero] using hd.hasFDerivAt.comp_hasDerivAt 0 (C.base_deriv u)
  have hd : ContDiffAt ℝ 4 C.expMap ((0 : ℝ) • u) := by rw [zero_smul]; exact C.contDiffAt_expMap
  have hd2 := (hd.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hleft := ((curve (hd2.differentiableAt (by norm_num))).clm_apply
    (hasDerivAt_const (0 : ℝ) u)).clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hright := (hΓ.clm_apply (C.field_deriv hg u u)).clm_apply (C.field_deriv hg u v)
  have hs : ∀ v w, christoffel C.g (C.coord q) v w = christoffel C.g (C.coord q) w v :=
    (C.leviCivita hg).torsion _ C.center_mem_ball
  have hs' := fderiv_bilinear_symm hg' (by
    filter_upwards [isOpen_ball.mem_nhds C.center_mem_ball] with p hp
    exact (C.leviCivita hg).torsion p hp)
  have h₃ := jet_polar_three C.contDiffAt_expMap hs hs' (C.expMap_third hg) u v
  refine (hleft.add hright).congr_deriv ?_
  simp only [Γ, a, zero_smul, C.expMap_zero, transverseVec_zero, map_zero, add_zero, add_apply,
    map_neg, neg_apply, curv, hs (christoffel C.g (C.coord q) u u) v, hs v u, hs' u v u]
  linear_combination (norm := module) (1/3 : ℝ) • h₃

private theorem metric_deriv (hg : IsForm q C.g) (u v : E) : ∀ᶠ t in 𝓝 (0 : ℝ),
    HasDerivAt (fun s => C.g (C.expMap (s • u)) (C.transverseVec u v s) (C.transverseVec u v s))
      (2 * C.g (C.expMap (t • u)) (C.change u v t) (C.transverseVec u v t)) t := by
  have h0 : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := u)) : Continuous (fun t : ℝ => t • u)).tendsto 0
  have h1 := (C.base_deriv u).continuousAt.tendsto
  rw [zero_smul, C.expMap_zero] at h1
  filter_upwards [h0.eventually (C.contDiffAt_expMap.eventually (by simp)),
    h1.eventually (isOpen_ball.mem_nhds C.center_mem_ball)] with t hd ht
  have h := C.leviCivita hg
  have d := (h.metric _ ht).comp_hasDerivAt t (curve (hd.differentiableAt (by norm_num)))
  have w := (curve ((hd.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num))).clm_apply
    (hasDerivAt_const t v)
  refine ((d.clm_apply w).clm_apply w).congr_deriv ?_
  simp only [change, transverseVec, map_zero, add_zero, add_apply, h.compatible _ ht, map_add, Function.comp_apply]
  rw [h.symm _ ht (fderiv ℝ C.expMap (t • u) v), h.symm _ ht (fderiv ℝ C.expMap (t • u) v)]
  ring

/-- The coefficient of the squared-distance defect on a normal disk is the
sectional curvature of its tangent plane with the convention R(u,v)v. -/
theorem disk_section (hg : IsForm q C.g) (u v : E)
    (hu : C.g (C.coord q) u u = 1) (hv : C.g (C.coord q) v v = 1)
    (huv : C.g (C.coord q) u v = 0) :
    Section (C.disk u v) (C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v v) u) := by
  obtain ⟨K,hK⟩ := (C.normalDisk u v hu hv huv).exists_section
  have hc : C.expMap ((0:ℝ) • u) ∈ ball (C.coord q) C.R := by
    rw [zero_smul, C.expMap_zero]
    exact C.center_mem_ball
  have h := C.leviCivita hg
  have dd := (h.metric _ hc).comp_hasDerivAt (0:ℝ) (C.base_deriv u)
  have ds := ((dd.clm_apply (C.change_deriv hg u v)).clm_apply (C.field_deriv hg u v)).const_mul (2:ℝ)
  have lim := second_limit (C.metric_deriv hg u v) ds (by simp [C.change_zero hg])
  simp only [Function.comp_apply, zero_smul, C.expMap_zero, C.transverseVec_zero,
    C.change_zero hg, map_zero, zero_apply, add_zero, zero_add, map_smul, smul_apply,
    smul_eq_mul, hv] at lim
  have eq := tendsto_nhds_unique lim (C.tendsto_normal_metric u v hu hv huv hK)
  have skew := h.skew isOpen_ball C.center_mem_ball
    (((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (C.differentiableAt_christoffel hg C.center_mem_ball) u v u v
  have symm := h.symm _ C.center_mem_ball u (curv (christoffel C.g) (C.coord q) u v v)
  rw [show C.g (C.coord q) (curv (christoffel C.g) (C.coord q) u v v) u = K by
    linarith! only [eq,skew,symm]]
  exact hK

end PhysicalMemory.RayChart
