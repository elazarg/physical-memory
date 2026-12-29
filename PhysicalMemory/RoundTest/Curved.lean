module

public import PhysicalMemory.RoundTest.Placement
public import PhysicalMemory.NormalCurvature
import PhysicalMemory.Geometry.Transport

/-!
# The 35 events near a point with unequal sectional curvatures

Read the two coefficients on perpendicular normal disks sharing one
axis. The conclusion is local and needs no compactness or completeness.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Filter Topology Metric Manifold Bundle
open scoped ContDiff

variable {X : Type} [MetricSpace X]

private theorem disk_gap {F : PlaneCoord → X} {K : ℝ} (H : NormalDisk F) (hs : Section F K)
    (a : ℝ) (ha : a^2 = 1) (y : Target) :
    Tendsto (fun r : ℝ => ((r * time y)^2 - dist (F (r*a,0)) (F (0,r*height y))^2) / r^4)
      (𝓝[>] 0) (𝓝 (K/3 * height y ^ 2)) := by
  obtain ⟨c,hc,h0,he⟩ := H.expand hs
  let d (r : ℝ) := (((0 : ℝ), (0 : ℝ)), r*a, r*height y)
  have hd : Tendsto d (𝓝[>] 0) (𝓝 0) :=
    ((by unfold d; fun_prop : Continuous d).tendsto' 0 0 (by simp [d])).mono_left nhdsWithin_le_nhds
  have ht := (hc.tendsto.comp hd).neg.mul_const (height y ^ 2)
  rw [h0, neg_div, neg_neg] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually he, self_mem_nhdsWithin] with r hr hp
  have hn : r ≠ 0 := ne_of_gt hp
  simp only [d, excess, PlaneCoord.sq, Prod.fst_sub, Prod.snd_sub, mul_zero, zero_add, sub_zero, zero_sub,
    neg_sq, mul_pow, ha, mul_one] at hr
  rw [eq_div_iff (pow_ne_zero 4 hn), mul_pow, time_sq]
  simp only [Function.comp_apply, d]
  linarith only [hr]

def e₁ : Vec := (1,0,0)
def e₂ : Vec := (0,1,0)
def e₃ : Vec := (0,0,1)

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] {p : X} (C : RayChart E p) (A : Vec →L[ℝ] E)

private def point (x : Vec) : X := (extChartAt 𝓘(ℝ,E) p).symm (C.expMap (A x))

omit [FiniteDimensional ℝ E] in
private theorem point_zero : point C A 0 = p := by
  rw [point, map_zero, C.expMap_zero]
  exact C.symm_coord C.center_mem

private theorem tangent (hA : ∀ x y, C.g (C.coord p) (A x) (A y) = dot x y) :
    Tangent (point C A) := by
  have hc : ContDiffAt ℝ 4 (fun x => C.expMap (A x)) 0 :=
    ContDiffAt.comp (g := C.expMap) (f := A) 0 (by rw [map_zero]; exact C.contDiffAt_expMap) (by fun_prop)
  constructor
  · have hs : ContDiffAt ℝ 4 C.sqDist (C.expMap (A 0), C.expMap (A 0)) := by
      rw [map_zero, C.expMap_zero]
      exact C.contDiffAt_sqDist
    exact hs.comp (f := fun z : Vec × Vec => (C.expMap (A z.1), C.expMap (A z.2))) 0
      ((hc.comp (f := Prod.fst) (0 : Vec × Vec) contDiffAt_fst).prodMk
       (hc.comp (f := Prod.snd) (0 : Vec × Vec) contDiffAt_snd))
  · intro v
    have hd : HasDerivAt (fun r : ℝ => C.expMap (r • A v)) (A v) 0 := by
      have h := (C.contDiffAt_expMap.differentiableAt (by norm_num)).hasFDerivAt
      rw [C.fderiv_expMap] at h
      have hr : HasDerivAt (fun r : ℝ => r • A v) (A v) 0 :=
        by simpa using (hasDerivAt_id (0:ℝ)).smul_const (A v)
      exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • A v) 0 (by simpa using h) hr
    have ht := C.tendsto_sq_dist C.center_mem (by rw [zero_smul, C.expMap_zero]) hd
    rw [hA] at ht
    simp only [point_zero]
    simp only [point, map_smul]
    exact ht.mono_left (nhdsGT_le_nhdsNE _)

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

private def curvature (g : E → E →L[ℝ] E →L[ℝ] ℝ) (a u v : E) : ℝ :=
  g a (curv (christoffel g) a u v v) u

private theorem square (hg : IsForm p C.g)
    (hA : ∀ x y, C.g (C.coord p) (A x) (A y) = dot x y) :
    Square (point C A) (curvature C.g (C.coord p) (A e₁) (A e₃) / 3)
      (curvature C.g (C.coord p) (A e₂) (A e₃) / 3) := by
  have part (w : Vec) (hw : dot w w = 1) (hd : dot w e₃ = 0) (a : ℝ) (ha : a^2 = 1) (y : Target) :
      Tendsto (fun r : ℝ => ((r * time y)^2 -
        dist (point C A (r • a • w)) (point C A (r • peak y))^2)/r^4) (𝓝[>] 0)
        (𝓝 (curvature C.g (C.coord p) (A w) (A e₃) / 3 * height y ^ 2)) := by
    have h₁ := (hA w w).trans hw
    have h₂ := (hA w e₃).trans hd
    have h₃ : C.g (C.coord p) (A e₃) (A e₃) = 1 := by rw [hA]; norm_num [dot, e₃]
    have h := disk_gap (C.normalDisk _ _ h₁ h₃ h₂) (C.disk_section hg _ _ h₁ h₃ h₂) a ha y
    have hp : peak y = height y • e₃ := by simp [peak, e₃]
    simpa only [point, hp, RayChart.disk, map_smul, zero_smul, zero_add, add_zero, smul_smul] using! h
  intro x y
  have h₁ := part e₁ (by norm_num [dot, e₁]) (by norm_num [dot, e₁, e₃])
  have h₂ := part e₂ (by norm_num [dot, e₂]) (by norm_num [dot, e₂, e₃])
  cases x with
  | x₁ => simpa [foot, sectionCoeff, e₁] using h₁ (-1) (by norm_num) y
  | x₂ => simpa [foot, sectionCoeff, e₁] using h₁ 1 (by norm_num) y
  | x₃ => simpa [foot, sectionCoeff, e₂] using h₂ 1 (by norm_num) y
  | x₄ => simpa [foot, sectionCoeff, e₂] using h₂ (-1) (by norm_num) y

end Chart

variable {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] {p : X}

/-- In one orthonormal triple the 13-plane has greater curvature than
the 23-plane. The chart metric and curvature convention are those of
`SectionalCurvature`. -/
def UnequalFrame (d : ℕ) {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)] (p : X) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  let a := extChartAt (𝓡 d) p p
  ∃ g : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ x v w, g x v w = inner ℝ (chartDeriv p x v) (chartDeriv p x w)) ∧
    ∃ A : Vec →L[ℝ] E, (∀ x y, g a (A x) (A y) = dot x y) ∧
    g a (curv (christoffel g) a (A e₂) (A e₃) (A e₃)) (A e₂) <
      g a (curv (christoffel g) a (A e₁) (A e₃) (A e₃)) (A e₁)

variable [IsManifold (𝓡 d) ∞ X] [IsRiemannianManifold (𝓡 d) X]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)]

theorem UnequalFrame.local_occurs (h : UnequalFrame d p) {U : Set X} (hU : U ∈ 𝓝 p) :
    OccursOver U before := by
  obtain ⟨C,hC⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  obtain ⟨g,hg,A,hA,hk⟩ := h
  have he : g = C.g := by ext x v w; rw [hg,hC.eq_inner]
  subst g
  apply occurs_near (tangent C A hA) (square C A hC hA) (div_lt_div_of_pos_right hk (by norm_num))
  have ht : ContinuousAt (point C A) 0 := by
    have h₁ : ContinuousAt (fun x => C.expMap (A x)) 0 :=
      ContinuousAt.comp (g := C.expMap) (f := A) (by rw [map_zero]; exact C.contDiffAt_expMap.continuousAt)
        A.continuous.continuousAt
    exact ContinuousAt.comp (g := (extChartAt (𝓡 d) p).symm) (f := fun x => C.expMap (A x))
      (by rw [map_zero, C.expMap_zero]; exact continuousAt_extChartAt_symm p) h₁
  exact ht.eventually_mem (by rw [point_zero]; exact hU)

theorem UnequalFrame.occurs (h : UnequalFrame d p) : OccursOver X before := by
  obtain ⟨t,x,he,hn⟩ := h.local_occurs (Filter.univ_mem : Set.univ ∈ 𝓝 p)
  exact ⟨t,fun i => (x i).val,he,hn⟩

end PhysicalMemory.RoundTest
