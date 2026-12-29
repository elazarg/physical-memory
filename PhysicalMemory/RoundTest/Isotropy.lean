module

public import PhysicalMemory.RoundTest.Curved
public import PhysicalMemory.SectionTests
public import PhysicalMemory.Geometry.Schur

/-!
# Choosing the frame

If the test fails locally, two perpendicular planes through a common
axis have equal sectional curvature. Polarization removes the
perpendicularity condition. To compare arbitrary planes, bridge their
axes by a common perpendicular.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

noncomputable section

namespace PhysicalMemory.RoundTest

open Module Metric Manifold Bundle Topology
open scoped ContDiff

section Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {Γ : E → E →L[ℝ] E →L[ℝ] E} {a : E}

private def axes (u v w : E) : Vec →L[ℝ] E where
  toFun p := p.1 • u + p.2.1 • v + p.2.2 • w
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; module
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; module
  cont := by fun_prop

private theorem axes_inner (hs : ∀ x y, B x y = B y x) {u v w : E}
    (hu : B u u = 1) (hv : B v v = 1) (hw : B w w = 1)
    (huv : B u v = 0) (huw : B u w = 0) (hvw : B v w = 0) (x y : Vec) :
    B (axes u v w x) (axes u v w y) = dot x y := by
  simp [axes, dot, hu, hv, hw, huv, huw, hvw, hs v u, hs w u, hs w v]

/-- Rotate normalized orthogonal vectors by 45 degrees to kill the mixed term. -/
private theorem polar {v : E} (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x)
    (h : ∀ u w, B u u = 1 → B w w = 1 → B u w = 0 → B u v = 0 → B w v = 0 →
      B (curv Γ a u v v) u = B (curv Γ a w v v) w)
    {x y : E} (hx : B x v = 0) (hy : B y v = 0) (hxy : B x y = 0) :
    B (curv Γ a x v v) y + B (curv Γ a y v v) x = 0 := by
  by_cases hz : x = 0
  · simp [hz, curv]
  by_cases hz' : y = 0
  · simp [hz', curv]
  obtain ⟨b,hb,hb'⟩ := exists_unit hp hz
  obtain ⟨c,hc,hc'⟩ := exists_unit hp hz'
  have he : B (b • x) (c • y) = 0 := by simp [hxy]
  have he' := (hs _ _).trans he
  have hu : B (b • x + c • y) (b • x + c • y) = 2 := by
    simp only [map_add, add_apply, he, he', hb', hc']; norm_num
  have hw : B (b • x - c • y) (b • x - c • y) = 2 := by
    simp only [map_sub, sub_apply, he, he', hb', hc']; norm_num
  have hn : b • x + c • y ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  obtain ⟨d,hd,hd'⟩ := exists_unit hp hn
  have hw' : B (d • (b • x - c • y)) (d • (b • x - c • y)) = 1 := by
    simpa only [map_smul, smul_apply, smul_eq_mul, hu, hw] using hd'
  have ho : B (b • x + c • y) (b • x - c • y) = 0 := by
    simp only [map_add, map_sub, add_apply, he, he', hb', hc']; norm_num
  have hr := h _ _ hd' hw' (by simp only [map_smul, smul_apply, ho, smul_zero])
    (by simp [hx,hy]) (by simp [hx,hy])
  apply mul_left_cancel₀ (show 2*d^2*b*c ≠ 0 by positivity)
  rw [mul_zero]
  simp only [curv, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul] at hr ⊢
  linear_combination hr

private theorem common_axis {v : E} (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x)
    (h : ∀ u w, B u u = 1 → B w w = 1 → B u w = 0 → B u v = 0 → B w v = 0 →
      B (curv Γ a u v v) u = B (curv Γ a w v v) w)
    {x y : E} (hx : B x x = 1) (hy : B y y = 1) (hxv : B x v = 0) (hyv : B y v = 0) :
    B (curv Γ a x v v) x = B (curv Γ a y v v) y := by
  have he : B (x+y) (x-y) = 0 := by
    simp only [map_add, map_sub, add_apply, hs y x, hx, hy]; ring
  have hm := polar hs hp h (by simp [hxv,hyv]) (by simp [hxv,hyv]) he
  simp only [curv, map_add, map_sub, add_apply, sub_apply] at hm ⊢
  linarith only [hm]

end Algebra

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
  [IsManifold (𝓡 d) ∞ X] [IsRiemannianManifold (𝓡 d) X]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)]
  {p : X} {K L : ℝ}

theorem unequal_frame (hd : 3 ≤ d) (hK : SectionalCurvature d p K) (hL : SectionalCurvature d p L)
    (hne : K ≠ L) : UnequalFrame d p := by
  obtain ⟨C,hC⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  let E := EuclideanSpace ℝ (Fin d)
  let a := C.coord p
  let B := C.g a
  let Γ := christoffel C.g
  let Q (x y : E) := B (curv Γ a x y y) x
  have lc := C.leviCivita hC
  have hs : ∀ x y, B x y = B y x := lc.symm _ C.center_mem_ball
  have hp : ∀ x ≠ 0, 0 < B x x := lc.pos _ C.center_mem_ball
  have swap (x y : E) : Q x y = Q y x := by
    have h := lc.skew isOpen_ball C.center_mem_ball
      (((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds C.center_mem_ball)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (C.differentiableAt_christoffel hC C.center_mem_ball) x y y x
    change Q x y = -B y (curv Γ a x y x) at h
    rw [h, hs y]
    unfold Q
    rw [curv_swap Γ a y x x, map_neg, neg_apply]
  have pair {k : ℝ} (hk : SectionalCurvature d p k) :
      ∃ x y, B x x = 1 ∧ B y y = 1 ∧ B x y = 0 ∧ Q x y = k := by
    obtain ⟨g,hg,x,y,hx,hy,hxy,hk⟩ := hk
    have he : g = C.g := by ext x u v; rw [hg,hC.eq_inner]
    subst g
    exact ⟨x,y,hx,hy,hxy,hk⟩
  by_contra hn
  have le {u v w : E} (hu : B u u = 1) (hv : B v v = 1) (hw : B w w = 1)
      (huv : B u v = 0) (huw : B u w = 0) (hvw : B v w = 0) : Q u w ≤ Q v w := by
    by_contra! h
    apply hn
    refine ⟨C.g,hC.eq_inner,axes u v w,axes_inner hs hu hv hw huv huw hvw,?_⟩
    simpa [axes,e₁,e₂,e₃] using! h
  have same {x y v : E} (hx : B x x = 1) (hy : B y y = 1) (hv : B v v = 1)
      (hxv : B x v = 0) (hyv : B y v = 0) : Q x v = Q y v := by
    refine common_axis hs hp ?_ hx hy hxv hyv
    intro u w hu hw huw huv hwv
    exact le_antisymm (le hu hw hv huw huv hwv) (le hw hu hv ((hs _ _).trans huw) hwv huv)
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := pair hK
  obtain ⟨z,t,hz,ht,hzt,rfl⟩ := pair hL
  obtain ⟨w,hw,hyw,htw⟩ := exists_common_orthogonal (by simpa [E] using hd) hp y t
  apply hne
  calc
    Q x y = Q w y := same hx hw hy hxy ((hs _ _).trans hyw)
    _ = Q y w := swap _ _
    _ = Q t w := same hy ht hw hyw htw
    _ = Q w t := swap _ _
    _ = Q z t := same hw hz ht ((hs _ _).trans htw) hzt

theorem local_of_unequal (hd : 3 ≤ d) (hK : SectionalCurvature d p K) (hL : SectionalCurvature d p L)
    (hne : K ≠ L) {U : Set X} (hU : U ∈ 𝓝 p) : OccursOver U before :=
  (unequal_frame hd hK hL hne).local_occurs hU

end PhysicalMemory.RoundTest
