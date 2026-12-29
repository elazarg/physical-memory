module

public import PhysicalMemory.RoundTest.Isotropy
public import PhysicalMemory.SectionChange

/-!
# Absence of the order forces constant curvature

Transport the sectional curvature identity to each point of a small
chart, apply Schur's theorem there, then use connectedness. The space
need not be closed or complete.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Metric Filter Topology Manifold Bundle
open scoped ContDiff

variable {d : ℕ} {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 d) x)]
  [IsManifold (𝓡 d) ∞ X] [IsRiemannianManifold (𝓡 d) X]
  [IsContMDiffRiemannianBundle (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : X => TangentSpace (𝓡 d) x)]

namespace SectionalCurvature

private theorem tensor_at {q p : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q) (hC : IsForm q C.g)
    (hp : p ∈ ball q C.r) {k : ℝ} (hk : ∀ K, SectionalCurvature d p K → K = k) :
    CurvatureAt C.g (C.coord p) k := by
  have ha := (C.near p hp).2
  refine (C.leviCivita hC).curvatureAt_of_sections isOpen_ball ha
    (((C.contDiffOn.contDiffAt (isOpen_ball.mem_nhds ha)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero) (C.differentiableAt_christoffel hC ha) ?_
  intro u v
  obtain ⟨D,hD⟩ := exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) p
  simp only [(C.toChart_pullback D hp D.center_mem).self_of_nhds, C.toChart_curv D hC hD hp D.center_mem,
    C.toChart_coord D hp]
  let L := fderiv ℝ (C.toChart D) (C.coord p)
  have h₁ := (bound_center_iff 1 k D hD).mp (fun K hK => by rw [hk K hK, one_mul]) (L u) (L v)
  have h₂ := (bound_center_iff (-1) (-k) D hD).mp (fun K hK => by rw [hk K hK, neg_one_mul]) (L u) (L v)
  unfold L at h₁ h₂
  linarith only [h₁,h₂]

private theorem chart {q : X} (C : RayChart (EuclideanSpace ℝ (Fin d)) q) (hC : IsForm q C.g)
    (hd : 3 ≤ d) {k : X → ℝ} (hk : ∀ p K, SectionalCurvature d p K → K = k p) :
    (∀ᶠ p in 𝓝 q, k p = k q) ∧ ∀ᶠ x in 𝓝 (C.coord q), CurvatureAt C.g x (k q) := by
  let φ := (extChartAt (𝓡 d) q).symm
  have ht : Tendsto φ (𝓝 (C.coord q)) (𝓝 q) := C.inverse_tendsto C.center_mem
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp
    ((ht.eventually_mem (isOpen_ball.mem_nhds C.center_mem)).and (isOpen_ball.eventually_mem C.center_mem_ball))
  have hg := hC.contDiffOn.mono (fun x hx => C.subset (hb x hx).2)
  have hc := leviCivita_christoffel isOpen_ball hg
    (fun x hx => C.metric.symm x (hb x hx).2) (fun x hx _ hv => C.form_pos (hb x hx).2 hv)
  have he (x) (hx : x ∈ ball (C.coord q) r) : CurvatureAt C.g x (k (φ x)) := by
    have e : C.coord (φ x) = x := (extChartAt (𝓡 d) q).right_inv (C.subset (hb x hx).2)
    have htensor := tensor_at C hC (hb x hx).1 (hk (φ x))
    rwa [e] at htensor
  obtain ⟨c,hc'⟩ := hc.schur (k := fun x => k (φ x)) (by simpa using hd) isOpen_ball
    (convex_ball _ _).isPreconnected hg he
  have eq : k q = c := by
    simpa only [φ, C.symm_coord C.center_mem] using hc' (C.coord q) (mem_ball_self hr)
  constructor
  · have ht' : ContinuousAt C.coord q := continuousAt_extChartAt q
    filter_upwards [ht'.eventually_mem (ball_mem_nhds _ hr), isOpen_ball.eventually_mem C.center_mem] with p hx hp
    simpa only [φ, C.symm_coord hp, eq] using hc' (C.coord p) hx
  · filter_upwards [ball_mem_nhds _ hr] with x hx
    rw [eq, ← hc' x hx]
    exact he x hx

/-- Schur's theorem for the sectional curvature convention of the geometry library. -/
theorem schur [ConnectedSpace X] (hd : 3 ≤ d)
    (h : ∀ p : X, ∀ K L, SectionalCurvature d p K → SectionalCurvature d p L → K = L) :
    ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin d)) X k := by
  choose k hk using fun p : X => SectionalCurvature.exists (d := d) (by omega) p
  choose C hC using fun q : X => exists_rayChart_local (E := EuclideanSpace ℝ (Fin d)) q
  have hloc (q) := chart (C q) (hC q) hd (k := k) (fun p K hK => h p K _ hK (hk p))
  have hl : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq k).mpr fun q => (hloc q).1
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  refine ⟨k p, fun q _ g hg => ?_⟩
  have he : g = (C q).g := by ext x u v; rw [hg,(hC q).eq_inner]
  rw [he, hl.apply_eq_of_preconnectedSpace p q]
  exact (hloc q).2

end SectionalCurvature

namespace RoundTest

/-- One missing order forces constant sectional curvature in every dimension at least three. -/
theorem constant_of_missing [ConnectedSpace X] (hd : 3 ≤ d) (h : ¬ OccursOver X before) :
    ∃ k, HasConstantCurvature (EuclideanSpace ℝ (Fin d)) X k := by
  refine SectionalCurvature.schur hd fun p K L hK hL => ?_
  by_contra hn
  exact h (unequal_frame hd hK hL hn).occurs

end RoundTest
end PhysicalMemory
