module

public import PhysicalMemory.Geometry.Compare
public import PhysicalMemory.Geometry.Inclusion

/-!
# Regions of plane waves force constant curvature

If every open set of events contains a region that is embedded in a plane wave, the space has constant curvature. This
is the last step of Proposition 9.1 of the geometry paper, without the tensors of Weyl and Cotton.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module ContDiff Bundle

section Definition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [MetricSpace X]
  [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- All sectional curvatures at the points of `U` are equal to `k`. At every point `q` of `U` the curvature tensor is
computed from the metric `g` in the chart at `q`, and close to `q` it is that of the constant curvature `k`. -/
def HasConstantCurvatureOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [MetricSpace X]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] (U : Set X)
    (k : ℝ) : Prop :=
  ∀ q ∈ U, ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ), (∀ x v w, g x v w = inner ℝ (chartDeriv q x v) (chartDeriv q x w)) →
    ∀ᶠ x in 𝓝 (extChartAt 𝓘(ℝ, E) q q), CurvatureAt g x k

/-- All sectional curvatures of `X` are equal to `k`. -/
def HasConstantCurvature (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [MetricSpace X]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] (k : ℝ) : Prop :=
  HasConstantCurvatureOn E X univ k

end Definition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type} [MetricSpace X]
  [ChartedSpace E X] {q q' : X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F]

namespace RayChart

/-- The size of a ball in which the statements on fields hold. -/
def IsFine (C : RayChart E q) (r : ℝ) : Prop := C.IsShort r ∧ ∀ (V : Set (ℝ × E)) (K : ℝ × E → ℝ × E), IsOpen V →
  (∀ z ∈ V, z.2 ∈ C.coord '' ball q r) → ContDiffOn ℝ 1 K V → C.IsLightField V K → IsConformal C.g V K

omit [FiniteDimensional ℝ E] in
theorem IsShort.mono {C : RayChart E q} {r r' : ℝ} (h : C.IsShort r) (h0 : 0 < r') (hr : r' ≤ r) : C.IsShort r' := by
  refine ⟨h0, hr.trans h.2.1, fun x hx y hy hxy => ?_⟩
  obtain ⟨σ, h1, h2, h3, h4, -⟩ := h.2.2 x (ball_subset_ball hr hx) y (ball_subset_ball hr hy) hxy
  refine ⟨σ, h1.mono (by linarith) (by linarith), fun s hs => h2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩, h3, h4, ?_⟩
  have := dist_triangle_right x y q
  rw [mem_ball] at hx hy
  linarith

theorem exists_isFine (C : RayChart E q) : ∃ r > 0, C.IsFine r := by
  obtain ⟨r₁, h1, h2, h3⟩ := C.exists_through
  obtain ⟨r₀, h4, h5⟩ := C.exists_isConformal
  have hr := lt_min h1 h4
  refine ⟨min r₁ r₀, hr, IsShort.mono ⟨h1, h2, h3⟩ hr (min_le_left _ _), fun V K hV hVr => h5 V K hV fun z hz => ?_⟩
  exact image_mono (ball_subset_ball (min_le_right _ _)) (hVr z hz)

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- The connection of the chart. -/
theorem leviCivita (C : RayChart E q) (hg : IsForm q C.g) :
    LeviCivita C.g (christoffel C.g) (ball (extChartAt 𝓘(ℝ, E) q q) C.R) :=
  leviCivita_christoffel isOpen_ball (hg.contDiffOn.mono C.subset) C.metric.symm fun _ hx _ hv => C.form_pos hx hv

theorem differentiableAt_christoffel (C : RayChart E q) (hg : IsForm q C.g) {x : E}
    (hx : x ∈ ball (extChartAt 𝓘(ℝ, E) q q) C.R) : DifferentiableAt ℝ (christoffel C.g) x :=
  ((contDiffOn_christoffel isOpen_ball (hg.contDiffOn.mono C.subset) fun _ hx _ hv => C.form_pos hx hv).contDiffAt
    (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)

end RayChart

namespace WaveMap

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [Nonempty X] {m : WaveForm F} {O : Set (ℝ × X)}
  {Ψ : ℝ × X → ℝ × ℝ × F}

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [ChartedSpace E X] [Nonempty X] [Nontrivial F] in
/-- Around each event there is a smaller region on which there are symmetries that vanish at the event, with
independent momenta. -/
theorem exists_symmetries (h : WaveMap m O Ψ) {a : ℝ × X} (ha : a ∈ O) : ∃ O' ⊆ O, a ∈ O' ∧ WaveMap m O' Ψ ∧
    ∃ (I : Fin (finrank ℝ F) → Set ℝ) (β : Fin (finrank ℝ F) → ℝ → F) (p : Fin (finrank ℝ F) → ℝ → F →L[ℝ] ℝ),
      (∀ i, m.JacobiField (I i) (β i) (p i)) ∧ (∀ i, ∀ a ∈ O', (Ψ a).2.1 ∈ I i) ∧ (∀ i, β i (Ψ a).2.1 = 0) ∧
      LinearIndependent ℝ fun i => p i (Ψ a).2.1 := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 m.isOpen_dom _ (h.mem a ha)
  set v := (Ψ a).2.1
  have hlo : v - ε / 2 ∈ m.dom := h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hhi : v + ε / 2 ∈ m.dom := h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hv : v ∈ Icc (v - ε / 2) (v + ε / 2) := ⟨by linarith, by linarith⟩
  have hfin : finrank ℝ (F →L[ℝ] ℝ) = finrank ℝ F := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq (K := ℝ) (V := F)
  let e := finBasisOfFinrankEq ℝ (F →L[ℝ] ℝ) hfin
  choose I β p k1 k2 k3 k4 using fun i => WaveForm.exists_jacobiField h.isOrder h.contDiffOn hlo hhi hv 0 (e i)
  have ho : IsOpen (O ∩ Ψ ⁻¹' {P | P.2.1 ∈ Ioo (v - ε / 2) (v + ε / 2)}) :=
    h.continuousOn.isOpen_inter_preimage h.isOpen
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun P : ℝ × ℝ × F => P.2.1))
  have hm : a ∈ O ∩ Ψ ⁻¹' {P | P.2.1 ∈ Ioo (v - ε / 2) (v + ε / 2)} :=
    ⟨ha, show v ∈ Ioo _ _ from ⟨by linarith, by linarith⟩⟩
  refine ⟨_, inter_subset_left, hm, h.mono ho inter_subset_left, I, β, p, k2,
    fun i b hb => k1 i (Ioo_subset_Icc_self hb.2), k3, ?_⟩
  have : (fun i => p i v) = e := funext k4
  rw [this]; exact e.linearIndependent

/-- The curvature is constant close to a place in the region. -/
theorem exists_curvature (h : WaveMap m O Ψ) (hd : finrank ℝ E = finrank ℝ F + 1) (C : RayChart E q)
    (hg : IsForm q C.g) {r : ℝ} (hC : C.IsFine r) (hO : ∀ a ∈ O, a.2 ∈ ball q r) {a : ℝ × X} (ha : a ∈ O) :
    ∃ ρ > 0, ∃ k, ball (C.coord a.2) ρ ⊆ ball (extChartAt 𝓘(ℝ, E) q q) C.R ∧
      ∀ x ∈ ball (C.coord a.2) ρ, CurvatureAt C.g x k := by
  obtain ⟨O', hO', ha', h', I, β, p, k1, k2, k3, k4⟩ := h.exists_symmetries ha
  have hOr : ∀ a ∈ O', a.2 ∈ ball q r := fun a ha => hO a (hO' ha)
  have hbig : ∀ a ∈ O', a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.1.2.1 (hOr a ha)
  have hx := (C.near _ (hbig a ha')).2
  have hgs := hg.contDiffOn.mono C.subset
  have hK := fun i => h'.isConformal_pullField C hC.1 hOr hd hC.2 hOr (k1 i) (k2 i) (-(p i (Ψ a).2.1 (Ψ a).2.2))
  have hli := h'.linearIndependent_pullField C hC.1 hOr hd ha' hC.2 hOr k1 k2 k3 k4
  exact exists_ball_curvature (m := finrank ℝ F) isOpen_ball (C.leviCivita hg)
    (fun x hx => (((hgs.fderiv_of_isOpen isOpen_ball (m := 1) (by simp)).contDiffAt
      (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero))
    (fun x hx => C.differentiableAt_christoffel hg hx) finrank_pos hd (t₀ := a.1) hx
    ((C.isOpen_event h'.isOpen hbig).mem_nhds ⟨a, ha', rfl⟩) hK hli

/-- The curvatures in two charts agree. -/
theorem curvature_eq (h : WaveMap m O Ψ) (hd : finrank ℝ E = finrank ℝ F + 1) (C : RayChart E q)
    (hg : IsForm q C.g) {r : ℝ} (hC : C.IsFine r) (hO : ∀ a ∈ O, a.2 ∈ ball q r) (C' : RayChart E q')
    (hg' : IsForm q' C'.g) {r' : ℝ} (hC' : C'.IsFine r') (hO' : ∀ a ∈ O, a.2 ∈ ball q' r') {a : ℝ × X} (ha : a ∈ O)
    {k k' : ℝ} (hk : ∀ᶠ x in 𝓝 (C.coord a.2), CurvatureAt C.g x k)
    (hk' : ∀ᶠ x in 𝓝 (C'.coord a.2), CurvatureAt C'.g x k') : k = k' := by
  have hc : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨O₁, hO₁, ha₁, h₁, I, β, p, k1, k2, k3, k4⟩ := h.exists_symmetries ha
  have hF : 0 < finrank ℝ F := finrank_pos
  have h2E : Planar E := planar_of_finrank (by omega)
  let i : Fin (finrank ℝ F) := ⟨0, hF⟩
  let κ := -(p i (Ψ a).2.1 (Ψ a).2.2)
  -- the field in a chart, with its box
  have side : ∀ {q : X} (C : RayChart E q) (_ : IsForm q C.g) {r : ℝ} (_ : C.IsFine r) (_ : ∀ a ∈ O, a.2 ∈ ball q r)
      {k : ℝ} (_ : ∀ᶠ x in 𝓝 (C.coord a.2), CurvatureAt C.g x k), ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        IsConformal C.g (Ioo (a.1 - ρ) (a.1 + ρ) ×ˢ ball (C.coord a.2) ρ) (pullField C O₁ Ψ (β i) (p i) κ) ∧
        (∀ s ∈ Ioo (a.1 - ρ) (a.1 + ρ), ∀ x, x ∈ ball q C.r → C.coord x ∈ ball (C.coord a.2) ρ →
          (pullField C O₁ Ψ (β i) (p i) κ (s, C.coord x)).1 = pullTime O₁ Ψ (β i) (p i) κ (s, x)) ∧
        (averages (ρ / 8) (pullField C O₁ Ψ (β i) (p i) κ) 1 (a.1, C.coord a.2)).2 ≠ 0 ∧
        LeviCivita C.g (christoffel C.g) (ball (C.coord a.2) ρ) ∧
        (∃ c, ∀ x ∈ ball (C.coord a.2) ρ, (averages (ρ / 8) (pullField C O₁ Ψ (β i) (p i) κ) 2 (a.1, x)).1 +
          k * (averages (ρ / 8) (pullField C O₁ Ψ (β i) (p i) κ) 0 (a.1, x)).1 = c) ∧
        a.2 ∈ ball q C.r := by
    intro q C hg r hC hO k hk
    have hOr : ∀ a ∈ O₁, a.2 ∈ ball q r := fun a ha => hO a (hO₁ ha)
    have hbig : ∀ a ∈ O₁, a.2 ∈ ball q C.r := fun a ha => ball_subset_ball hC.1.2.1 (hOr a ha)
    have hx := (C.near _ (hbig a ha₁)).2
    have hK := h₁.isConformal_pullField C hC.1 hOr hd hC.2 hOr (k1 i) (k2 i) κ
    have h0 := (h₁.linearIndependent_pullField C hC.1 hOr hd ha₁ hC.2 hOr k1 k2 k3 k4).ne_zero i
    obtain ⟨ρ₁, l1, l2⟩ := exists_box ((C.isOpen_event h₁.isOpen hbig).mem_nhds ⟨a, ha₁, rfl⟩) hK h0
    obtain ⟨ρ₂, l3, l4⟩ := Metric.eventually_nhds_iff_ball.1 (hk.and (isOpen_ball.eventually_mem hx))
    refine ⟨min ρ₁ ρ₂, lt_min l1 l3, fun ρ hρ hρr => ?_⟩
    obtain ⟨l5, l6⟩ := l2 ρ hρ (hρr.trans (min_le_left _ _))
    have l7 : ∀ x ∈ ball (C.coord a.2) ρ, _ := fun x hx => l4 x (ball_subset_ball (hρr.trans (min_le_right _ _)) hx)
    have hL := C.leviCivita hg
    have hL' : LeviCivita C.g (christoffel C.g) (ball (C.coord a.2) ρ) :=
      ⟨fun x hx => hL.symm x (l7 x hx).2, fun x hx => hL.pos x (l7 x hx).2, fun x hx => hL.torsion x (l7 x hx).2,
        fun x hx => hL.metric x (l7 x hx).2, fun x hx => hL.compatible x (l7 x hx).2⟩
    refine ⟨hK.mono l5, fun s hs x hx hx' => ?_, l6, hL', ?_, hbig a ha₁⟩
    · obtain ⟨b, hb, e⟩ := l5 (mk_mem_prod hs hx')
      have e1 : b = (s, x) := by
        obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e
        exact Prod.ext e2 (C.coord_inj (hbig b hb) hx e3)
      rw [← e, e1]
      exact h₁.pullField_fst C hC.1 hOr hd (e1 ▸ hb) _ _ _
    · exact (isChain_averages (ε := ρ / 8) (by positivity) isOpen_ball (hK.mono l5)).exists_eq_const hL' h2E isOpen_Ioo
        isOpen_ball (convex_ball _ _).isPreconnected ⟨by linarith, by linarith⟩
        (fun x hx => C.differentiableAt_christoffel hg (l7 x hx).2) fun x hx => (l7 x hx).1
  obtain ⟨ρ₁, m1, m2⟩ := side C hg hC hO hk
  obtain ⟨ρ₂, m3, m4⟩ := side C' hg' hC' hO' hk'
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min m1 m3
  obtain ⟨n1, n2, n3, n4, ⟨c, n5⟩, n6⟩ := m2 ρ hρ (min_le_left _ _)
  obtain ⟨n1', n2', -, -, ⟨c', n5'⟩, n6'⟩ := m4 ρ hρ (min_le_right _ _)
  by_contra hne
  set K := pullField C O₁ Ψ (β i) (p i) κ
  set K' := pullField C' O₁ Ψ (β i) (p i) κ
  have ht : a.1 ∈ Ioo (a.1 - ρ) (a.1 + ρ - 4 * (ρ / 8)) := ⟨by linarith, by linarith⟩
  -- the same place in the two charts
  have hx := (C.near _ n6).2
  have hs : ContinuousAt (extChartAt 𝓘(ℝ, E) q).symm (C.coord a.2) :=
    (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds (C.subset hx))
  have hs0 : (extChartAt 𝓘(ℝ, E) q).symm (C.coord a.2) = a.2 := C.symm_coord n6
  have hc' : ContinuousAt C'.coord a.2 := C'.continuousOn_coord.continuousAt (isOpen_ball.mem_nhds n6')
  have hev : ∀ᶠ y in 𝓝 (C.coord a.2), (averages (ρ / 8) K 0 (a.1, y)).1 = (c - c') / (k - k') := by
    have hs1 : Tendsto (extChartAt 𝓘(ℝ, E) q).symm (𝓝 (C.coord a.2)) (𝓝 a.2) := by
      have := hs.tendsto; rwa [hs0] at this
    filter_upwards [ball_mem_nhds _ hρ, isOpen_ball.mem_nhds hx, hs1.eventually (isOpen_ball.eventually_mem n6),
      hs1.eventually (isOpen_ball.eventually_mem n6'), (hc'.tendsto.comp hs1).eventually (ball_mem_nhds _ hρ)]
      with y d1 d2 d3 d4 d5
    set x := (extChartAt 𝓘(ℝ, E) q).symm y
    have hxy : C.coord x = y := (extChartAt 𝓘(ℝ, E) q).right_inv (C.subset d2)
    have d5 : C'.coord x ∈ ball (C'.coord a.2) ρ := d5
    have heq : ∀ s ∈ Ioo (a.1 - ρ) (a.1 + ρ), (K (s, y)).1 = (K' (s, C'.coord x)).1 := fun s hs => by
      rw [← hxy, n2 s hs x d3 (by rw [hxy]; exact d1), n2' s hs x d4 d5]
    have e : ∀ j ≤ 4, _ := fun j hj => averages_fst_eq (ε := ρ / 8) (by positivity) isOpen_ball isOpen_ball
      n1.contDiffOn n1'.contDiffOn d1 d5 heq hj ht
    have e1 := n5 y d1
    have e2 := n5' _ d5
    rw [← e 0 (by omega), ← e 2 (by omega)] at e2
    rw [eq_div_iff (sub_ne_zero.2 hne)]
    linarith
  have hchain := isChain_averages (ε := ρ / 8) (by positivity) isOpen_ball n1
  have hder := hchain.hasFDerivAt_fst n4 isOpen_Ioo isOpen_ball (j := 0) (by omega) ht (mem_ball_self hρ)
  have hzero := hder.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hev)
  refine n3 (by_contra fun k0 => (n4.pos _ (mem_ball_self hρ) _ k0).ne' ?_)
  rw [hzero, zero_apply]

end WaveMap

end PhysicalMemory
