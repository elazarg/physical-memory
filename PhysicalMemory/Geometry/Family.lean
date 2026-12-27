module

public import PhysicalMemory.Geometry.Regular

/-!
# Families of isomorphisms and their velocities

A family of automorphisms of the order that starts with the identity has a velocity at each event. We write it in the
chart of the place of the event. The velocities form a vector space: composition of the families adds them.
-/

set_option maxSynthPendingDepth 3

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Module
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The model of the events. -/
noncomputable abbrev 𝓔 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)

theorem hasDerivAt_pair {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F} {g : ℝ → G} {f' : F} {g' : G} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := hf.prodMk hg

theorem hasDerivAt_fst' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F × G} {f' : F × G} {t : ℝ} (hf : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ F G).hasFDerivAt.comp_hasDerivAt t hf

theorem hasDerivAt_snd' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F × G} {f' : F × G} {t : ℝ} (hf : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp_hasDerivAt t hf

theorem hasDerivAt_sub' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {f' g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) : HasDerivAt (fun s => f s - g s) (f' - g') t := hf.sub hg

theorem hasDerivAt_add' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F} {f' g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) : HasDerivAt (fun s => f s + g s) (f' + g') t := hf.add hg

section Smooth

variable {X Y : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 2 X]

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem contMDiff_shift (T : ℝ) : ContMDiff (𝓔 E) (𝓔 E) 2 (OrderMap.shift X T) :=
  (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd

omit [IsManifold 𝓘(ℝ, E) 2 X] in
/-- An isomorphism of the orders is twice continuously differentiable. -/
theorem OrderMap.contMDiff [FiniteDimensional ℝ E] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MetricSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') 2 Y]
    (C : ∀ q : X, RayChart E q) (C' : ∀ q : Y, RayChart E' q) (h2 : 2 ≤ finrank ℝ E)
    (hdim : finrank ℝ E' = finrank ℝ E) (Φ : OrderMap X Y) : ContMDiff (𝓔 E) (𝓔 E') 2 Φ := by
  -- the case of an event at time zero
  have key : ∀ (Φ : OrderMap X Y) (q : X) (q' : Y), Φ (0, q) = (0, q') → ContMDiffAt (𝓔 E) (𝓔 E') 2 Φ (0, q) := by
    intro Φ q q' hΦ
    have h1 := contDiffAt_inCharts (C q) (C' q') h2 hdim hΦ
    have h3 : ContMDiffAt (𝓔 E) 𝓘(ℝ, ℝ × E) 2 (fun p : ℝ × X => (p.1, extChartAt 𝓘(ℝ, E) q p.2)) (0, q) := by
      have k := (contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (n := 2) (p := ((0 : ℝ), q))).prodMk_space
        ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := 2) (x := q)).comp ((0 : ℝ), q) contMDiffAt_snd)
      exact k
    have h4 : ContMDiffAt (𝓔 E) 𝓘(ℝ, ℝ × E') 2
        (fun p : ℝ × X => inCharts E E' Φ q q' (p.1, extChartAt 𝓘(ℝ, E) q p.2)) (0, q) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × E)) (g := inCharts E E' Φ q q') ((0 : ℝ), q) h1.contMDiffAt h3
    have h5 : inCharts E E' Φ q q' (0, extChartAt 𝓘(ℝ, E) q q) = (0, extChartAt 𝓘(ℝ, E') q' q') :=
      inCharts_center (C q) hΦ
    have h6 : ContMDiffAt 𝓘(ℝ, ℝ × E') (𝓔 E') 2 (fun z : ℝ × E' => (z.1, (extChartAt 𝓘(ℝ, E') q').symm z.2))
        (0, extChartAt 𝓘(ℝ, E') q' q') := by
      refine contDiffAt_fst.contMDiffAt.prodMk ?_
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, E')) (g := (extChartAt 𝓘(ℝ, E') q').symm) (f := Prod.snd)
        ((0 : ℝ), extChartAt 𝓘(ℝ, E') q' q') ?_ contDiffAt_snd.contMDiffAt
      exact ContMDiffOn.contMDiffAt (x := extChartAt 𝓘(ℝ, E') q' q') (contMDiffOn_extChartAt_symm (n := 2) q')
        (extChartAt_target_mem_nhds q')
    have h7 : ContMDiffAt (𝓔 E) (𝓔 E') 2 (fun p : ℝ × X =>
        ((inCharts E E' Φ q q' (p.1, extChartAt 𝓘(ℝ, E) q p.2)).1, (extChartAt 𝓘(ℝ, E') q').symm
          (inCharts E E' Φ q q' (p.1, extChartAt 𝓘(ℝ, E) q p.2)).2)) (0, q) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × E')) (g := fun z : ℝ × E' => (z.1, (extChartAt 𝓘(ℝ, E') q').symm z.2))
        ((0 : ℝ), q) (by rw [h5]; exact h6) h4
    refine h7.congr_of_eventuallyEq ?_
    have h8 : ∀ᶠ p : ℝ × X in 𝓝 (0, q), p.2 ∈ (extChartAt 𝓘(ℝ, E) q).source :=
      continuousAt_snd.eventually_mem (extChartAt_source_mem_nhds q)
    have h9 : ∀ᶠ p : ℝ × X in 𝓝 (0, q), (Φ p).2 ∈ (extChartAt 𝓘(ℝ, E') q').source := by
      refine (continuous_snd.comp Φ.continuous).continuousAt.eventually_mem ?_
      simp only [Function.comp_apply, hΦ]
      exact extChartAt_source_mem_nhds q'
    filter_upwards [h8, h9] with p h10 h11
    simp only [inCharts, (extChartAt 𝓘(ℝ, E) q).left_inv h10, (extChartAt 𝓘(ℝ, E') q').left_inv h11]
  intro p
  have h1 := key ((OrderMap.shift X p.1).trans (Φ.trans (OrderMap.shift Y (-(Φ p).1)))) p.2 (Φ p).2 (by simp)
  have h3 : ContMDiffAt (𝓔 E) (𝓔 E') 2 (fun x => OrderMap.shift Y (Φ p).1
      (((OrderMap.shift X p.1).trans (Φ.trans (OrderMap.shift Y (-(Φ p).1)))) (OrderMap.shift X (-p.1) x))) p := by
    refine ((contMDiff_shift (E := E') (Φ p).1).contMDiffAt).comp p ?_
    refine ContMDiffAt.comp (I' := 𝓔 E) (g := ((OrderMap.shift X p.1).trans
      (Φ.trans (OrderMap.shift Y (-(Φ p).1))))) p ?_ (contMDiff_shift (E := E) (-p.1)).contMDiffAt
    simpa using h1
  exact h3.congr_of_eventuallyEq (.of_forall fun x => by simp)

end Smooth

variable (E) in
/-- A family of automorphisms of the order on all events. -/
structure Family (X : Type) [MetricSpace X] [ChartedSpace E X] where
  map : ℝ → OrderMap X X
  zero : ∀ p, map 0 p = p
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓔 E)) (𝓔 E) 2 fun z : ℝ × (ℝ × X) => map z.1 z.2
  smooth_symm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓔 E)) (𝓔 E) 2 fun z : ℝ × (ℝ × X) => (map z.1).symm z.2

namespace Family

variable {X : Type} [MetricSpace X] [ChartedSpace E X]

/-- The inverse maps. -/
def symm (F : Family E X) : Family E X where
  map s := (F.map s).symm
  zero p := by
    conv_lhs => rw [← F.zero p]
    exact (F.map 0).symm_apply_apply p
  smooth := F.smooth_symm
  smooth_symm := F.smooth

/-- First `G`, then `F`. -/
def comp (F G : Family E X) : Family E X where
  map s := (G.map s).trans (F.map s)
  zero p := by rw [OrderMap.trans_apply, G.zero, F.zero]
  smooth := F.smooth.comp (contMDiff_fst.prodMk G.smooth)
  smooth_symm := G.smooth_symm.comp (contMDiff_fst.prodMk F.smooth_symm)

/-- The same maps, with another speed. -/
def scale (c : ℝ) (F : Family E X) : Family E X where
  map s := F.map (c * s)
  zero p := by rw [mul_zero]; exact F.zero p
  smooth := F.smooth.comp (((contDiff_const_smul c).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  smooth_symm := F.smooth_symm.comp (((contDiff_const_smul c).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The translations of time. -/
def shift (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X] [ChartedSpace E X] : Family E X where
  map s := OrderMap.shift X s
  zero p := by simp
  smooth := ((contMDiff_fst.comp contMDiff_snd).add contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd)
  smooth_symm := by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓔 E)) (𝓔 E) 2 fun z : ℝ × (ℝ × X) => (z.2.1 + -z.1, z.2.2) :=
      ((contMDiff_fst.comp contMDiff_snd).add (contDiff_neg.contMDiff.comp contMDiff_fst)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    exact h.congr fun z => by simp [sub_eq_add_neg]

/-- The family `Φ⁻¹ F Φ`. -/
def conj {E' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MetricSpace Y] [ChartedSpace E' Y]
    (F : Family E' Y) (Φ : OrderMap X Y) (h : ContMDiff (𝓔 E) (𝓔 E') 2 Φ) (h' : ContMDiff (𝓔 E') (𝓔 E) 2 Φ.symm) :
    Family E X where
  map s := (Φ.trans (F.map s)).trans Φ.symm
  zero p := by simp only [OrderMap.trans_apply, F.zero, OrderMap.symm_apply_apply]
  smooth := h'.comp (F.smooth.comp (contMDiff_fst.prodMk (h.comp contMDiff_snd)))
  smooth_symm := h'.comp (F.smooth_symm.comp (contMDiff_fst.prodMk (h.comp contMDiff_snd)))

/-- The family in the chart at `q`. -/
noncomputable def local' (F : Family E X) (q : X) (z : ℝ × (ℝ × E)) : ℝ × E := inCharts E E (F.map z.1) q q z.2

/-- The velocity in the chart at `q`. -/
noncomputable def field (F : Family E X) (q : X) (z : ℝ × E) : ℝ × E := fderiv ℝ (F.local' q) (0, z) (1, 0)

/-- The velocity at an event, in the chart of its place. -/
noncomputable def velocity (F : Family E X) (p : ℝ × X) : ℝ × E := F.field p.2 (p.1, extChartAt 𝓘(ℝ, E) p.2 p.2)

theorem local'_zero (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    F.local' q (0, z) = z := by
  simp only [local', inCharts, F.zero, (extChartAt 𝓘(ℝ, E) q).right_inv hz]

variable [IsManifold 𝓘(ℝ, E) 2 X]

theorem contDiffAt_local' (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    ContDiffAt ℝ 2 (F.local' q) (0, z) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × E)) (𝓘(ℝ, ℝ).prod (𝓔 E)) 2
      (fun w : ℝ × (ℝ × E) => (w.1, (w.2.1, (extChartAt 𝓘(ℝ, E) q).symm w.2.2))) (0, z) := by
    refine contDiffAt_fst.contMDiffAt.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).contMDiffAt.prodMk ?_)
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := (extChartAt 𝓘(ℝ, E) q).symm)
      (f := fun w : ℝ × (ℝ × E) => w.2.2) (0, z) ?_ (contDiffAt_snd.comp _ contDiffAt_snd).contMDiffAt
    exact (contMDiffOn_extChartAt_symm (n := 2) q).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × E)) (𝓔 E) 2
      (fun w : ℝ × (ℝ × E) => F.map w.1 (w.2.1, (extChartAt 𝓘(ℝ, E) q).symm w.2.2)) (0, z) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod (𝓔 E)) (g := fun w : ℝ × (ℝ × X) => F.map w.1 w.2) (0, z)
      F.smooth.contMDiffAt h1
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × E)) 𝓘(ℝ, E) 2
      (fun w : ℝ × (ℝ × E) => extChartAt 𝓘(ℝ, E) q (F.map w.1 (w.2.1, (extChartAt 𝓘(ℝ, E) q).symm w.2.2)).2)
      (0, z) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) (g := extChartAt 𝓘(ℝ, E) q) (0, z) ?_
      (contMDiffAt_snd.comp _ h2)
    simp only [F.zero]
    exact contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact (extChartAt 𝓘(ℝ, E) q).map_target hz)
  exact ((contMDiffAt_fst.comp _ h2).contDiffAt).prodMk h3.contDiffAt

theorem hasDerivAt_field (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    HasDerivAt (fun s => F.local' q (s, z)) (F.field q z) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) 0 := hasDerivAt_pair (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const 0 z)
  exact ((F.contDiffAt_local' hz).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0 h1

theorem contDiffAt_field (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    ContDiffAt ℝ 1 (F.field q) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ (F.local' q)) (0, z) := (F.contDiffAt_local' hz).fderiv_right (by norm_num)
  exact (ContDiffAt.comp (g := fderiv ℝ (F.local' q)) (f := fun z : ℝ × E => ((0 : ℝ), z)) z h1
    (by fun_prop)).clm_apply contDiffAt_const

/-- The derivative of the family at the start. -/
theorem fderiv_local' (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target)
    (w : ℝ × (ℝ × E)) : fderiv ℝ (F.local' q) (0, z) w = w.1 • F.field q z + w.2 := by
  have h1 := ((F.contDiffAt_local' hz).differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ × E => F.local' q (0, z))
      ((fderiv ℝ (F.local' q) (0, z)).comp (.inr ℝ ℝ (ℝ × E))) z :=
    h1.comp z (hasFDerivAt_prodMk_right 0 z)
  have h3 : ∀ᶠ y in 𝓝 z, F.local' q (0, y) = id y := by
    filter_upwards [continuousAt_snd.eventually_mem ((isOpen_extChartAt_target q).mem_nhds hz)] with y hy
      using F.local'_zero hy
  have h4 := (h2.congr_of_eventuallyEq (h3.mono fun _ h => h.symm)).unique (hasFDerivAt_id z)
  have h5 : fderiv ℝ (F.local' q) (0, z) (0, w.2) = w.2 := congrArg (fun T => T w.2) h4
  conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ × E)) + (0, w.2) by ext <;> simp]
  rw [map_add, map_smul, h5]; rfl

/-- The velocity along a family of events. -/
theorem hasDerivAt_comp (F : Family E X) {q : X} {c : ℝ → ℝ × E} {k : ℝ × E}
    (hc0 : (c 0).2 ∈ (extChartAt 𝓘(ℝ, E) q).target) (hc : HasDerivAt c k 0) :
    HasDerivAt (fun s => F.local' q (s, c s)) (F.field q (c 0) + k) 0 := by
  have h0 : HasDerivAt (fun s : ℝ => (s, c s)) (1, k) 0 := hasDerivAt_pair (hasDerivAt_id (0 : ℝ)) hc
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, c s)) (0 : ℝ)
    ((F.contDiffAt_local' hc0).differentiableAt two_ne_zero).hasFDerivAt h0
  rw [F.fderiv_local' hc0, one_smul] at h1
  exact h1

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem local'_comp (F G : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (F.comp G).local' q (s, z) = F.local' q (s, G.local' q (s, z)) := by
  have h1 : Continuous fun s => (G.map s (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2 :=
    continuous_snd.comp (G.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), (G.map s (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2 ∈ (extChartAt 𝓘(ℝ, E) q).source := by
    refine h1.continuousAt.eventually_mem ((isOpen_extChartAt_source q).mem_nhds ?_)
    rw [G.zero]; exact (extChartAt 𝓘(ℝ, E) q).map_target hz
  filter_upwards [h2] with s hs
  simp only [local', inCharts, comp, OrderMap.trans_apply, (extChartAt 𝓘(ℝ, E) q).left_inv hs]

theorem field_comp (F G : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    (F.comp G).field q z = F.field q z + G.field q z := by
  have h1 : (G.local' q (0, z)).2 ∈ (extChartAt 𝓘(ℝ, E) q).target := by rwa [G.local'_zero hz]
  have h2 := F.hasDerivAt_comp h1 (G.hasDerivAt_field hz)
  rw [G.local'_zero hz] at h2
  exact ((F.comp G).hasDerivAt_field hz).unique (h2.congr_of_eventuallyEq (F.local'_comp G hz))

theorem field_scale (c : ℝ) (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    (F.scale c).field q z = c • F.field q z := by
  have h1 : HasDerivAt (fun s : ℝ => c * s) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h2 : HasDerivAt (fun s => F.local' q (s, z)) (F.field q z) (c * 0) := by
    rw [mul_zero]; exact F.hasDerivAt_field hz
  have h3 : HasDerivAt (fun s => F.local' q (c * s, z)) (c • F.field q z) 0 := h2.scomp 0 h1
  exact ((F.scale c).hasDerivAt_field hz).unique h3

theorem field_shift {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    (shift E X).field q z = (1, 0) := by
  refine ((shift E X).hasDerivAt_field hz).unique ?_
  have h1 : ∀ s : ℝ, (shift E X).local' q (s, z) = (z.1 + s, z.2) := fun s => by
    simp only [local', inCharts, shift, OrderMap.shift_apply, (extChartAt 𝓘(ℝ, E) q).right_inv hz]
  rw [funext h1]
  exact hasDerivAt_pair ((hasDerivAt_id (0 : ℝ)).const_add z.1) (hasDerivAt_const 0 z.2)

end Family

section Fields

variable {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) 2 X]

/-- The change of coordinates from the chart at `x` to the chart at `q`, for vectors at `x`. -/
noncomputable def transition (x q : X) : E →L[ℝ] E :=
  fderiv ℝ (extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x)

theorem differentiableAt_transition {x q : X} (hxq : x ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) := by
  have hsm : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x := extChartAt_to_inv x
  have k1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) :=
    (contMDiffOn_extChartAt_symm (n := 2) x).contMDiffAt (extChartAt_target_mem_nhds x)
  have k2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (extChartAt 𝓘(ℝ, E) x x) := by
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) _ ?_ k1
    rw [hsm]
    exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  exact k2.contDiffAt.differentiableAt two_ne_zero

/-- A field on the events in the chart at `q`. -/
noncomputable def inChart (q : X) (K : ℝ × X → ℝ × E) (z : ℝ × E) : ℝ × E :=
  ((K (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).1, transition ((extChartAt 𝓘(ℝ, E) q).symm z.2) q
    (K (z.1, (extChartAt 𝓘(ℝ, E) q).symm z.2)).2)

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem inChart_add (q : X) (K L : ℝ × X → ℝ × E) (z : ℝ × E) :
    inChart q (K + L) z = inChart q K z + inChart q L z := by
  simp only [inChart, Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]; rfl

omit [IsManifold 𝓘(ℝ, E) 2 X] in
theorem inChart_smul (q : X) (c : ℝ) (K : ℝ × X → ℝ × E) (z : ℝ × E) :
    inChart q (c • K) z = c • inChart q K z := by
  simp only [inChart, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul]; rfl

theorem Family.field_eq (F : Family E X) {q : X} {z : ℝ × E} (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) :
    F.field q z = inChart q F.velocity z := by
  set x := (extChartAt 𝓘(ℝ, E) q).symm z.2 with hx
  have hxq : x ∈ (extChartAt 𝓘(ℝ, E) q).source := (extChartAt 𝓘(ℝ, E) q).map_target hz
  have hxx : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target := mem_extChartAt_target x
  have h1 := F.hasDerivAt_field (q := x) (z := (z.1, extChartAt 𝓘(ℝ, E) x x)) hxx
  have h2 := F.hasDerivAt_field hz
  refine h2.unique ?_
  have hsm : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x x) = x := extChartAt_to_inv x
  have h3 := differentiableAt_transition hxq
  have h4 : HasFDerivAt (fun w : ℝ × E => (w.1, (extChartAt 𝓘(ℝ, E) q ∘ (extChartAt 𝓘(ℝ, E) x).symm) w.2))
      ((ContinuousLinearMap.fst ℝ ℝ E).prod ((transition x q).comp (.snd ℝ ℝ E)))
      (F.local' x (0, (z.1, extChartAt 𝓘(ℝ, E) x x))) := by
    rw [F.local'_zero hxx]
    exact hasFDerivAt_fst.prodMk (h3.hasFDerivAt.comp (z.1, extChartAt 𝓘(ℝ, E) x x) hasFDerivAt_snd)
  refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h4 h1).congr_of_eventuallyEq ?_
  have h5 : Continuous fun s => (F.map s (z.1, x)).2 :=
    continuous_snd.comp (F.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), (F.map s (z.1, x)).2 ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    refine h5.continuousAt.eventually_mem ?_
    rw [F.zero]; exact extChartAt_source_mem_nhds x
  filter_upwards [h6] with s hs
  simp only [Family.local', inCharts, Function.comp_apply, hsm, (extChartAt 𝓘(ℝ, E) x).left_inv hs, ← hx]

variable (E X) in
/-- The velocities of the families. -/
noncomputable def fields : Submodule ℝ (ℝ × X → ℝ × E) where
  carrier := range Family.velocity
  zero_mem' := ⟨(Family.shift E X).scale 0, funext fun p => by
    rw [Family.velocity, Family.field_scale _ _ (mem_extChartAt_target p.2), zero_smul]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    exact ⟨F.comp G, funext fun p => Family.field_comp _ _ (mem_extChartAt_target p.2)⟩
  smul_mem' := by
    rintro c _ ⟨F, rfl⟩
    exact ⟨F.scale c, funext fun p => Family.field_scale _ _ (mem_extChartAt_target p.2)⟩

theorem contDiffAt_inChart {K : ℝ × X → ℝ × E} (hK : K ∈ fields E X) {q : X} {z : ℝ × E}
    (hz : z.2 ∈ (extChartAt 𝓘(ℝ, E) q).target) : ContDiffAt ℝ 1 (inChart q K) z := by
  obtain ⟨F, rfl⟩ := hK
  refine (F.contDiffAt_field hz).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually_mem ((isOpen_extChartAt_target q).mem_nhds hz)] with y hy
    using (F.field_eq hy).symm

end Fields

end PhysicalMemory
