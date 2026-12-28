module

public import PhysicalMemory.Geometry.Collapse
public import PhysicalMemory.Topology.Domain

/-!
# The image of the embedded region is open

Two complements to Proposition 8.2 of the geometry paper. The region can be taken as the set of all events between two
samples. If the dimensions agree, its image in the plane wave is open, by the invariance of domain.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold Bundle

/-- Invariance of domain for a continuous injective map from an open set of a manifold to a vector space. -/
theorem isOpen_image_of_injOn {n : ℕ} {Z V F : Type*} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (M : V ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] F) (hZ : ∀ z : Z, ∃ c : OpenPartialHomeomorph Z F, z ∈ c.source) {O : Set Z}
    (hO : IsOpen O) {f : Z → V} (hc : ContinuousOn f O) (hf : InjOn f O) : IsOpen (f '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hzc⟩ := hZ z
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨L ⁻¹' (c.target ∩ c.symm ⁻¹' O), (c.isOpen_inter_preimage_symm hO).preimage L.continuous⟩
  let g : U → EuclideanSpace ℝ (Fin n) := fun y => M (f (c.symm (L y)))
  have hg : Continuous g := by
    refine M.continuous.comp (hc.comp_continuous (c.continuousOn_symm.comp_continuous
      (L.continuous.comp continuous_subtypeVal) fun y => y.2.1) fun y => y.2.2)
  have hi : Function.Injective g := fun y y' h =>
    Subtype.ext (L.injective (c.symm.injOn y.2.1 y'.2.1 (hf y.2.2 y'.2.2 (M.injective h))))
  let y₀ : U := ⟨L.symm (c z), by
    change L (L.symm (c z)) ∈ c.target ∩ c.symm ⁻¹' O
    rw [L.apply_symm_apply]
    exact ⟨c.map_source hzc, by rw [mem_preimage, c.left_inv hzc]; exact hz⟩⟩
  have h := range_mem_nhds n hg hi y₀
  have h0 : g y₀ = M (f z) := by
    change M (f (c.symm (L (L.symm (c z))))) = _
    rw [L.apply_symm_apply, c.left_inv hzc]
  rw [h0] at h
  refine mem_of_superset (M.continuous.continuousAt.preimage_mem_nhds h) ?_
  rintro w ⟨y, hy⟩
  exact ⟨_, y.2.2, M.injective hy⟩

/-- An open set of events contains all events between some two samples. -/
theorem exists_between_subset {W : Type} [MetricSpace W] {S O : Set (ℝ × W)} (hS : Dense S) (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ a ∈ S, ∃ b ∈ S, a ∈ O ∧ b ∈ O ∧ {e | Before a e ∧ Before e b}.Nonempty ∧
      {e | Before a e ∧ Before e b} ⊆ O := by
  obtain ⟨⟨t, x⟩, he⟩ := hne
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO _ he
  have key : ∀ s, ∃ a ∈ S, |a.1 - s| < ε / 16 ∧ dist a.2 x < ε / 16 := fun s => by
    obtain ⟨a, ha, h1⟩ := hS.exists_dist_lt (s, x) (show 0 < ε / 16 by linarith)
    rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq] at h1
    exact ⟨a, ha, h1⟩
  obtain ⟨a, ha, a1, a2⟩ := key (t - ε / 4)
  obtain ⟨b, hb, b1, b2⟩ := key (t + ε / 4)
  rw [abs_lt] at a1 b1
  have hin : ∀ e : ℝ × W, |e.1 - t| < ε → dist e.2 x < ε → e ∈ O := fun e h1 h2 =>
    h (by rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]; exact ⟨h1, h2⟩)
  refine ⟨a, ha, b, hb, hin a ?_ (by linarith), hin b ?_ (by linarith), ⟨(t, x), ?_, ?_⟩, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · change dist a.2 x < t - a.1; linarith
  · change dist x b.2 < b.1 - t; rw [dist_comm]; linarith
  · rintro e ⟨h1, h2⟩
    have h1 : dist a.2 e.2 < e.1 - a.1 := h1
    have h2 : dist e.2 b.2 < b.1 - e.1 := h2
    have h3 := dist_triangle_left e.2 x a.2
    have h4 := dist_nonneg (x := a.2) (y := e.2)
    have h5 := dist_nonneg (x := e.2) (y := b.2)
    exact hin e (by rw [abs_lt]; constructor <;> linarith) (by linarith)

/-- A continuous injective map from an open set of events to the points of a plane wave of the same dimension is
open. -/
theorem WaveForm.isOpen_image {d : ℕ} {W : Type} [MetricSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) W]
    (m : WaveForm (EuclideanSpace ℝ (Fin d))) {O : Set (ℝ × W)} (hO : IsOpen O) {Ψ : ℝ × W → m.Point}
    (hc : ContinuousOn Ψ O) (hi : InjOn Ψ O) : IsOpen (Ψ '' O) := by
  have M : (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
    .ofFinrankEq (by simp; omega)
  have L : EuclideanSpace ℝ (Fin (d + 2)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (d + 1)) :=
    .ofFinrankEq (by simp; omega)
  have h := isOpen_image_of_injOn M L (fun z : ℝ × W => ⟨(OpenPartialHomeomorph.refl ℝ).prod
    (chartAt (EuclideanSpace ℝ (Fin (d + 1))) z.2), ⟨mem_univ _, mem_chart_source _ _⟩⟩) hO
    (continuous_subtypeVal.comp_continuousOn hc) (Subtype.val_injective.comp_injOn hi)
  have h2 : Ψ '' O = Subtype.val ⁻¹' ((Subtype.val ∘ Ψ) '' O) := by
    rw [image_comp, preimage_image_eq _ Subtype.val_injective]
  rw [h2]
  exact h.preimage continuous_subtypeVal

theorem isOpen_between {W : Type} [MetricSpace W] (a b : ℝ × W) : IsOpen {e | Before a e ∧ Before e b} :=
  (isOpen_before.preimage (by fun_prop : Continuous fun e => (a, e))).inter
    (isOpen_before.preimage (by fun_prop : Continuous fun e => (e, b)))

end PhysicalMemory
