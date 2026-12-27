module

public import PhysicalMemory.Geometry.LinesReverse

/-!
# The null line of a sample

The first part of the proof of Lemma 8.8 of the geometry paper. The images of all samples close to `z` converge to `P`.
The probes of `z` that do not converge to `P` give a null line through `P`. If `w` and `w'` are strictly related samples
that are spacelike separated from `z`, and the limit of `w` is on this line, then so is that of `w'`.

The paper treats unbounded probes with the half-spaces of Lemma 7.2. Here one argument covers all probes.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}
  [FiniteDimensional ℝ F]

namespace Magnified

variable {W : Type} [MetricSpace W] {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {S D V : Set (ℝ × W)}
  {φ : ℕ → ℝ × W → ℝ × X} {y z w w' σ : ℝ × W} {P T T' : N.wave.Point}

omit [FiniteDimensional ℝ F] in
/-- The limit preserves the order. -/
theorem Samples.le_of_before (H : N.Samples l S D φ) (hl : (l : Filter ℕ) ≤ atTop) (hw : w ∈ S) (hw' : w' ∈ S)
    (h : Before w w') (hT : N.TendsTo l φ w T) (hT' : N.TendsTo l φ w' T') : N.wave.Le T T' := by
  obtain ⟨a, a1, a2⟩ := hT
  obtain ⟨b, b1, b2⟩ := hT'
  exact N.le_of_causal hl a1 b1 T.2 T'.2 (by
    filter_upwards [a2, b2, H.before w hw w' hw' h] with n c1 c2 c3; rw [c1, c2]; exact c3.causal)

/-- The limit of a sample before `y` is in the limit of the pasts. -/
theorem Samples.mem_past (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) (hw : w ∈ S)
    (hy : y ∈ S) (h : Before w y) (hT : N.TendsTo l φ w T) :
    T ∈ @Magnified.past _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N (FiniteDimensional.proper ℝ F) hX l fun n => φ n y := by
  have := FiniteDimensional.proper ℝ F
  obtain ⟨a, a1, a2⟩ := hT.exists_point T.2
  refine (N.orderLimit hX hl).mem_limitPast_of_causal a1 ?_
  filter_upwards [a2, H.before w hw y hy h] with n c1 c2; rw [← c1]; exact c2.causal

/-- The limit of a sample that is spacelike separated from `y` is not in the interior. -/
theorem Samples.notMem_past' (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) (hw : w ∈ S)
    (hy : y ∈ S) (h : Spacelike w y) (hT : N.TendsTo l φ w T) :
    T ∉ @Magnified.past' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N (FiniteDimensional.proper ℝ F) hX l fun n => φ n y := by
  have := FiniteDimensional.proper ℝ F
  obtain ⟨a, a1, a2⟩ := hT.exists_point T.2
  refine (N.orderLimit hX hl).notMem_innerPast a1 (Eventually.frequently ?_)
  filter_upwards [a2, H.spacelike w hw y hy h] with n c1 c2; rw [← c1]; exact fun k => c2.not_causal k.causal

/-- One step to a later sample. -/
theorem Samples.mem_line_of_before (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) {e : ℝ}
    (he : 0 < e) (hext : Extends X (2 * N.β) e) {f : ℝ × ℝ × F →L[ℝ] ℝ} (hf : f ≠ 0) (hz : z ∈ S)
    (hzP : N.TendsTo l φ z P) (hy : y ∈ S ∩ D) (hzy : Spacelike z y) (hσ : σ ∈ S) (hσy : Before σ y)
    (hσP : N.TendsTo l φ σ P) (hd : ¬ N.TendsTo l φ y P → N.IsPastDirection l (fun n => φ n y) P f) (hw : w ∈ S)
    (hwy : Before w y) (hT' : N.TendsTo l φ w T') (h : N.wave.Le T T') (hT : T.1 ∈ N.line P f) :
    T'.1 ∈ N.line P f := by
  have := FiniteDimensional.proper ℝ F
  exact mem_line_of_le hX hl he hext (H.near y hy) hf
    ⟨H.mem_past hX hl hσ hy.1 hσy hσP, H.notMem_past' hX hl hz hy.1 hzy hzP⟩
    (fun k => hd ((not_tendsTo_iff P.2).2 k)) hT h (H.mem_past hX hl hw hy.1 hwy hT')

/-- The line of a probe that does not converge to `P` is a null line with more than one point. -/
theorem Samples.null_of_mem_line (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) {e : ℝ}
    (he : 0 < e) (hext : Extends X (2 * N.β) e) {f : ℝ × ℝ × F →L[ℝ] ℝ} (hf : f ≠ 0) (hz : z ∈ S)
    (hzP : N.TendsTo l φ z P) (hy : y ∈ S ∩ D) (hzy : Spacelike z y) (hσ : σ ∈ S) (hσy : Before σ y)
    (hσP : N.TendsTo l φ σ P) (hne : ¬ N.TendsTo l φ y P) (hd : N.IsPastDirection l (fun n => φ n y) P f) :
    P.1 ∈ N.line P f ∧
    ∀ T R : N.wave.Point, T.1 ∈ N.line P f → R.1 ∈ N.line P f → N.wave.Null T R := by
  have := FiniteDimensional.proper ℝ F
  have hP := And.intro (H.mem_past hX hl hσ hy.1 hσy hσP) (H.notMem_past' hX hl hz hy.1 hzy hzP)
  exact ⟨⟨P.2, .inl (up_of_mem_past hX hl hd hP.1 ((N.order hX).refl P))⟩,
    (Magnified.null_of_mem_line hX hl he hext (H.near y hy) hf hP ((not_tendsTo_iff P.2).1 hne) hd).2⟩

omit [MetricSpace W] in
/-- The converse of `TendsTo.reverse` for a reflected sample. -/
theorem TendsTo.reverse' (h : N.TendsTo l φ y P) :
    N.reverse.TendsTo l (fun n p => reflect (φ n (reflect p))) (reflect y) (N.flipPoint P).1 := h.reverse

/-- The null line of the sample `z`. The limits of the samples close to `z` are all equal to `P`. A step from a sample
`w` to a strictly related sample `w'` stays on the line, if there are probes of `z` before and after `w'`. -/
theorem Samples.exists_line (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop) {e : ℝ}
    (he : 0 < e) (hext : Extends X (2 * N.β) e) [CompactSpace W] (hW : ShortestPaths W) (hN : NonBranching W)
    (h3 : ThreePoints W) (hS : Dense S) {B : Set W} (hB : IsOpen B) (hextB : ExtendableIn B) (hzB : z.2 ∈ B)
    (hz : z ∈ S) (hV : V ∈ 𝓝 z) (hVP : ∀ σ ∈ S ∩ V, N.TendsTo l φ σ P) : ∃ L : Set N.wave.Point, P ∈ L ∧
      (∀ T ∈ L, ∀ R ∈ L, N.wave.Null T R) ∧ ∀ w ∈ S, ∀ w' ∈ S, Before w w' ∨ Before w' w →
        ∀ T ∈ L, ∀ T' : N.wave.Point, N.TendsTo l φ w T → N.TendsTo l φ w' T' →
        (∃ y, y.2 ∈ B ∧ LaterProbe S D V z y ∧ Before w' y) →
        (∃ y, y.2 ∈ B ∧ EarlierProbe S D V z y ∧ Before y w') → T' ∈ L := by
  have := FiniteDimensional.proper ℝ F
  have hzP := hVP z ⟨hz, mem_of_mem_nhds hV⟩
  by_cases hc : ∀ y : ℝ × W, y.2 ∈ B → LaterProbe S D V z y ∨ EarlierProbe S D V z y → N.TendsTo l φ y P
  · refine ⟨{P}, rfl, fun T hT R hR => by rw [hT, hR]; exact null_refl P, ?_⟩
    rintro w hw w' hw' - T hT T' h1 h2 ⟨y, y1, y2, y3⟩ ⟨y', z1, z2, z3⟩
    exact (N.order hX).antisymm _ _ (H.le_of_before hl hw' y2.mem.1 y3 h2 (hc y y1 (.inl y2)))
      (H.le_of_before hl z2.mem.1 hw' z3 (hc y' z1 (.inr z2)) h2)
  push Not at hc
  obtain ⟨y₀, b1, b2, b3⟩ := hc
  obtain ⟨f, hfd⟩ := H.exists_common_direction hX hl P.2 hW hN h3 hS hB hextB hzB hz hV hVP
  have hf : f ≠ 0 := by
    rcases b2 with k | k
    · exact ((hfd y₀ b1 b3).1 k).isDirection.ne_zero
    · intro h
      refine ((hfd y₀ b1 b3).2 k).isDirection.ne_zero ?_
      rw [h]; exact ContinuousLinearMap.ext fun w => by simp
  have hzr : reflect z ∈ reflect ⁻¹' S := by simpa only [mem_preimage, reflect_reflect] using hz
  have hrev : ∀ {y : ℝ × W}, y ∈ S ∩ D → reflect y ∈ reflect ⁻¹' S ∩ reflect ⁻¹' D := fun h => by
    simpa only [mem_inter_iff, mem_preimage, reflect_reflect] using h
  have hrevS : ∀ {y : ℝ × W}, y ∈ S → reflect y ∈ reflect ⁻¹' S := fun h => by
    simpa only [mem_preimage, reflect_reflect] using h
  -- the direction for an earlier probe in the reversed region
  have hdr : ∀ {y : ℝ × W}, y.2 ∈ B → EarlierProbe S D V z y → ¬ N.TendsTo l φ y P →
      N.reverse.IsPastDirection l (fun n => reflect (φ n (reflect (reflect y)))) (N.flipPoint P).1
        (flipDirection f) := fun h1 h2 h3 => by
    simp only [reflect_reflect]
    exact (hfd _ h1 h3).2 h2
  have hP : P.1 ∈ N.line P f ∧ ∀ T R : N.wave.Point, T.1 ∈ N.line P f → R.1 ∈ N.line P f → N.wave.Null T R := by
    rcases b2 with k | k
    · obtain ⟨σ, hσ, h0⟩ := k.after
      exact H.null_of_mem_line hX hl he hext hf hz hzP k.mem k.spacelike hσ.1 h0 (hVP σ hσ) b3 ((hfd y₀ b1 b3).1 k)
    · obtain ⟨σ, hσ, h0⟩ := k.before
      obtain ⟨c1, c2⟩ := H.reverse.null_of_mem_line hX hl he hext (flipDirection_ne_zero hf) hzr hzP.reverse'
        (hrev k.mem) (spacelike_reflect.2 k.spacelike.symm) (hrevS hσ.1) (before_reflect.2 h0) (hVP σ hσ).reverse'
        (fun k => b3 k.of_reverse) (hdr b1 k b3)
      exact ⟨(reverse_line hX).1 c1, fun T R hT hR => (reverse_null hX).1
        (c2 (N.flipPoint T) (N.flipPoint R) ((reverse_line hX).2 hT) ((reverse_line hX).2 hR))⟩
  refine ⟨{T | T.1 ∈ N.line P f}, hP.1, fun T hT R hR => hP.2 T R hT hR, ?_⟩
  rintro w hw w' hw' h T hT T' h1 h2 ⟨y, y1, y2, y3⟩ ⟨y', z1, z2, z3⟩
  rcases h with h | h
  · obtain ⟨σ, hσ, h0⟩ := y2.after
    exact H.mem_line_of_before hX hl he hext hf hz hzP y2.mem y2.spacelike hσ.1 h0 (hVP σ hσ)
      (fun k => (hfd y y1 k).1 y2) hw' y3 h2 (H.le_of_before hl hw hw' h h1 h2) hT
  · obtain ⟨σ, hσ, h0⟩ := z2.before
    refine (reverse_line hX).1 (H.reverse.mem_line_of_before hX hl he hext (flipDirection_ne_zero hf) hzr hzP.reverse'
      (T' := N.flipPoint T') (T := N.flipPoint T)
      (hrev z2.mem) (spacelike_reflect.2 z2.spacelike.symm) (hrevS hσ.1) (before_reflect.2 h0) (hVP σ hσ).reverse'
      (fun k => hdr z1 z2 fun k' => k k'.reverse') (hrevS hw') (before_reflect.2 z3) h2.reverse'
      ((reverse_le hX).2 (H.le_of_before hl hw' hw h h2 h1)) ((reverse_line hX).2 hT))

end Magnified

end PhysicalMemory
