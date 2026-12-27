module

public import PhysicalMemory.Geometry.Corner
public import PhysicalMemory.Geometry.Probes
public import PhysicalMemory.Geometry.Reverse

/-!
# Samples with one limit

Lemma 8.7 of the geometry paper. The maps `φ n` preserve the order of the samples, and in magnified coordinates the
images of all samples close to `z` converge to one point `P`. A probe of `z` is a sample that is spacelike separated
from `z` and strictly related to another sample close to `z`. The past of the image of a later probe has a direction at
`P`, unless the image converges to `P`. All these directions are proportional, and those of the earlier probes too.
-/

set_option maxSynthPendingDepth 5

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology Metric Manifold ContDiff

/-- If one linear function is not negative where another is positive, then they are proportional. -/
theorem exists_eq_smul_of_nonneg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : G →L[ℝ] ℝ} (hf : f ≠ 0)
    (hg : g ≠ 0) (h : ∀ w, 0 < f w → 0 ≤ g w) : ∃ c > (0 : ℝ), g = c • f := by
  obtain ⟨u, hu⟩ : ∃ u, f u = 1 := by
    obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hf
    exact ⟨(f x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
  have h1 : ∀ w, f w = 0 → g w = 0 := fun w hw => by
    by_contra k
    have := h (u + (-(g u + 1) / g w) • w) (by rw [map_add, map_smul, hu, hw, smul_zero, add_zero]; exact one_pos)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ k] at this
    linarith
  have h2 : g = g u • f := ContinuousLinearMap.ext fun w => by
    have := h1 (w - f w • u) (by rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this, smul_apply, smul_eq_mul, mul_comm]
  refine ⟨g u, (h u (by rw [hu]; exact one_pos)).lt_of_ne fun k => hg ?_, h2⟩
  rw [h2, ← k, zero_smul]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type} [MetricSpace X] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}
  [FiniteDimensional ℝ F]

namespace Magnified

section Compare

variable {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {y y' : ℕ → ℝ × X} {P : ℝ × ℝ × F} {f f' : ℝ × ℝ × F →L[ℝ] ℝ}

omit [FiniteDimensional ℝ F] in
/-- If `y n` is before `y' n`, then the directions agree. -/
theorem IsPastDirection.proportional (hf : N.IsPastDirection l y P f) (hf' : N.IsPastDirection l y' P f')
    (h : ∀ᶠ n in (l : Filter ℕ), Causal (y n) (y' n)) : ∃ c > (0 : ℝ), f' = c • f := by
  refine exists_eq_smul_of_nonneg hf.isDirection.ne_zero hf'.isDirection.ne_zero fun w hw => ?_
  by_contra k
  obtain ⟨τ, h1, h2⟩ := ((hf.inside w hw).and (hf'.outside w (not_le.1 k))).exists
  obtain ⟨n, h3, h4, h5⟩ := (h1.and (h2.and h)).exists
  exact h4 (h3.trans h5)

/-- If the past of `y n` has a direction at `P`, then events after `y n` do not converge to `P`. -/
theorem IsPastDirection.not_tendsto (hl : (l : Filter ℕ) ≤ atTop) (hP : P.2.1 ∈ N.dom) (hf : N.IsPastDirection l y P f)
    {b : ℕ → ℝ × ℝ × F} (hb : Tendsto b l (𝓝 P)) (h : ∀ᶠ n in (l : Filter ℕ), Causal (y n) (N.event n (b n))) :
    False := by
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hτ0 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≠ 0 := by filter_upwards [self_mem_nhdsWithin] with τ h using (ne_of_gt h)
  -- close points in the directions where `f` is positive are before `P`
  have key : ∀ w, 0 < f w → ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ N.wave.Le (P + τ • w) P := fun w hw => by
    have h1 : Tendsto (fun τ : ℝ => P + τ • w) (𝓝[>] 0) (𝓝 P) := by
      have k := (tendsto_const_nhds (x := P)).add (hτ.smul_const w); rwa [zero_smul, add_zero] at k
    filter_upwards [hf.inside w hw, self_mem_nhdsWithin,
      h1.snd_nhds.fst_nhds.eventually_mem (N.wave.isOpen_dom.mem_nhds hP)] with τ k1 k2 k3
    exact ⟨k2, N.le_of_causal hl tendsto_const_nhds hb k3 hP ((k1.and h).mono fun n k => k.1.trans k.2)⟩
  -- so `f` is a multiple of `-dv`
  let g : ℝ × ℝ × F →L[ℝ] ℝ := -((ContinuousLinearMap.fst ℝ ℝ F).comp (.snd ℝ ℝ (ℝ × F)))
  have hg : ∀ w, g w = -w.2.1 := fun w => rfl
  obtain ⟨c, hc, hgf⟩ := exists_eq_smul_of_nonneg (g := g) hf.isDirection.ne_zero (fun k => by
      have := congrArg (fun g : ℝ × ℝ × F →L[ℝ] ℝ => g (0, 1, 0)) k
      simp [hg] at this) fun w hw => by
    obtain ⟨τ, h1, h2⟩ := (key w hw).exists
    have h3 : P.2.1 + τ * w.2.1 ≤ P.2.1 := h2.1
    rw [hg]
    nlinarith
  obtain ⟨u, hu⟩ := N.exists_cone_eq P (show (-1 : ℝ) ≠ 0 by norm_num) (-1)
  have hw : 0 < f (u, -1, 0) := by
    have := congrArg (fun g : ℝ × ℝ × F →L[ℝ] ℝ => g (u, -1, 0)) hgf
    simp only [hg, smul_apply, smul_eq_mul, neg_neg] at this
    by_contra k
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 k)
    linarith
  have h0 : Tendsto (fun τ : ℝ => P + τ • (u, (-1 : ℝ), (0 : F))) (𝓝[>] 0) (𝓝 P) := by
    have k := (tendsto_const_nhds (x := P)).add (hτ.smul_const (u, (-1 : ℝ), (0 : F)))
    rwa [zero_smul, add_zero] at k
  have h1 := N.tendsto_wave_sep hP h0 hτ hτ0 (-(u, (-1 : ℝ), (0 : F)))
  rw [cone_neg, hu] at h1
  obtain ⟨τ, h2, h3, h4⟩ := ((h1.eventually_lt_const (show (-1 : ℝ) < 0 by norm_num)).and (key _ hw)).exists
  rw [smul_neg, add_neg_cancel_right] at h2
  exact absurd h2 (not_lt.2 (div_nonneg h4.2.1 (sq_nonneg _)))

omit [FiniteDimensional ℝ F] in
theorem IsPastDirection.smul (hf : N.IsPastDirection l y P f) {c : ℝ} (hc : 0 < c) :
    N.IsPastDirection l y P (c • f) where
  isDirection := ⟨smul_ne_zero hc.ne' hf.isDirection.ne_zero, fun w h1 h2 =>
    mul_nonpos_of_nonneg_of_nonpos hc.le (hf.isDirection.nonpos w h1 h2)⟩
  compare a b ha hb h1 h2 ε hε := (hf.compare a b ha hb h1 h2 (ε / c) (by positivity)).mono fun n k => by
    have := mul_le_mul_of_nonneg_left k hc.le
    rw [smul_apply, smul_eq_mul]
    refine le_trans (le_of_eq ?_) this
    field_simp
  inside w hw := hf.inside w (pos_of_mul_pos_right hw hc.le)
  outside w hw := hf.outside w (neg_of_mul_neg_right hw hc.le)

end Compare

/-! ### Samples -/

variable {W : Type} [MetricSpace W]

/-- The maps `φ n` preserve the order of the samples, and the images of those in `D` are in the region. -/
structure Samples (N : Magnified C A v₀ ρ K) (l : Ultrafilter ℕ) (S D : Set (ℝ × W)) (φ : ℕ → ℝ × W → ℝ × X) :
    Prop where
  before : ∀ p ∈ S, ∀ p' ∈ S, Before p p' → ∀ᶠ n in (l : Filter ℕ), Before (φ n p) (φ n p')
  spacelike : ∀ p ∈ S, ∀ p' ∈ S, Spacelike p p' → ∀ᶠ n in (l : Filter ℕ), Spacelike (φ n p) (φ n p')
  near : ∀ p ∈ S ∩ D, ∀ᶠ n in (l : Filter ℕ), N.Near n (φ n p)

/-- The images of the sample `p` converge to `P`. -/
def TendsTo (N : Magnified C A v₀ ρ K) (l : Ultrafilter ℕ) (φ : ℕ → ℝ × W → ℝ × X) (p : ℝ × W) (P : ℝ × ℝ × F) :
    Prop := ∃ a : ℕ → ℝ × ℝ × F, Tendsto a l (𝓝 P) ∧ ∀ᶠ n in (l : Filter ℕ), N.event n (a n) = φ n p

variable {N : Magnified C A v₀ ρ K} {l : Ultrafilter ℕ} {S D V : Set (ℝ × W)} {φ : ℕ → ℝ × W → ℝ × X}
  {y z : ℝ × W} {P : ℝ × ℝ × F}

omit [FiniteDimensional ℝ F] [MetricSpace W] in
/-- The sequence can be chosen in the domain of the limit order. -/
theorem TendsTo.exists_point (h : N.TendsTo l φ y P) (hP : P.2.1 ∈ N.dom) : ∃ b : ℕ → N.wave.Point,
    Tendsto b l (𝓝 ⟨P, hP⟩) ∧ ∀ᶠ n in (l : Filter ℕ), φ n y = N.event n (b n).1 := by
  classical
  obtain ⟨a, h1, h2⟩ := h
  have k1 := h1.snd_nhds.fst_nhds.eventually_mem (N.wave.isOpen_dom.mem_nhds hP)
  refine ⟨fun n => if h : (a n).2.1 ∈ N.wave.dom then ⟨a n, h⟩ else ⟨P, hP⟩, ?_, ?_⟩
  · refine WaveForm.isInducing_val.tendsto_nhds_iff.2 (h1.congr' ?_)
    filter_upwards [k1] with n k1
    simp only [Function.comp_apply, dite_eq_left k1]
  · filter_upwards [k1, h2] with n k1 k2
    simp only [dite_eq_left k1, k2]

omit [FiniteDimensional ℝ F] [MetricSpace W] in
theorem not_tendsTo_iff (hP : P.2.1 ∈ N.dom) : ¬ N.TendsTo l φ y P ↔ ¬ ∃ b : ℕ → N.wave.Point,
    Tendsto b l (𝓝 ⟨P, hP⟩) ∧ ∀ᶠ n in (l : Filter ℕ), φ n y = N.event n (b n).1 :=
  not_congr ⟨fun h => h.exists_point hP, fun ⟨b, h1, h2⟩ =>
    ⟨fun n => (b n).1, (continuous_subtypeVal.tendsto _).comp h1, h2.mono fun _ k => k.symm⟩⟩

/-- The image of `y` has a past with a direction at `P`, if some samples before `y` and some that are spacelike
separated from `y` converge to `P`, but `y` does not. -/
theorem Samples.exists_direction (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)
    (hP : P.2.1 ∈ N.dom) (hy : y ∈ S ∩ D) (hne : ¬ N.TendsTo l φ y P) {σ σ' : ℝ × W} (hσ : σ ∈ S) (hσ' : σ' ∈ S)
    (h1 : Before σ y) (h2 : Spacelike σ' y) (h3 : N.TendsTo l φ σ P) (h4 : N.TendsTo l φ σ' P) :
    ∃ f, N.IsPastDirection l (fun n => φ n y) P f := by
  obtain ⟨a, a1, a2⟩ := h3.exists_point hP
  obtain ⟨b, b1, b2⟩ := h4.exists_point hP
  refine N.exists_direction hX hl (H.near y hy) (P := ⟨P, hP⟩) ?_ ((not_tendsTo_iff hP).1 hne)
  refine (N.orderLimit hX hl).mem_boundary_of_causal a1 b1 ?_ (Eventually.frequently ?_)
  · filter_upwards [a2, H.before σ hσ y hy.1 h1] with n k1 k2
    rw [← k1]; exact k2.causal
  · filter_upwards [b2, H.spacelike σ' hσ' y hy.1 h2] with n k1 k2
    rw [← k1]; exact fun k => k2.not_causal k.causal

/-- A later probe of `z`: a sample in `D` that is spacelike separated from `z` and strictly after a sample in `V`. The
event at its place on the future light cone of `z` is in the interior of `D`. -/
structure LaterProbe (S D V : Set (ℝ × W)) (z y : ℝ × W) : Prop where
  mem : y ∈ S ∩ D
  spacelike : Spacelike z y
  after : ∃ σ ∈ S ∩ V, Before σ y
  cone : D ∈ 𝓝 (z.1 + dist z.2 y.2, y.2)

/-- The graph of a later probe: two samples are neighbors if they are separated by events after the probe. The direction
of the probe almost vanishes on the difference of their images. -/
theorem Samples.exists_graph (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)
    (hP : P.2.1 ∈ N.dom) (hW : ShortestPaths W) (hN : NonBranching W) (h3 : ThreePoints W) (hS : Dense S) {B : Set W}
    (hB : IsOpen B) (hext : ExtendableIn B) (hzB : z.2 ∈ B) (hyB : y.2 ∈ B) (hz : z ∈ S) (hV : V ∈ 𝓝 z)
    (hVP : ∀ σ ∈ S ∩ V, N.TendsTo l φ σ P) (hy : LaterProbe S D V z y) (hne : ¬ N.TendsTo l φ y P) :
    ∃ f, N.IsPastDirection l (fun n => φ n y) P f ∧ ∃ r : ℝ × W → ℝ × W → Prop,
      (∀ᶠ δ : ℝ in 𝓝[>] 0, LocalIn r (box z δ)) ∧ ∀ σ ∈ S ∩ V, ∀ σ' ∈ S ∩ V, r σ σ' → ∀ a a' : ℕ → ℝ × ℝ × F,
        Tendsto a l (𝓝 P) → Tendsto a' l (𝓝 P) → (∀ᶠ n in (l : Filter ℕ), N.event n (a n) = φ n σ) →
        (∀ᶠ n in (l : Filter ℕ), N.event n (a' n) = φ n σ') →
        ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), |f (a n - a' n)| ≤ ε * ‖a n - a' n‖ := by
  obtain ⟨σ₀, hσ₀, h0⟩ := hy.after
  have hzV := mem_of_mem_nhds hV
  obtain ⟨f, hf⟩ := H.exists_direction hX hl hP hy.mem hne hσ₀.1 hz h0 hy.spacelike (hVP _ hσ₀) (hVP z ⟨hz, hzV⟩)
  refine ⟨f, hf, ?_⟩
  set d := dist z.2 y.2 with hd
  have hs := abs_lt.1 hy.spacelike
  rw [← hd] at hs
  have hd0 : 0 < d := (abs_nonneg _).trans_lt hy.spacelike
  -- events after `y` that are spacelike separated from an event close to `z`
  let 𝒴 : Set (ℝ × W) := D ∩ ({y' | Before y y'} ∩ {y' | ∃ v ∈ interior V, Spacelike v y'})
  have h𝒴 : 𝒴 ∈ 𝓝 (z.1 + d, y.2) := by
    refine inter_mem hy.cone (inter_mem ?_ ?_)
    · refine Before.eventually_right ?_
      simp only [Before, dist_self]
      linarith [hs.1]
    · have k : Tendsto (fun δ : ℝ => (z.1 + δ, z.2)) (𝓝[>] 0) (𝓝 z) := by
        have k : Continuous fun δ : ℝ => (z.1 + δ, z.2) := by fun_prop
        have k' := k.tendsto 0
        rw [add_zero] at k'
        exact k'.mono_left nhdsWithin_le_nhds
      obtain ⟨δ, k1, k2, k3⟩ := ((k.eventually_mem (interior_mem_nhds.2 hV)).and
        (Ioo_mem_nhdsGT hd0)).exists
      have k4 : Spacelike (z.1 + δ, z.2) (z.1 + d, y.2) := by
        simp only [Spacelike]
        rw [abs_lt]; constructor <;> linarith
      exact k4.eventually_right.mono fun y' k => ⟨_, k1, k⟩
  -- the images of these events have the same direction
  have key : ∀ y' ∈ 𝒴 ∩ S, ∃ f', N.IsPastDirection l (fun n => φ n y') P f' ∧ ∃ c > (0 : ℝ), f' = c • f := by
    rintro y' ⟨⟨k1, k2, v, k3, k4⟩, k5⟩
    have k6 := H.before y hy.mem.1 y' k5 k2
    obtain ⟨σ, ⟨hσ1, hσ2⟩, hσ3⟩ := hS.inter_open_nonempty _ (isOpen_interior.inter
      (isOpen_spacelike.preimage (by fun_prop : Continuous fun v => (v, y')))) ⟨v, k3, k4⟩
    have hσ : σ ∈ S ∩ V := ⟨hσ3, interior_subset hσ1⟩
    obtain ⟨f', hf'⟩ := H.exists_direction hX hl hP ⟨k5, k1⟩ (fun ⟨b, b1, b2⟩ => hf.not_tendsto hl hP b1 (by
      filter_upwards [b2, k6] with n c1 c2
      rw [c1]; exact c2.causal)) hσ₀.1 hσ3 (h0.trans k2) hσ2 (hVP _ hσ₀) (hVP _ hσ)
    exact ⟨f', hf', hf.proportional hf' (k6.mono fun _ k => k.causal)⟩
  refine ⟨Separates (𝒴 ∩ S), localIn_separates hW hN h3 hS (fun k => ?_) ?_ h𝒴, ?_⟩
  · rw [hd, k, dist_self] at hd0; exact lt_irrefl _ hd0
  · obtain ⟨r, hr, hext⟩ := hext
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    have hyz : y.2 ≠ z.2 := fun k => by rw [hd, k, dist_self] at hd0; exact lt_irrefl _ hd0
    filter_upwards [hB.mem_nhds hyB, isOpen_ne.mem_nhds hyz] with x hx hx' using hext x hx _ hzB hx' δ hδ.1.le hδ.2
  · -- one of the two inequalities
    have one : ∀ {σ σ' : ℝ × W}, σ ∈ S → σ' ∈ S → (∃ y' ∈ 𝒴 ∩ S, Before σ y' ∧ Spacelike σ' y') →
        ∀ {a a' : ℕ → ℝ × ℝ × F}, Tendsto a l (𝓝 P) → Tendsto a' l (𝓝 P) →
        (∀ᶠ n in (l : Filter ℕ), N.event n (a n) = φ n σ) → (∀ᶠ n in (l : Filter ℕ), N.event n (a' n) = φ n σ') →
        ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), -(ε * ‖a n - a' n‖) ≤ f (a n - a' n) := by
      rintro σ σ' hσ hσ' ⟨y', hy', k1, k2⟩ a a' ha ha' hn hn' ε hε
      obtain ⟨f', hf', c, hc, rfl⟩ := key y' hy'
      have k3 := hf'.compare a a' ha ha' (by
          filter_upwards [hn, H.before σ hσ y' hy'.2 k1] with n c1 c2
          rw [c1]; exact c2.causal) (by
          filter_upwards [hn', H.spacelike σ' hσ' y' hy'.2 k2] with n c1 c2
          rw [c1]; exact c2.not_causal) (c * ε) (by positivity)
      filter_upwards [k3] with n k3
      rw [smul_apply, smul_eq_mul, mul_assoc, ← mul_neg] at k3
      exact le_of_mul_le_mul_left k3 hc
    intro σ hσ σ' hσ' hr a a' ha ha' hn hn' ε hε
    filter_upwards [one hσ.1 hσ'.1 hr.1 ha ha' hn hn' ε hε, one hσ'.1 hσ.1 hr.2 ha' ha hn' hn ε hε] with n k1 k2
    rw [← neg_sub (a n), map_neg, norm_neg] at k2
    exact abs_le.2 ⟨k1, by linarith⟩

/-! ### Earlier probes -/

/-- The reflection in time as a homeomorphism. -/
def reflectHomeo (W : Type) [MetricSpace W] : (ℝ × W) ≃ₜ (ℝ × W) := (Homeomorph.neg ℝ).prodCongr (.refl W)

omit [MetricSpace W] in
theorem reflect_reflect (p : ℝ × W) : reflect (reflect p) = p := Prod.ext (neg_neg _) rfl

theorem spacelike_reflect {p p' : ℝ × W} : Spacelike (reflect p) (reflect p') ↔ Spacelike p' p := by
  simp only [Spacelike, reflect, dist_comm p.2, neg_sub_neg]

theorem Samples.reverse (H : N.Samples l S D φ) :
    N.reverse.Samples l (reflect ⁻¹' S) (reflect ⁻¹' D) fun n p => reflect (φ n (reflect p)) where
  before p hp p' hp' h := (H.before _ hp' _ hp (before_reflect.2 h)).mono fun _ => before_reflect.2
  spacelike p hp p' hp' h := (H.spacelike _ hp' _ hp (spacelike_reflect.2 h)).mono fun _ => spacelike_reflect.2
  near p hp := (H.near _ hp).mono fun n ⟨h1, h2⟩ => by
    refine ⟨by change |-(φ n (reflect p)).1| ≤ N.β / 3; rwa [abs_neg], ?_⟩
    have e : C.axis ((N.θ n).1, -(N.θ n).2) 0 = C.axis (N.θ n) 0 := by
      have := C.axis_neg (N.θ n).1 (N.θ n).2 0; rwa [neg_zero] at this
    change dist ((extChartAt 𝓘(ℝ, E) q).symm (C.axis ((N.θ n).1, -(N.θ n).2) 0)) (φ n (reflect p)).2 ≤ N.β / 3
    rwa [e]

omit [MetricSpace W] in
theorem TendsTo.reverse (h : N.TendsTo l φ y P) :
    N.reverse.TendsTo l (fun n p => reflect (φ n (reflect p))) (reflect y) (flip P) :=
  let ⟨a, h1, h2⟩ := h
  ⟨fun n => flip (a n), (flip.continuous.tendsto _).comp h1, h2.mono fun n k => by
    rw [N.reverse_event, k]; simp only [reflect_reflect]⟩

omit [MetricSpace W] in
theorem TendsTo.of_reverse (h : N.reverse.TendsTo l (fun n p => reflect (φ n (reflect p))) (reflect y) (flip P)) :
    N.TendsTo l φ y P := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨fun n => flip (a n), ?_, h2.mono fun n k => ?_⟩
  · have k := (flip (F := F)).continuous.tendsto (flip P)
    rw [flip_flip] at k
    exact k.comp h1
  · have k1 := N.reverse_event (n := n) (P := flip (a n))
    rw [flip_flip, k] at k1
    simp only [reflect_reflect] at k1
    rw [← reflect_reflect (N.event n _), ← k1, reflect_reflect]

/-- An earlier probe of `z`. -/
structure EarlierProbe (S D V : Set (ℝ × W)) (z y : ℝ × W) : Prop where
  mem : y ∈ S ∩ D
  spacelike : Spacelike z y
  before : ∃ σ ∈ S ∩ V, Before y σ
  cone : D ∈ 𝓝 (z.1 - dist z.2 y.2, y.2)

theorem EarlierProbe.reverse (h : EarlierProbe S D V z y) :
    LaterProbe (reflect ⁻¹' S) (reflect ⁻¹' D) (reflect ⁻¹' V) (reflect z) (reflect y) where
  mem := by simpa only [mem_inter_iff, mem_preimage, reflect_reflect] using h.mem
  spacelike := spacelike_reflect.2 h.spacelike.symm
  after :=
    let ⟨σ, h1, h2⟩ := h.before
    ⟨reflect σ, by simpa only [mem_inter_iff, mem_preimage, reflect_reflect] using h1, before_reflect.2 h2⟩
  cone := by
    refine (reflectHomeo W).continuous.continuousAt.preimage_mem_nhds ?_
    have e : reflectHomeo W ((reflect z).1 + dist (reflect z).2 (reflect y).2, (reflect y).2) =
        (z.1 - dist z.2 y.2, y.2) := Prod.ext (by change -(-z.1 + dist z.2 y.2) = _; ring) rfl
    rw [e]; exact h.cone

/-- `f` is the direction at `P` of the limit of the futures of the events `y n`. It is not positive on the future
directed timelike vectors, as for pasts. -/
def IsFutureDirection (N : Magnified C A v₀ ρ K) (l : Filter ℕ) (y : ℕ → ℝ × X) (P : ℝ × ℝ × F)
    (f : ℝ × ℝ × F →L[ℝ] ℝ) : Prop :=
  N.reverse.IsPastDirection l (fun n => reflect (y n)) (flip P) (-(f.comp (flip (F := F)).toContinuousLinearMap))

theorem localIn_reflect {r : ℝ × W → ℝ × W → Prop} {δ : ℝ} (h : LocalIn r (box (reflect z) δ)) :
    LocalIn (fun p p' => r (reflect p) (reflect p')) (box z δ) := by
  have hbox : ∀ {z p : ℝ × W}, p ∈ box z δ → reflect p ∈ box (reflect z) δ :=
    fun {z p} hp => ⟨⟨by change -z.1 - δ ≤ -p.1; linarith [hp.1.2], by change -p.1 ≤ -z.1 + δ; linarith [hp.1.1]⟩, hp.2⟩
  intro w hw
  obtain ⟨w', hw', k⟩ := h _ (hbox hw)
  refine ⟨reflect w', by simpa only [reflect_reflect] using hbox hw', ?_⟩
  have k1 : Continuous fun p : (ℝ × W) × (ℝ × W) => (reflect p.1, reflect p.2) := by
    unfold reflect; fun_prop
  have k2 := k1.tendsto (w, reflect w')
  simp only [reflect_reflect] at k2
  exact k2.eventually k

/-- The graph of an earlier probe. -/
theorem Samples.exists_graph_earlier (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)
    (hP : P.2.1 ∈ N.dom) (hW : ShortestPaths W) (hN : NonBranching W) (h3 : ThreePoints W) (hS : Dense S) {B : Set W}
    (hB : IsOpen B) (hext : ExtendableIn B) (hzB : z.2 ∈ B) (hyB : y.2 ∈ B) (hz : z ∈ S) (hV : V ∈ 𝓝 z)
    (hVP : ∀ σ ∈ S ∩ V, N.TendsTo l φ σ P) (hy : EarlierProbe S D V z y) (hne : ¬ N.TendsTo l φ y P) :
    ∃ f, N.IsFutureDirection l (fun n => φ n y) P f ∧ ∃ r : ℝ × W → ℝ × W → Prop,
      (∀ᶠ δ : ℝ in 𝓝[>] 0, LocalIn r (box z δ)) ∧ ∀ σ ∈ S ∩ V, ∀ σ' ∈ S ∩ V, r σ σ' → ∀ a a' : ℕ → ℝ × ℝ × F,
        Tendsto a l (𝓝 P) → Tendsto a' l (𝓝 P) → (∀ᶠ n in (l : Filter ℕ), N.event n (a n) = φ n σ) →
        (∀ᶠ n in (l : Filter ℕ), N.event n (a' n) = φ n σ') →
        ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), |f (a n - a' n)| ≤ ε * ‖a n - a' n‖ := by
  have hVz : reflect ⁻¹' V ∈ 𝓝 (reflect z) := by
    refine (reflectHomeo W).continuous.continuousAt.preimage_mem_nhds ?_
    rw [show reflectHomeo W (reflect z) = z from reflect_reflect z]; exact hV
  obtain ⟨g, hg, r, hr, h⟩ := H.reverse.exists_graph hX hl (N.reverse_mem_dom.2 hP) hW hN h3
    (hS.preimage (reflectHomeo W).isOpenMap) hB hext (z := reflect z) (y := reflect y) hzB hyB
    (by simpa only [mem_preimage, reflect_reflect] using hz) hVz
    (fun σ hσ => by
      have k := (hVP (reflect σ) hσ).reverse
      rwa [reflect_reflect] at k) hy.reverse fun k => hne k.of_reverse
  refine ⟨-(g.comp (flip (F := F)).toContinuousLinearMap), ?_, _, hr.mono fun δ k => localIn_reflect k,
    fun σ hσ σ' hσ' hσr a a' ha ha' hn hn' ε hε => ?_⟩
  · have e : -((-(g.comp (flip (F := F)).toContinuousLinearMap)).comp (flip (F := F)).toContinuousLinearMap) = g :=
      ContinuousLinearMap.ext fun w => by simp
    simp only [reflect_reflect] at hg
    rw [IsFutureDirection, e]
    exact hg
  · have k := h (reflect σ) (by simpa only [mem_inter_iff, mem_preimage, reflect_reflect] using hσ) (reflect σ')
      (by simpa only [mem_inter_iff, mem_preimage, reflect_reflect] using hσ') hσr (fun n => flip (a n))
      (fun n => flip (a' n)) ((flip.continuous.tendsto _).comp ha) ((flip.continuous.tendsto _).comp ha')
      (hn.mono fun n k => by rw [N.reverse_event, k, reflect_reflect])
      (hn'.mono fun n k => by rw [N.reverse_event, k, reflect_reflect]) ε hε
    filter_upwards [k] with n k
    rw [← map_sub, norm_flip] at k
    rw [neg_apply, abs_neg]
    exact k

/-! ### All probes have the same direction -/

/-- Lemma 8.7. Two probes of `z` whose images do not converge to `P` have proportional directions at `P`: that of the
past for a later probe, and that of the future for an earlier one. -/
theorem Samples.exists_common_direction (H : N.Samples l S D φ) (hX : ShortestPaths X) (hl : (l : Filter ℕ) ≤ atTop)
    (hP : P.2.1 ∈ N.dom) [CompactSpace W] (hW : ShortestPaths W) (hN : NonBranching W) (h3 : ThreePoints W)
    (hS : Dense S) {B : Set W} (hB : IsOpen B) (hext : ExtendableIn B) (hzB : z.2 ∈ B) (hz : z ∈ S) (hV : V ∈ 𝓝 z)
    (hVP : ∀ σ ∈ S ∩ V, N.TendsTo l φ σ P) : ∃ f : ℝ × ℝ × F →L[ℝ] ℝ, ∀ y : ℝ × W, y.2 ∈ B → ¬ N.TendsTo l φ y P →
      (LaterProbe S D V z y → N.IsPastDirection l (fun n => φ n y) P f) ∧
      (EarlierProbe S D V z y → N.IsFutureDirection l (fun n => φ n y) P f) := by
  -- both kinds of probes have a graph
  let Kind (y : ℝ × W) (p : (ℝ × ℝ × F →L[ℝ] ℝ) → Prop) : Prop :=
    LaterProbe S D V z y ∧ p = N.IsPastDirection l (fun n => φ n y) P ∨
      EarlierProbe S D V z y ∧ p = N.IsFutureDirection l (fun n => φ n y) P
  have graph : ∀ (y : ℝ × W) (p : (ℝ × ℝ × F →L[ℝ] ℝ) → Prop), y.2 ∈ B → Kind y p → ¬ N.TendsTo l φ y P →
      ∃ f, p f ∧ N.IsDirection P f ∧ ∃ r : ℝ × W → ℝ × W → Prop,
      (∀ᶠ δ : ℝ in 𝓝[>] 0, LocalIn r (box z δ)) ∧ ∀ σ ∈ S ∩ V, ∀ σ' ∈ S ∩ V, r σ σ' → ∀ a a' : ℕ → ℝ × ℝ × F,
        Tendsto a l (𝓝 P) → Tendsto a' l (𝓝 P) → (∀ᶠ n in (l : Filter ℕ), N.event n (a n) = φ n σ) →
        (∀ᶠ n in (l : Filter ℕ), N.event n (a' n) = φ n σ') →
        ∀ ε > 0, ∀ᶠ n in (l : Filter ℕ), |f (a n - a' n)| ≤ ε * ‖a n - a' n‖ := by
    rintro y p hyB (⟨hy, rfl⟩ | ⟨hy, rfl⟩) hne
    · obtain ⟨f, hf, h⟩ := H.exists_graph hX hl hP hW hN h3 hS hB hext hzB hyB hz hV hVP hy hne
      exact ⟨f, hf, hf.isDirection, h⟩
    · obtain ⟨f, hf, h⟩ := H.exists_graph_earlier hX hl hP hW hN h3 hS hB hext hzB hyB hz hV hVP hy hne
      refine ⟨f, hf, ?_, h⟩
      have k := IsDirection.of_reverse N hP hf.isDirection
      have e : -((-(f.comp (flip (F := F)).toContinuousLinearMap)).comp (flip (F := F)).toContinuousLinearMap) = f :=
        ContinuousLinearMap.ext fun w => by simp
      rwa [e] at k
  suffices ∃ f, ∀ (y : ℝ × W) (p : (ℝ × ℝ × F →L[ℝ] ℝ) → Prop), y.2 ∈ B → Kind y p → ¬ N.TendsTo l φ y P → p f from
    let ⟨f, h⟩ := this
    ⟨f, fun y h1 h2 => ⟨fun h3 => h y _ h1 (.inl ⟨h3, rfl⟩) h2, fun h3 => h y _ h1 (.inr ⟨h3, rfl⟩) h2⟩⟩
  by_cases h0 : ∃ (y : ℝ × W) (p : (ℝ × ℝ × F →L[ℝ] ℝ) → Prop), y.2 ∈ B ∧ Kind y p ∧ ¬ N.TendsTo l φ y P
  swap
  · exact ⟨0, fun y p h1 h2 h3 => absurd ⟨y, p, h1, h2, h3⟩ h0⟩
  obtain ⟨y₁, p₁, h1, h2, h4⟩ := h0
  obtain ⟨f₁, -, hf₁, r₁, hr₁, g₁⟩ := graph y₁ p₁ h1 h2 h4
  refine ⟨f₁, fun y p h1 h2 h4 => ?_⟩
  obtain ⟨f₂, hf, hf₂, r₂, hr₂, g₂⟩ := graph y p h1 h2 h4
  -- the finite set
  obtain ⟨δ, b1, b2, b3, b4⟩ := (hr₁.and (hr₂.and ((eventually_box_subset (interior_mem_nhds.2 hV)).and
    self_mem_nhdsWithin))).exists
  have b4 : (0 : ℝ) < δ := b4
  obtain ⟨K₀, k1, k2, k3⟩ := exists_finite_connected hS isOpen_interior (isCompact_box z δ) (isPreconnected_box hW z δ)
    ⟨z, mem_box b4.le⟩ b3 (r := ![fun a b => Before a b ∨ Before b a, r₁, r₂]) (by
      intro i
      fin_cases i
      · exact localIn_before b4
      · exact b1
      · exact b2)
  have k1 : ∀ σ ∈ K₀, σ ∈ S ∩ V := fun σ hσ => ⟨(k1 hσ).1, interior_subset (k1 hσ).2⟩
  have k4 : ∀ σ, ∃ a : ℕ → ℝ × ℝ × F, σ ∈ K₀ → Tendsto a l (𝓝 P) ∧
      ∀ᶠ n in (l : Filter ℕ), N.event n (a n) = φ n σ := fun σ => by
    by_cases hσ : σ ∈ K₀
    · obtain ⟨a, ha⟩ := hVP σ (k1 σ hσ); exact ⟨a, fun _ => ha⟩
    · exact ⟨fun _ => 0, fun k => absurd k hσ⟩
  choose a ha using k4
  have hb : ∀ σ ∈ K₀, ∀ σ' ∈ K₀, Before σ σ' →
      ∀ᶠ n in (l : Filter ℕ), Before (N.event n (a σ n)) (N.event n (a σ' n)) := fun σ hσ σ' hσ' h => by
    filter_upwards [H.before σ (k1 σ hσ).1 σ' (k1 σ' hσ').1 h, (ha σ hσ).2, (ha σ' hσ').2] with n c1 c2 c3
    rwa [c2, c3]
  obtain ⟨c, hc, h⟩ := N.proportional_of_connected hl hP hf₂ hf₁ k2 (a := a) (fun σ hσ => (ha σ hσ).1)
    (r := fun a b => Before a b ∨ Before b a) (r₁ := r₂) (r₂ := r₁)
    (fun σ hσ σ' hσ' h => h.imp (hb σ hσ σ' hσ') (hb σ' hσ' σ hσ))
    (fun σ hσ σ' hσ' h => g₂ σ (k1 σ hσ) σ' (k1 σ' hσ') h _ _ (ha σ hσ).1 (ha σ' hσ').1 (ha σ hσ).2 (ha σ' hσ').2)
    (fun σ hσ σ' hσ' h => g₁ σ (k1 σ hσ) σ' (k1 σ' hσ') h _ _ (ha σ hσ).1 (ha σ' hσ').1 (ha σ hσ).2 (ha σ' hσ').2)
    (k3 0).1 (k3 0).2 (k3 2).2 (k3 1).2
  rw [h]
  rcases h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact IsPastDirection.smul hf hc
  have e : -((c • f₂).comp (flip (F := F)).toContinuousLinearMap) =
      c • -(f₂.comp (flip (F := F)).toContinuousLinearMap) := ContinuousLinearMap.ext fun w => by simp
  rw [IsFutureDirection, e]
  exact IsPastDirection.smul hf hc

end Magnified

end PhysicalMemory
