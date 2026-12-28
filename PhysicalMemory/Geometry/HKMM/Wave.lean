module

public import PhysicalMemory.Geometry.HKMM.Product
public import PhysicalMemory.Geometry.WaveRegular
public import PhysicalMemory.Geometry.Through

/-!
# The local map to a plane wave

In the smooth symmetric case of Section 7 the negative of the separation
function is a signed squared interval. Its Hessian at the diagonal gives
the wave metric. This uses only smoothness at the diagonal. The more general
`WaveMap` in the proof of collapse only requires two derivatives.
-/

@[expose] public section

namespace PhysicalMemory

open HKMM Manifold Metric Set Filter Topology Module Bundle
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace WaveForm

/-- Negative timelike convention for the wave interval. -/
def interval (m : WaveForm F) (P Q : ℝ × ℝ × F) : ℝ := -m.sep P Q

/-- The metric square recovered from the wave interval. -/
noncomputable def square (m : WaveForm F) (P v : ℝ × ℝ × F) : ℝ := hessian m.interval P v v / 2

/-- Symmetry is imposed on the quadratic evaluations, independently of the
choice of bilinear representatives for the forms. -/
def SymmetricSep (m : WaveForm F) : Prop :=
  ∀ P Q : ℝ × ℝ × F, P.2.1 ∈ m.dom → Q.2.1 ∈ m.dom → m.sep P Q = m.sep Q P

private theorem lorentz_of_wave {B : (ℝ × ℝ × F) →L[ℝ] (ℝ × ℝ × F) →L[ℝ] ℝ}
    (hs : ∀ v w, B v w = B w v) (he : ∀ v, B v (1,0,0) = -v.2.1)
    (h : ∀ v, v.2.1 = 0 → ‖v.2.2‖ ^ 2 ≤ B v v) : Lorentz B := by
  let b : ℝ × ℝ × F := (0,1,0)
  let e : ℝ × ℝ × F := (1,0,0)
  let t := B b b / 2 + 1
  let a := b + t • e
  have hb : B b e = -1 := he b
  have hee : B e e = 0 := by simpa [e] using he e
  have ha : B a a < 0 := by
    simp only [a,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hs e b,hb,hee,t]
    linarith
  have ha1 : a.2.1 = 1 := by simp [a,b,e]
  refine ⟨a,ha,fun v hv h0 => ?_⟩
  by_cases hd : v.2.1 = 0
  · have hz : v.2.2 ≠ 0 := by
      intro hz
      have hv' : v = v.1 • e := by ext <;> simp [e,hd,hz]
      have hae : B a e = -1 := (he a).trans (congrArg Neg.neg ha1)
      have hva : v.1 = 0 := by
        rw [hv',map_smul,hae,smul_eq_mul] at h0
        simpa using h0
      exact hv (hv'.trans (by simp [hva]))
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hz) 2) (h v hd)
  · have hn := h (v - v.2.1 • a) (by simp [ha1])
    have hn' := le_trans (sq_nonneg _) hn
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hs v a,h0] at hn'
    linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) ha]

variable {m : WaveForm F} {P : ℝ × ℝ × F}

theorem SymmetricSep.timelike (hm : m.SymmetricSep) {Q : ℝ × ℝ × F}
    (hP : P.2.1 ∈ m.dom) (hQ : Q.2.1 ∈ m.dom) :
    m.interval P Q < 0 ↔ m.Before P Q ∨ m.Before Q P := by
  rw [interval,neg_lt_zero, Before, Before, hm Q P hQ hP, ← or_and_right]
  refine ⟨fun h => ⟨?_,h⟩, And.right⟩
  refine lt_or_gt_of_ne fun he => ?_
  simp only [sep, ← he, sub_self, mul_zero, zero_sub, neg_pos] at h
  exact h.not_ge (m.diag_nonneg _ hP _)

theorem contDiffAt_interval {k : ℕ∞ω}
    (h : ContDiffAt ℝ k (Function.uncurry m.form) (P.2.1,P.2.1)) :
    ContDiffAt ℝ k (Function.uncurry m.interval) (P,P) := by
  let args (z : (ℝ × ℝ × F) × (ℝ × ℝ × F)) := (z.1.2.1,z.2.2.1)
  let w (z : (ℝ × ℝ × F) × (ℝ × ℝ × F)) := (z.1.2.2,z.2.2.2)
  have sw : ContDiffAt ℝ k w (P,P) := by unfold w; fun_prop
  have sf := ContDiffAt.comp (g := Function.uncurry m.form) (f := args) (P,P)
    h (by unfold args; fun_prop)
  exact ((show ContDiffAt ℝ k (fun z : (ℝ × ℝ × F) × (ℝ × ℝ × F) =>
    (z.2.1-z.1.1) * (z.2.2.1-z.1.2.1)) (P,P) by fun_prop).sub
      ((sf.clm_apply sw).clm_apply sw)).neg

theorem SymmetricSep.lorentz (hm : m.SymmetricSep) (hP : P.2.1 ∈ m.dom)
    (sm : ContDiffAt ℝ 2 (Function.uncurry m.interval) (P,P)) :
    (∀ᶠ x in 𝓝 P, m.interval x x = 0) ∧
    (∀ᶠ z in 𝓝 (P,P), m.interval z.1 z.2 = m.interval z.2 z.1) ∧ Lorentz (hessian m.interval P) := by
  have hn : ∀ᶠ x : ℝ × ℝ × F in 𝓝 P, x.2.1 ∈ m.dom :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (m.isOpen_dom.eventually_mem hP)
  have diag : ∀ᶠ x in 𝓝 P, m.interval x x = 0 := by
    filter_upwards [hn] with x hx
    simp [interval,sep,m.diag_eq_zero _ hx]
  have symm : ∀ᶠ z in 𝓝 (P,P), m.interval z.1 z.2 = m.interval z.2 z.1 := by
    filter_upwards [hn.prod_nhds hn] with z hz using congrArg Neg.neg (hm _ _ hz.1 hz.2)
  have sp : ContDiffAt ℝ 2 (fun x => m.interval x P) P :=
    ContDiffAt.comp (g := Function.uncurry m.interval) (f := fun x => (x,P)) P
      sm (contDiffAt_id.prodMk contDiffAt_const)
  let B := hessian m.interval P
  have hs : ∀ v w, B v w = B w v := sp.isSymmSndFDerivAt (by simp)
  have lim (v : ℝ × ℝ × F) : Tendsto (fun t : ℝ => m.interval (P + t • v) P / t^2)
      (𝓝[>] 0) (𝓝 (B v v / 2)) :=
    quadratic_limit sp diag.self_of_nhds (normal_diag_of sm diag symm).self_of_nhds
      (c := fun t => P + t • v) (by fun_prop) (by simp) (v := v)
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add P)
  have hl : Lorentz B := by
    refine lorentz_of_wave hs ?_ ?_
    · let e : ℝ × ℝ × F := (1,0,0)
      have shift (v : ℝ × ℝ × F) : B (v+e) (v+e) / 2 = B v v / 2 - v.2.1 := by
        refine tendsto_nhds_unique (lim (v+e)) ((lim v).sub_const _ |>.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ne_of_gt ht
        simp only [interval,sep,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,e,add_zero]
        field_simp
        ring
      have hee : B e e = 0 := by
        have h := shift 0
        simp only [zero_add,map_zero,Prod.snd_zero,Prod.fst_zero] at h
        linarith
      intro v
      have h := shift v
      simp only [map_add,add_apply,hs e v,hee] at h
      change B v e = _
      linarith
    · intro v hv
      suffices ‖v.2.2‖ ^ 2 / 2 ≤ B v v / 2 by linarith
      refine ge_of_tendsto (lim v) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      simp only [interval,sep,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        hv,mul_zero,add_zero,sub_self,zero_sub,neg_neg]
      rw [le_div_iff₀ (pow_pos ht0 2)]
      have h := m.le_diag hP (P.2.2 + t • v.2.2,P.2.2)
      rw [add_sub_cancel_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h
      linarith
  exact ⟨diag,symm,hl⟩

end WaveForm

namespace WaveMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] [IsRiemannianManifold 𝓘(ℝ, E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
  {m : WaveForm F} {O : Set (ℝ × X)} {Ψ : ℝ × X → ℝ × ℝ × F}

/-- The image is open, the two maps are of class n and the differential
scales the squared metric by a positive factor. -/
def ConformalOn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (m : WaveForm F) (O : Set (ℝ × X)) (Ψ : ℝ × X → ℝ × ℝ × F) (n : ℕ∞ω) : Prop :=
    IsOpen (Ψ '' O) ∧ ContMDiffOn (𝓔 E) 𝓘(ℝ, ℝ × ℝ × F) n Ψ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × F) (𝓔 E) n (waveInv O Ψ) (Ψ '' O) ∧
      ∀ a ∈ O, ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ × E,
        m.square (Ψ a) (mfderiv (𝓔 E) 𝓘(ℝ, ℝ × ℝ × F) Ψ a v) = c * lorentzForm a v

private theorem conformalOn {n : ℕ∞ω} (h : WaveMap m O Ψ) (hm : m.SymmetricSep)
    (hn : 2 ≤ finrank ℝ E) (hd : finrank ℝ E = finrank ℝ F + 1)
    (reg : n = 2 ∨ n = ∞ ∧ ∀ v ∈ m.dom, ContDiffAt ℝ ∞ (Function.uncurry m.form) (v,v)) :
    ConformalOn E m O Ψ n := by
  have hn2 : 2 ≤ n := by rcases reg with rfl|⟨rfl,-⟩ <;> simp
  have ho : IsOpen (Ψ '' O) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a,ha,rfl⟩
    exact h.image_mem_nhds hd ha (h.isOpen.mem_nhds ha)
  let f : OpenPartialHomeomorph (ℝ × X) (ℝ × ℝ × F) := {
    toFun := Ψ
    invFun := waveInv O Ψ
    source := O
    target := Ψ '' O
    map_source' := fun x hx => mem_image_of_mem _ hx
    map_target' := fun _ hy => (waveInv_spec hy).1
    left_inv' := fun _ hx => h.symm_apply hx
    right_inv' := fun _ hy => (waveInv_spec hy).2
    continuousOn_toFun := h.continuousOn
    continuousOn_invFun := by
      rintro _ ⟨x,hx,rfl⟩
      exact (h.continuousAt_symm hd hx).continuousWithinAt
    open_source := h.isOpen
    open_target := ho }
  have key (a : ℝ × X) (ha : a ∈ O) :
      ContMDiffAt (𝓔 E) 𝓘(ℝ, ℝ × ℝ × F) n Ψ a ∧
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × F) (𝓔 E) n (waveInv O Ψ) (Ψ a) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ × E,
        m.square (Ψ a) (mfderiv (𝓔 E) 𝓘(ℝ, ℝ × ℝ × F) Ψ a v) = c * lorentzForm a v := by
    obtain ⟨σ,hσ⟩ := product_intervals (E := E) a
    have hm' := h.mem a ha
    have sm : ContDiffAt ℝ 2 (Function.uncurry m.interval) (Ψ a,Ψ a) :=
      WaveForm.contDiffAt_interval (h.contDiffOn.contDiffAt
        ((m.isOpen_dom.prod m.isOpen_dom).mem_nhds ⟨hm',hm'⟩))
    obtain ⟨diag,symm,hL⟩ := hm.lorentz hm' sm
    let φ := coords (𝓔 E) a
    let p := φ a
    let g := φ.symm.trans f
    have hx : a ∈ φ.source := coords_mem _ _
    have hp : φ.symm p = a := φ.left_inv hx
    have he : g p = Ψ a := congrArg Ψ hp
    have hg : p ∈ g.source := ⟨φ.map_source hx,show φ.symm p ∈ O by rwa [hp]⟩
    have hs : SameSign g σ m.interval p := by
      have ht : ∀ᶠ z in 𝓝 (p,p), σ z.1 z.2 < 0 ↔
          Before (φ.symm z.1) (φ.symm z.2) ∨ Before (φ.symm z.2) (φ.symm z.1) := hσ.timelike
      have hu := g.open_source.eventually_mem hg
      filter_upwards [ht,hu.prod_nhds hu] with ⟨x,y⟩ hz hxy
      have h₁ : φ.symm x ∈ O := hxy.1.2
      have h₂ : φ.symm y ∈ O := hxy.2.2
      exact hz.trans ((or_congr (h.before _ h₁ _ h₂) (h.before _ h₂ _ h₁)).trans
        (hm.timelike (h.mem _ h₁) (h.mem _ h₂)).symm)
    have dim : finrank ℝ (ℝ × ℝ × F) = finrank ℝ (ℝ × E) := by simp [finrank_prod,hd,add_comm]
    have both : ContDiffAt ℝ n g p ∧ ContDiffAt ℝ n g.symm (Ψ a) := by
      rcases reg with rfl|⟨rfl,hsmooth⟩
      · have : Nontrivial F := finrank_pos_iff.mp (show 0 < finrank ℝ F by omega)
        obtain ⟨C,-⟩ := exists_rayChart (E := E) a.2
        obtain ⟨r,hr,hr',ht⟩ := C.exists_through
        let U := O ∩ Prod.snd ⁻¹' ball a.2 r
        have hU : IsOpen U := h.isOpen.inter (isOpen_ball.preimage continuous_snd)
        have haU : a ∈ U := ⟨ha,mem_ball_self hr⟩
        have h' : WaveMap m U Ψ := h.mono hU inter_subset_left
        obtain ⟨hi,hf⟩ := h'.contDiffAt C (r₁ := r) ⟨hr,hr',ht⟩ (fun _ hu => hu.2) hd haU
        refine ⟨hf,hi.congr_of_eventuallyEq ?_⟩
        filter_upwards [h.image_mem_nhds hd ha (hU.mem_nhds haU)]
        rintro _ ⟨x,hx,rfl⟩
        change C.event (waveInv O Ψ (Ψ x)) = C.event (waveInv U Ψ (Ψ x))
        rw [h.symm_apply hx.1,h'.symm_apply hx]
      · have hτ : IntervalAt m.interval (Ψ a) := by
          have ht : ContDiffAt ℝ 2 (fun y => m.interval y (Ψ a)) (Ψ a) :=
            ContDiffAt.comp (g := Function.uncurry m.interval) (f := fun y => (y,Ψ a)) _ sm
              (contDiffAt_id.prodMk contDiffAt_const)
          exact ⟨WaveForm.contDiffAt_interval (hsmooth _ hm'),diag,symm,
            hL.nonsingular (ht.isSymmSndFDerivAt (by simp))⟩
        obtain ⟨hf,hi,-⟩ := local_hkmm (f := g) (τ := m.interval) (p := p) hσ.toIntervalAt
          (by rw [he]; exact hτ) hσ.signature (by rw [he]; exact hL)
          (by rw [finrank_prod,finrank_self]; omega) dim hg hs
        exact ⟨hf,he ▸ hi⟩
    obtain ⟨hf,hi⟩ := both
    obtain ⟨c,hc,eq⟩ := conformal_of_regular (f := g) (τ := m.interval) (p := p) hσ.toIntervalAt
      (by rw [he]; exact sm) (by rw [he]; exact diag) (by rw [he]; exact symm) hσ.signature
      (by rw [he]; exact hL) dim hg hs (hf.of_le hn2) (by rw [he]; exact hi.of_le hn2)
    have hΨ : ContMDiffAt (𝓔 E) 𝓘(ℝ, ℝ × ℝ × F) n Ψ a :=
      contMDiffAt_iff.mpr ⟨f.continuousAt ha,hf.contDiffWithinAt⟩
    refine ⟨hΨ,?_,c,hc,fun v => ?_⟩
    · refine contMDiffAt_iff.mpr ⟨h.continuousAt_symm hd ha,?_⟩
      rw [h.symm_apply ha]
      exact hi.contDiffWithinAt
    · have hd' : HasFDerivAt g
          (show (ℝ × E) →L[ℝ] (ℝ × ℝ × F) from mfderiv (𝓔 E) 𝓘(ℝ, ℝ × ℝ × F) Ψ a) p := by
        have hd' := (hΨ.mdifferentiableAt (ne_of_gt (zero_lt_two.trans_le hn2))).hasMFDerivAt.2
        rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ] at hd'
        exact hd'
      have ev := eq v
      rw [he,hd'.fderiv] at ev
      exact (congrArg (· / 2) (ev.trans (congrArg (c * ·) (hσ.metric v)))).trans (by ring)
  refine ⟨ho,fun a ha => (key a ha).1.contMDiffWithinAt,?_,fun a ha => (key a ha).2.2⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (key a ha).2.1.contMDiffWithinAt

/-- The regularity step of Proposition magnify for a smooth symmetric wave.
Smoothness of the coefficients is only needed at equal wave parameters. -/
theorem hkmm (h : WaveMap m O Ψ) (hm : m.SymmetricSep)
    (sm : ∀ v ∈ m.dom, ContDiffAt ℝ ∞ (Function.uncurry m.form) (v,v))
    (hn : 2 ≤ finrank ℝ E) (hd : finrank ℝ E = finrank ℝ F + 1) :
    ConformalOn E m O Ψ ∞ :=
  conformalOn h hm hn hd (.inr ⟨rfl,sm⟩)

/-- The conformal conclusion for a symmetric limit wave with just two derivatives. -/
theorem conformal (h : WaveMap m O Ψ) (hm : m.SymmetricSep)
    (hn : 2 ≤ finrank ℝ E) (hd : finrank ℝ E = finrank ℝ F + 1) :
    ConformalOn E m O Ψ 2 :=
  conformalOn h hm hn hd (.inl rfl)

end WaveMap

end PhysicalMemory
