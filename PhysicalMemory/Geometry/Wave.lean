module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicalMemory.Geometry.Extension

/-!
# The order of a plane wave

The points are triples `(u, v, ζ)`. The order is given by the function
`S(P, P') = (u' - u) (v' - v) - m_{v, v'}[ζ, ζ']` with quadratic forms `m_{v, v'}`. These are the limits of the orders
close to a light ray, see `Magnify.lean`. We derive the properties of `CausalOrder` from estimates for the forms, from
transitivity, and from the existence of points between two given ones.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

/-- The quadratic forms of a plane wave, for `v` and `v'` in `dom`. -/
structure WaveForm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  dom : Set ℝ
  form : ℝ → ℝ → F × F →L[ℝ] F × F →L[ℝ] ℝ
  isOpen_dom : IsOpen dom
  ordConnected : dom.OrdConnected
  continuousOn : ContinuousOn (fun x : ℝ × ℝ => form x.1 x.2) (dom ×ˢ dom)
  near : ∀ v ∈ dom, ∀ v' ∈ dom, ∀ w, |form v v' w w - ‖w.1 - w.2‖ ^ 2| ≤ (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / 8
  diag_nonneg : ∀ v ∈ dom, ∀ w, 0 ≤ form v v w w
  diag_eq_zero : ∀ v ∈ dom, ∀ z, form v v (z, z) (z, z) = 0
  /-- The derivative in `v'` vanishes for `v' = v` and `ζ' = ζ`. -/
  flat : ∀ v ∈ dom, ∀ z, ∀ ε > 0, ∀ᶠ x : (ℝ × ℝ) × (F × F) in 𝓝 ((v, v), (z, z)),
    -(ε * |x.1.1 - x.1.2|) ≤ form x.1.1 x.1.2 x.2 x.2
  flat_diag : ∀ v ∈ dom, ∀ z, ∀ ε > 0, ∀ᶠ x : ℝ × ℝ in 𝓝 (v, v), form x.1 x.2 (z, z) (z, z) ≤ ε * |x.1 - x.2|
  lower : ∀ a ∈ dom, ∀ b ∈ dom, ∀ B, ∃ K ≥ 0, ∀ v ∈ Icc a b, ∀ v' ∈ Icc a b, ∀ w, ‖w‖ ≤ B →
    -(K * |v - v'|) ≤ form v v' w w

namespace WaveForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : WaveForm F) {P Q R : ℝ × ℝ × F}

/-- The function `S`. -/
def sep (P Q : ℝ × ℝ × F) : ℝ :=
  (Q.1 - P.1) * (Q.2.1 - P.2.1) - m.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (P.2.2, Q.2.2)

/-- The strict order. -/
def Before (P Q : ℝ × ℝ × F) : Prop := P.2.1 < Q.2.1 ∧ 0 < m.sep P Q

/-- The causal order. -/
def Le (P Q : ℝ × ℝ × F) : Prop := P.2.1 ≤ Q.2.1 ∧ 0 ≤ m.sep P Q ∧ (P.2.1 = Q.2.1 → P.1 ≤ Q.1)

/-- The points. -/
abbrev Point := {P : ℝ × ℝ × F // P.2.1 ∈ m.dom}

variable {m}

theorem Before.le (h : m.Before P Q) : m.Le P Q := ⟨h.1.le, h.2.le, fun k => absurd k h.1.ne⟩

variable (m) in
theorem sep_add_left (P Q : ℝ × ℝ × F) (δ : ℝ) :
    m.sep (P.1 + δ, P.2) Q = m.sep P Q - δ * (Q.2.1 - P.2.1) := by simp only [sep]; ring

variable (m) in
theorem sep_add_right (P Q : ℝ × ℝ × F) (δ : ℝ) :
    m.sep P (Q.1 + δ, Q.2) = m.sep P Q + δ * (Q.2.1 - P.2.1) := by simp only [sep]; ring

/-- On the diagonal the form depends on the difference. -/
theorem le_diag {v : ℝ} (hv : v ∈ m.dom) (w : F × F) : ‖w.1 - w.2‖ ^ 2 / 2 ≤ m.form v v w w := by
  set x : F × F := (w.1 - w.2, 0)
  set n : F × F := (w.2, w.2)
  have h1 : ∀ t : ℝ, 0 ≤ m.form v v x x + t * (m.form v v x n + m.form v v n x) := fun t => by
    have k := m.diag_nonneg v hv (x + t • n)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at k
    rw [m.diag_eq_zero v hv w.2] at k
    linarith
  have h2 : m.form v v x n + m.form v v n x = 0 := by
    by_contra h
    have k := h1 (-(m.form v v x x + 1) / (m.form v v x n + m.form v v n x))
    rw [div_mul_cancel₀ _ h] at k
    linarith
  have h3 : m.form v v w w = m.form v v x x := by
    have k : w = x + n := by simp [x, n]
    rw [k]
    simp only [map_add, add_apply]
    rw [m.diag_eq_zero v hv w.2]
    linarith
  have h4 := (abs_le.1 (m.near v hv v hv x)).1
  simp only [x, sub_zero, norm_zero] at h4
  rw [h3]
  nlinarith [sq_nonneg ‖w.1 - w.2‖]

theorem Le.eq_of_eq (hP : P.2.1 ∈ m.dom) (h : m.Le P Q) (hv : P.2.1 = Q.2.1) : P.2 = Q.2 ∧ P.1 ≤ Q.1 := by
  refine ⟨Prod.ext hv ?_, h.2.2 hv⟩
  have h1 := h.2.1
  rw [sep, ← hv, sub_self, mul_zero, zero_sub] at h1
  have h2 := le_diag hP (P.2.2, Q.2.2)
  have h3 : ‖P.2.2 - Q.2.2‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

theorem le_of_line (hP : P.2.1 ∈ m.dom) (h : P.2 = Q.2) (hu : P.1 ≤ Q.1) : m.Le P Q := by
  refine ⟨(congrArg Prod.fst h).le, ?_, fun _ => hu⟩
  rw [sep, ← h, sub_self, mul_zero, m.diag_eq_zero _ hP, sub_zero]

theorem Le.antisymm (hP : P.2.1 ∈ m.dom) (h : m.Le P Q) (h' : m.Le Q P) : P = Q := by
  obtain ⟨h1, h2⟩ := h.eq_of_eq hP (le_antisymm h.1 h'.1)
  exact Prod.ext (le_antisymm h2 (h'.2.2 (le_antisymm h'.1 h.1))) h1

theorem isInducing_val : Topology.IsInducing (Subtype.val : m.Point → ℝ × ℝ × F) := ⟨rfl⟩

theorem continuous_sep : Continuous fun x : m.Point × m.Point => m.sep x.1 x.2 := by
  have h1 : Continuous fun x : m.Point × m.Point => m.form x.1.1.2.1 x.2.1.2.1 :=
    m.continuousOn.comp_continuous (f := fun x : m.Point × m.Point => (x.1.1.2.1, x.2.1.2.1)) (by fun_prop)
      fun x => ⟨x.1.2, x.2.2⟩
  have h2 : Continuous fun x : m.Point × m.Point => (x.1.1.2.2, x.2.1.2.2) := by fun_prop
  exact (by fun_prop : Continuous fun x : m.Point × m.Point =>
    (x.2.1.1 - x.1.1.1) * (x.2.1.2.1 - x.1.1.2.1)).sub ((h1.clm_apply h2).clm_apply h2)

theorem isOpen_before : IsOpen {x : m.Point × m.Point | m.Before x.1 x.2} :=
  (isOpen_lt (f := fun x : m.Point × m.Point => x.1.1.2.1) (g := fun x => x.2.1.2.1) (by fun_prop) (by fun_prop)).inter
    (isOpen_lt continuous_const continuous_sep)

theorem isClosed_le : IsClosed {x : m.Point × m.Point | m.Le x.1 x.2} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hne : (𝓝[{x : m.Point × m.Point | m.Le x.1 x.2}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hS : ∀ᶠ y in 𝓝[{x : m.Point × m.Point | m.Le x.1 x.2}] x, m.Le y.1 y.2 := self_mem_nhdsWithin
  have lim : ∀ {f : m.Point × m.Point → ℝ}, Continuous f →
      Tendsto f (𝓝[{x : m.Point × m.Point | m.Le x.1 x.2}] x) (𝓝 (f x)) := fun hf =>
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨le_of_tendsto_of_tendsto (lim (f := fun y => y.1.1.2.1) (by fun_prop))
    (lim (f := fun y => y.2.1.2.1) (by fun_prop)) (hS.mono fun _ h => h.1),
    ge_of_tendsto (lim continuous_sep) (hS.mono fun _ h => h.2.1), fun hv => ?_⟩
  by_contra hu
  rw [not_le] at hu
  set δ := x.1.1.1 - x.2.1.1
  have hδ : 0 < δ := sub_pos.2 hu
  have hz : x.1.1.2.2 = x.2.1.2.2 := by
    have h1 : 0 ≤ m.sep x.1 x.2 := ge_of_tendsto (lim continuous_sep) (hS.mono fun _ h => h.2.1)
    rw [sep, ← hv, sub_self, mul_zero, zero_sub] at h1
    have h2 := le_diag x.1.2 (x.1.1.2.2, x.2.1.2.2)
    have h3 : ‖x.1.1.2.2 - x.2.1.2.2‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  have h1 : Tendsto (fun y : m.Point × m.Point => ((y.1.1.2.1, y.2.1.2.1), (y.1.1.2.2, y.2.1.2.2)))
      (𝓝[{x : m.Point × m.Point | m.Le x.1 x.2}] x) (𝓝 ((x.1.1.2.1, x.1.1.2.1), (x.1.1.2.2, x.1.1.2.2))) := by
    have k : Continuous fun y : m.Point × m.Point => ((y.1.1.2.1, y.2.1.2.1), (y.1.1.2.2, y.2.1.2.2)) := by fun_prop
    have k1 := (k.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x : m.Point × m.Point | m.Le x.1 x.2}))
    rwa [← hv, ← hz] at k1
  have h2 := h1.eventually (m.flat _ x.1.2 x.1.1.2.2 (δ / 2) (half_pos hδ))
  have h3 := (lim (f := fun y => y.1.1.1 - y.2.1.1) (by fun_prop)).eventually_const_lt (half_lt_self hδ)
  obtain ⟨y, ⟨a1, a2, a3⟩, a4, a5⟩ := (hS.and (h2.and h3)).exists
  simp only at a4 a5
  rcases a1.eq_or_lt with h | h
  · linarith [a3 h]
  · rw [abs_of_neg (sub_neg.2 h)] at a4
    rw [sep] at a2
    nlinarith [mul_pos (sub_pos.2 a5) (sub_pos.2 h)]

omit [NormedSpace ℝ F] in
theorem tendsto_shift (Q : ℝ × ℝ × F) (δ : ℝ → ℝ) (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ((Q.1 + δ e, Q.2) : ℝ × ℝ × F)) (𝓝[>] 0) (𝓝 Q) := by
  have h : Tendsto (fun e => Q.1 + δ e) (𝓝[>] 0) (𝓝 (Q.1 + 0)) := tendsto_const_nhds.add hδ
  rw [add_zero] at h
  exact h.prodMk_nhds tendsto_const_nhds

/-- Numbers for the two next statements. -/
theorem exists_shift (hQ : Q.2.1 ∈ m.dom) {U : Set (ℝ × ℝ × F)} (hU : U ∈ 𝓝 Q) (σ : ℝ) : ∃ δ > 0, ∃ e > 0,
    ((Q.1 + σ * δ, Q.2.1 + σ * e, Q.2.2) : ℝ × ℝ × F) ∈ U ∧ Q.2.1 + σ * e ∈ m.dom ∧
    m.form Q.2.1 (Q.2.1 + σ * e) (Q.2.2, Q.2.2) (Q.2.2, Q.2.2) ≤ δ / 2 * |σ * e| ∧
    m.form (Q.2.1 + σ * e) Q.2.1 (Q.2.2, Q.2.2) (Q.2.2, Q.2.2) ≤ δ / 2 * |σ * e| := by
  have h1 : Tendsto (fun x : ℝ × ℝ => ((Q.1 + σ * x.1, Q.2.1 + σ * x.2, Q.2.2) : ℝ × ℝ × F)) (𝓝 0) (𝓝 Q) :=
    (by fun_prop : Continuous _).tendsto' 0 Q (by simp)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (h1.eventually_mem hU)
  have hδ : 0 < r / 2 := half_pos hr
  have a1 : Tendsto (fun e : ℝ => Q.2.1 + σ * e) (𝓝[>] 0) (𝓝 Q.2.1) :=
    ((by fun_prop : Continuous fun e : ℝ => Q.2.1 + σ * e).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have a2 := (tendsto_const_nhds.prodMk_nhds a1).eventually (m.flat_diag _ hQ Q.2.2 _ (half_pos hδ))
  have a3 := (a1.prodMk_nhds tendsto_const_nhds).eventually (m.flat_diag _ hQ Q.2.2 _ (half_pos hδ))
  obtain ⟨e, ⟨b1, b2⟩, b3, b4, b5⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo 0 (r / 2) from Ioo_mem_nhdsGT hδ).and
    ((a1.eventually_mem (m.isOpen_dom.mem_nhds hQ)).and (a2.and a3))).exists
  refine ⟨r / 2, hδ, e, b1, ?_, b3, ?_, ?_⟩
  · refine h (a := (r / 2, e)) ?_
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg b1.le]
    exact ⟨half_lt_self hr, by linarith⟩
  · simpa using b4
  · simpa using b5

/-- Every point later than `P` is a limit of strictly later points. -/
theorem Le.exists_before_right (hP : P.2.1 ∈ m.dom) (hQ : Q.2.1 ∈ m.dom) (h : m.Le P Q) {U : Set (ℝ × ℝ × F)}
    (hU : U ∈ 𝓝 Q) : ∃ Q' ∈ U, Q'.2.1 ∈ m.dom ∧ m.Before P Q' := by
  rcases h.1.eq_or_lt with hv | hv
  · obtain ⟨h1, h2⟩ := h.eq_of_eq hP hv
    obtain ⟨δ, hδ, e, he, b1, b2, b3, -⟩ := exists_shift hQ hU 1
    simp only [one_mul, abs_of_pos he] at b1 b2 b3
    refine ⟨_, b1, b2, by simp only [hv]; linarith, ?_⟩
    simp only [sep]
    rw [h1, add_sub_cancel_left]
    nlinarith [mul_pos hδ he, mul_nonneg (sub_nonneg.2 h2) he.le]
  · obtain ⟨δ, h1, h2⟩ := (((tendsto_shift Q id (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually_mem hU).and
      self_mem_nhdsWithin).exists
    refine ⟨_, h1, hQ, hv, ?_⟩
    rw [sep_add_right]
    have := mul_pos (show (0 : ℝ) < δ from h2) (sub_pos.2 hv)
    simp only [id]
    linarith [h.2.1]

/-- Every point earlier than `Q` is a limit of strictly earlier points. -/
theorem Le.exists_before_left (hP : P.2.1 ∈ m.dom) (h : m.Le P Q) {U : Set (ℝ × ℝ × F)}
    (hU : U ∈ 𝓝 P) : ∃ P' ∈ U, P'.2.1 ∈ m.dom ∧ m.Before P' Q := by
  rcases h.1.eq_or_lt with hv | hv
  · obtain ⟨h1, h2⟩ := h.eq_of_eq hP hv
    obtain ⟨δ, hδ, e, he, b1, b2, -, b3⟩ := exists_shift hP hU (-1)
    simp only [neg_one_mul, abs_neg, abs_of_pos he] at b1 b2 b3
    refine ⟨_, b1, b2, by simp only [← hv]; linarith, ?_⟩
    simp only [sep]
    rw [← h1]
    nlinarith [mul_pos hδ he, mul_nonneg (sub_nonneg.2 h2) he.le]
  · have k : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun e : ℝ => -e).tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := (((tendsto_shift P _ k).eventually_mem hU).and self_mem_nhdsWithin).exists
    refine ⟨_, h1, hP, hv, ?_⟩
    rw [sep_add_left]
    have := mul_pos (show (0 : ℝ) < δ from h2) (sub_pos.2 hv)
    linarith [h.2.1]

/-- What remains to be shown for a given family of forms. For the limits in `Magnify.lean` it follows from the same
properties of the spacetimes. -/
structure IsOrder (m : WaveForm F) : Prop where
  trans : ∀ P Q R : ℝ × ℝ × F, P.2.1 ∈ m.dom → Q.2.1 ∈ m.dom → R.2.1 ∈ m.dom → m.Le P Q → m.Le Q R → m.Le P R
  between : ∀ P Q : ℝ × ℝ × F, P.2.1 ∈ m.dom → Q.2.1 ∈ m.dom → m.Le P Q → ∀ v ∈ Icc P.2.1 Q.2.1,
    ∃ R : ℝ × ℝ × F, R.2.1 = v ∧ m.Le P R ∧ m.Le R Q

section Order

variable (hm : m.IsOrder) (hP : P.2.1 ∈ m.dom) (hQ : Q.2.1 ∈ m.dom) (hR : R.2.1 ∈ m.dom)
include hm hP hQ hR

theorem Le.trans_before (h : m.Le P Q) (h' : m.Before Q R) : m.Before P R := by
  have hv := h.1.trans_lt h'.1
  refine ⟨hv, ?_⟩
  -- move `R` back a little
  set δ := m.sep Q R / (R.2.1 - Q.2.1)
  have hδ : 0 < δ := div_pos h'.2 (sub_pos.2 h'.1)
  have h1 : m.Le Q (R.1 + -δ, R.2) := by
    refine ⟨h'.1.le, ?_, fun k => absurd k h'.1.ne⟩
    rw [sep_add_right, neg_mul, div_mul_cancel₀ _ (sub_pos.2 h'.1).ne', add_neg_cancel]
  have h2 := (hm.trans P Q (R.1 + -δ, R.2) hP hQ hR h h1).2.1
  rw [sep_add_right] at h2
  nlinarith [mul_pos hδ (sub_pos.2 hv)]

theorem Before.trans_le (h : m.Before P Q) (h' : m.Le Q R) : m.Before P R := by
  have hv := h.1.trans_le h'.1
  refine ⟨hv, ?_⟩
  set δ := m.sep P Q / (Q.2.1 - P.2.1)
  have hδ : 0 < δ := div_pos h.2 (sub_pos.2 h.1)
  have h1 : m.Le (P.1 + δ, P.2) Q := by
    refine ⟨h.1.le, ?_, fun k => absurd k h.1.ne⟩
    rw [sep_add_left, div_mul_cancel₀ _ (sub_pos.2 h.1).ne', sub_self]
  have h2 := (hm.trans (P.1 + δ, P.2) Q R hP hQ hR h1 h').2.1
  rw [sep_add_left] at h2
  nlinarith [mul_pos hδ (sub_pos.2 hv)]

/-- The middle point of a chain without strict comparisons is critical for the sum of the two forms. -/
theorem critical (h : m.Le P Q) (h' : m.Le Q R) (hn : ¬ m.Before P R) (h1 : P.2.1 < Q.2.1) (h2 : Q.2.1 < R.2.1)
    (w : F) :
    (R.2.1 - Q.2.1) * (m.form P.2.1 Q.2.1 (0, w) (P.2.2, Q.2.2) + m.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (0, w)) +
    (Q.2.1 - P.2.1) * (m.form Q.2.1 R.2.1 (w, 0) (Q.2.2, R.2.2) + m.form Q.2.1 R.2.1 (Q.2.2, R.2.2) (w, 0)) = 0 := by
  have e1 : m.sep P Q = 0 := by
    refine le_antisymm (not_lt.1 fun k => hn ?_) h.2.1
    exact Before.trans_le hm hP hQ hR ⟨h1, k⟩ h'
  have e2 : m.sep Q R = 0 := by
    refine le_antisymm (not_lt.1 fun k => hn ?_) h'.2.1
    exact Le.trans_before hm hP hQ hR h ⟨h2, k⟩
  set x := Q.2.1 - P.2.1
  set y := R.2.1 - Q.2.1
  have hx : 0 < x := sub_pos.2 h1
  have hy : 0 < y := sub_pos.2 h2
  set b := y * (m.form P.2.1 Q.2.1 (0, w) (P.2.2, Q.2.2) + m.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (0, w)) +
    x * (m.form Q.2.1 R.2.1 (w, 0) (Q.2.2, R.2.2) + m.form Q.2.1 R.2.1 (Q.2.2, R.2.2) (w, 0)) with hb
  set c := y * m.form P.2.1 Q.2.1 (0, w) (0, w) + x * m.form Q.2.1 R.2.1 (w, 0) (w, 0) with hc
  have key : ∀ τ : ℝ, 0 ≤ τ * b + τ ^ 2 * c := fun τ => by
    by_contra hneg
    rw [not_le] at hneg
    -- the changes of the two forms
    set p := τ * (m.form P.2.1 Q.2.1 (0, w) (P.2.2, Q.2.2) + m.form P.2.1 Q.2.1 (P.2.2, Q.2.2) (0, w)) +
      τ ^ 2 * m.form P.2.1 Q.2.1 (0, w) (0, w) with hp
    set r := τ * (m.form Q.2.1 R.2.1 (w, 0) (Q.2.2, R.2.2) + m.form Q.2.1 R.2.1 (Q.2.2, R.2.2) (w, 0)) +
      τ ^ 2 * m.form Q.2.1 R.2.1 (w, 0) (w, 0) with hr
    have hpr : y * p + x * r < 0 := by rw [hp, hr]; rw [hb, hc] at hneg; linarith
    -- a displacement in `u` for which both functions are positive
    let a := (p / x - r / y) / 2
    have k1 : p < a * x := by
      have : p / x + r / y < 0 := by
        rw [div_add_div _ _ hx.ne' hy.ne']; exact div_neg_of_neg_of_pos (by linarith) (mul_pos hx hy)
      rw [← div_lt_iff₀ hx]; simp only [a]; linarith
    have k2 : r < -a * y := by
      have : p / x + r / y < 0 := by
        rw [div_add_div _ _ hx.ne' hy.ne']; exact div_neg_of_neg_of_pos (by linarith) (mul_pos hx hy)
      rw [← div_lt_iff₀ hy]; simp only [a]; linarith
    let Q' : ℝ × ℝ × F := (Q.1 + a, Q.2.1, Q.2.2 + τ • w)
    have f1 : m.sep P Q' = m.sep P Q + a * x - p := by
      have : (P.2.2, Q.2.2 + τ • w) = (P.2.2, Q.2.2) + τ • ((0 : F), w) := by simp
      simp only [sep, Q', this, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hp, x]; ring
    have f2 : m.sep Q' R = m.sep Q R - a * y - r := by
      have : (Q.2.2 + τ • w, R.2.2) = (Q.2.2, R.2.2) + τ • (w, (0 : F)) := by simp
      simp only [sep, Q', this, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hr, y]; ring
    refine hn (Before.trans_le hm hP (Q := Q') hQ hR ⟨h1, ?_⟩ (Before.le ⟨h2, ?_⟩))
    · rw [f1, e1]; linarith
    · rw [f2, e2]; linarith
  by_contra hb0
  have k1 : 0 < |c| + 1 := by positivity
  have k2 := key (-b / (|c| + 1))
  have k3 : -b / (|c| + 1) * b + (-b / (|c| + 1)) ^ 2 * c = b ^ 2 / (|c| + 1) ^ 2 * (c - (|c| + 1)) := by
    field_simp; ring
  rw [k3] at k2
  have k4 : 0 < b ^ 2 / (|c| + 1) ^ 2 := by positivity
  nlinarith [le_abs_self c]

omit hR in
/-- Two ends of chains without strict comparisons are related if they have the same `v`. If `v` increases from `P` to
`Q`, they are even equal. On a line with constant `v` they can differ in `u`. -/
theorem eq_of_chain {R R' : ℝ × ℝ × F} (hR : R.2.1 ∈ m.dom) (hR' : R'.2.1 ∈ m.dom) (h : m.Le P Q) (hPQ : P ≠ Q)
    (h1 : m.Le Q R) (hn : ¬ m.Before P R) (h1' : m.Le Q R') (hn' : ¬ m.Before P R') (hv : R.2.1 = R'.2.1) :
    m.Le R R' ∨ m.Le R' R := by
  rcases h.1.eq_or_lt with hv1 | hv1
  · -- a line on which `v` is constant
    obtain ⟨k1, k2⟩ := h.eq_of_eq hP hv1
    have key : ∀ {R : ℝ × ℝ × F}, R.2.1 ∈ m.dom → m.Le Q R → ¬ m.Before P R → Q.2 = R.2 := fun {R} hR h1 hn => by
      refine (h1.eq_of_eq hQ (h1.1.eq_or_lt.resolve_right fun k3 => hn ⟨by rwa [hv1], ?_⟩)).1
      have k4 : P = (Q.1 + (P.1 - Q.1), Q.2) := Prod.ext (by ring) k1
      have k5 : P.1 < Q.1 := lt_of_le_of_ne k2 fun k => hPQ (Prod.ext k k1)
      rw [k4, sep_add_left]
      nlinarith [h1.2.1, mul_pos (sub_pos.2 k5) (sub_pos.2 k3)]
    have k3 := (key hR h1 hn).symm.trans (key hR' h1' hn')
    rcases le_total R.1 R'.1 with k | k
    · exact .inl (le_of_line hR k3 k)
    · exact .inr (le_of_line hR' k3.symm k)
  · rcases h1.1.eq_or_lt with hv2 | hv2
    · have key : ∀ {R : ℝ × ℝ × F}, R.2.1 ∈ m.dom → m.Le Q R → ¬ m.Before P R → Q.2.1 = R.2.1 → Q = R :=
        fun {R} hR h1 hn hv2 => by
          obtain ⟨k1, k2⟩ := h1.eq_of_eq hQ hv2
          refine Prod.ext (k2.eq_or_lt.resolve_right fun k3 => hn ⟨by rwa [← hv2], ?_⟩) k1
          have k4 : R = (Q.1 + (R.1 - Q.1), Q.2) := Prod.ext (by ring) k1.symm
          rw [k4, sep_add_right]
          nlinarith [h.2.1, mul_pos (sub_pos.2 k3) (sub_pos.2 hv1)]
      rw [← key hR h1 hn hv2, ← key hR' h1' hn' (hv2.trans hv)]
      exact .inl (le_of_line hQ rfl le_rfl)
    · -- the difference of the two critical equations
      have c1 := critical hm hP hQ hR h h1 hn hv1 hv2
      have c2 := critical hm hP hQ hR' h h1' hn' hv1 (hv ▸ hv2)
      set η := R.2.2 - R'.2.2
      have k1 : (Q.2.2, R.2.2) = (Q.2.2, R'.2.2) + ((0 : F), η) := by simp [η]
      have k2 : ∀ w, m.form Q.2.1 R.2.1 (w, 0) (0, η) + m.form Q.2.1 R.2.1 (0, η) (w, 0) = 0 := fun w => by
        have a1 := c1 w
        have a2 := c2 w
        rw [← hv] at a2
        rw [k1] at a1
        simp only [map_add, add_apply] at a1
        have a3 : (Q.2.1 - P.2.1) * (m.form Q.2.1 R.2.1 (w, 0) (0, η) + m.form Q.2.1 R.2.1 (0, η) (w, 0)) = 0 := by
          linarith
        exact (mul_eq_zero.1 a3).resolve_left (sub_pos.2 hv1).ne'
      have k3 : m.form Q.2.1 R.2.1 (η, η) (η, η) =
          m.form Q.2.1 R.2.1 (η, 0) (η, 0) + m.form Q.2.1 R.2.1 (0, η) (0, η) := by
        have a1 : (η, η) = (η, (0 : F)) + ((0 : F), η) := by simp
        rw [a1]
        simp only [map_add, add_apply]
        linarith [k2 η]
      have b1 := (abs_le.1 (m.near _ hQ _ hR (η, η))).2
      have b2 := (abs_le.1 (m.near _ hQ _ hR (η, 0))).1
      have b3 := (abs_le.1 (m.near _ hQ _ hR (0, η))).1
      simp only [sub_self, norm_zero, sub_zero, zero_sub, norm_neg] at b1 b2 b3
      have k4 : η = 0 := by
        refine norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
        nlinarith
      have k5 : R.2 = R'.2 := Prod.ext hv (sub_eq_zero.1 k4)
      rcases le_total R.1 R'.1 with k | k
      · exact .inl (le_of_line hR k5 k)
      · exact .inr (le_of_line hR' k5.symm k)

omit hR in
theorem corner {R R' : ℝ × ℝ × F} (hR : R.2.1 ∈ m.dom) (hR' : R'.2.1 ∈ m.dom) (h : m.Le P Q) (hPQ : P ≠ Q)
    (h1 : m.Le Q R) (hn : ¬ m.Before P R) (h1' : m.Le Q R') (hn' : ¬ m.Before P R') : m.Le R R' ∨ m.Le R' R := by
  have key : ∀ {R R' : ℝ × ℝ × F}, R.2.1 ∈ m.dom → R'.2.1 ∈ m.dom → m.Le Q R → ¬ m.Before P R → m.Le Q R' →
      ¬ m.Before P R' → R.2.1 < R'.2.1 → m.Le R R' := fun {R R'} hR hR' h1 hn h1' hn' hv => by
    obtain ⟨D, d1, d2, d3⟩ := hm.between Q R' hQ hR' h1' R.2.1 ⟨h1.1, hv.le⟩
    have hD : D.2.1 ∈ m.dom := by rwa [d1]
    have hnD : ¬ m.Before P D := fun k => hn' (Before.trans_le hm hP hD hR' k d3)
    rcases eq_of_chain hm hP hQ hR hD h hPQ h1 hn d2 hnD d1.symm with k | k
    · exact hm.trans _ _ _ hR hD hR' k d3
    · -- both are later than `P`, and not strictly
      obtain ⟨e1, e2⟩ := k.eq_of_eq hD d1
      have hPR : P.2.1 ≤ R.2.1 := h.1.trans h1.1
      rcases hPR.eq_or_lt with hv' | hv'
      · -- then `P`, `Q`, `D`, `R` are on a line, and `R'` is strictly after `P`
        exfalso
        have hPQv : P.2.1 = Q.2.1 := le_antisymm h.1 (hv' ▸ h1.1)
        obtain ⟨a1, a2⟩ := h.eq_of_eq hP hPQv
        have a3 : P.1 < Q.1 := lt_of_le_of_ne a2 fun k => hPQ (Prod.ext k a1)
        refine hn' ⟨by rwa [hv'], ?_⟩
        have a4 : P = (Q.1 + (P.1 - Q.1), Q.2) := Prod.ext (by ring) a1
        have a5 : Q.2.1 < R'.2.1 := by rw [← hPQv, hv']; exact hv
        rw [a4, sep_add_left]
        nlinarith [h1'.2.1, mul_pos (sub_pos.2 a3) (sub_pos.2 a5)]
      · have a1 : m.sep P R ≤ 0 := not_lt.1 fun k => hn ⟨hv', k⟩
        have a2 := (hm.trans _ _ _ hP hQ hD h d2).2.1
        have a3 : R = (D.1 + (R.1 - D.1), D.2) := Prod.ext (by ring) e1.symm
        have a4 : R.1 ≤ D.1 := by
          rw [a3, sep_add_right, d1] at a1
          by_contra k
          nlinarith [mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 hv')]
        exact hm.trans _ _ _ hR hD hR' (le_of_line hR e1.symm a4) d3
  rcases lt_trichotomy R.2.1 R'.2.1 with hv | hv | hv
  · exact .inl (key hR hR' h1 hn h1' hn' hv)
  · exact eq_of_chain hm hP hQ hR hR' h hPQ h1 hn h1' hn' hv
  · exact .inr (key hR' hR h1' hn' h1 hn hv)

end Order

/-- The points between two given ones are bounded. -/
theorem exists_bound {A B : ℝ × ℝ × F} (hA : A.2.1 ∈ m.dom) (hB : B.2.1 ∈ m.dom) :
    ∃ L, ∀ C : ℝ × ℝ × F, m.Le A C → m.Le C B → |C.1| ≤ L ∧ ‖C.2.2‖ ≤ L := by
  set a := ‖A.2.2‖
  set b := ‖B.2.2‖
  set Z := 4 * |B.1 - A.1| * (|B.2.1 - A.2.1|) + 8 * (a ^ 2 + b ^ 2)
  have hZ : 0 ≤ Z := by positivity
  obtain ⟨K, hK, hK'⟩ := m.lower _ hA _ hB (a + b + Z + 1)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨|A.1| + |B.1| + K + (a + b + Z + 1), fun C h h' => ?_⟩
  have hC : C.2.1 ∈ m.dom := m.ordConnected.out hA hB ⟨h.1, h'.1⟩
  set c := ‖C.2.2‖
  have hc : 0 ≤ c := norm_nonneg _
  have h1 : c ≤ a + b + Z + 1 := by
    rcases h.1.eq_or_lt with hv | hv
    · have : A.2.2 = C.2.2 := congrArg Prod.snd (h.eq_of_eq hA hv).1
      simp only [c, ← this]
      change a ≤ _
      linarith
    · have e1 := (abs_le.1 (m.near _ hA _ hC (A.2.2, C.2.2))).1
      have e2 := (abs_le.1 (m.near _ hC _ hB (C.2.2, B.2.2))).1
      have e3 : (c - a) ^ 2 ≤ ‖A.2.2 - C.2.2‖ ^ 2 := by
        rw [norm_sub_rev]; exact sq_le_sq.2 (by rw [abs_norm]; exact abs_norm_sub_norm_le _ _)
      have e4 : (c - b) ^ 2 ≤ ‖C.2.2 - B.2.2‖ ^ 2 := sq_le_sq.2 (by rw [abs_norm]; exact abs_norm_sub_norm_le _ _)
      have e5 := h.2.1
      have e6 := h'.2.1
      rw [sep] at e5 e6
      simp only at e1 e2
      change -((a ^ 2 + c ^ 2) / 8) ≤ _ at e1
      change -((c ^ 2 + b ^ 2) / 8) ≤ _ at e2
      set x := C.2.1 - A.2.1
      set y := B.2.1 - C.2.1
      have hx : 0 < x := sub_pos.2 hv
      have hy : 0 ≤ y := sub_nonneg.2 h'.1
      have f1 : c ^ 2 / 4 - 2 * a ^ 2 ≤ (C.1 - A.1) * x := by nlinarith [sq_nonneg (c - 4 * a), sq_nonneg (c - 2 * a)]
      have f2 : c ^ 2 / 4 - 2 * b ^ 2 ≤ (B.1 - C.1) * y := by nlinarith [sq_nonneg (c - 4 * b), sq_nonneg (c - 2 * b)]
      have hxy : B.2.1 - A.2.1 = x + y := by simp only [x, y]; ring
      have f3 : (x + y) * (c ^ 2 / 4) ≤ (B.1 - A.1) * (x * y) + 2 * a ^ 2 * y + 2 * b ^ 2 * x := by
        nlinarith [mul_le_mul_of_nonneg_right f1 hy, mul_le_mul_of_nonneg_right f2 hx.le]
      have f4 : (B.1 - A.1) * (x * y) ≤ |B.1 - A.1| * ((x + y) * (x + y)) := by
        have := le_abs_self (B.1 - A.1)
        calc _ ≤ |B.1 - A.1| * (x * y) := by gcongr
          _ ≤ _ := by gcongr <;> linarith
      have f5 : (x + y) * (c ^ 2) ≤ (x + y) * Z := by
        simp only [Z]
        rw [hxy, abs_of_pos (by linarith : 0 < x + y)]
        nlinarith [mul_nonneg (sq_nonneg a) hx.le, mul_nonneg (sq_nonneg b) hy]
      have f6 : c ^ 2 ≤ Z := le_of_mul_le_mul_left f5 (by linarith)
      nlinarith [sq_nonneg (c - 1)]
  have h2 : ‖(A.2.2, C.2.2)‖ ≤ a + b + Z + 1 := max_le (by change a ≤ _; linarith) h1
  have h3 : ‖(C.2.2, B.2.2)‖ ≤ a + b + Z + 1 := max_le h1 (by change b ≤ _; linarith)
  have m1 : C.2.1 ∈ Icc A.2.1 B.2.1 := ⟨h.1, h'.1⟩
  have h4 : A.1 - K ≤ C.1 := by
    rcases h.1.eq_or_lt with hv | hv
    · linarith [h.2.2 hv]
    · have e1 := hK' _ ⟨le_rfl, h.1.trans h'.1⟩ _ m1 _ h2
      have e2 := h.2.1
      rw [sep] at e2
      rw [abs_of_neg (sub_neg.2 hv)] at e1
      by_contra k
      nlinarith [mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 hv)]
  have h5 : C.1 ≤ B.1 + K := by
    rcases h'.1.eq_or_lt with hv | hv
    · linarith [h'.2.2 hv]
    · have e1 := hK' _ m1 _ ⟨h.1.trans h'.1, le_rfl⟩ _ h3
      have e2 := h'.2.1
      rw [sep] at e2
      rw [abs_of_neg (sub_neg.2 hv)] at e1
      by_contra k
      nlinarith [mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 hv)]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, h1.trans ?_⟩
  · linarith [neg_abs_le A.1, abs_nonneg B.1]
  · linarith [le_abs_self B.1, abs_nonneg A.1]
  · linarith [abs_nonneg A.1, abs_nonneg B.1]

theorem isCompact_diamond [ProperSpace F] (A B : m.Point) :
    IsCompact {C : m.Point | m.Le A.1 C.1 ∧ m.Le C.1 B.1} := by
  obtain ⟨L, hL⟩ := exists_bound A.2 B.2
  let S : Set (ℝ × ℝ × F) := Icc (-L) L ×ˢ Icc A.1.2.1 B.1.2.1 ×ˢ Metric.closedBall 0 L
  have h1 : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have h2 : S ⊆ range (Subtype.val : m.Point → ℝ × ℝ × F) := fun C hC => by
    exact ⟨⟨C, m.ordConnected.out A.2 B.2 hC.2.1⟩, rfl⟩
  have h0 : Topology.IsInducing (Subtype.val : m.Point → ℝ × ℝ × F) := isInducing_val
  have h3 : IsCompact ((Subtype.val : m.Point → ℝ × ℝ × F) ⁻¹' S) := (h0.isCompact_preimage_iff h2).2 h1
  refine h3.of_isClosed_subset ?_ fun C hC => ?_
  · exact (isClosed_le.preimage (by fun_prop : Continuous fun C : m.Point => (A, C))).inter
      (isClosed_le.preimage (by fun_prop : Continuous fun C : m.Point => (C, B)))
  · obtain ⟨k1, k2⟩ := hL _ hC.1 hC.2
    exact ⟨abs_le.1 k1, ⟨hC.1.1, hC.2.1⟩, mem_closedBall_zero_iff.2 k2⟩

/-- A function that increases strictly along the order: it counts the members of a dense sequence that are strictly
earlier, with weights. -/
theorem exists_time [SecondCountableTopology F] (hm : m.IsOrder) :
    ∃ θ : m.Point → ℝ, ∀ C C' : m.Point, m.Le C.1 C'.1 → C ≠ C' → θ C < θ C' := by
  classical
  rcases isEmpty_or_nonempty m.Point with h | h
  · exact ⟨fun _ => 0, fun C => (h.false C).elim⟩
  let Q := TopologicalSpace.denseSeq m.Point
  let f (C : m.Point) (k : ℕ) : ℝ := if m.Before (Q k).1 C.1 then (1 / 2) ^ k else 0
  have hf0 : ∀ C k, 0 ≤ f C k := fun C k => by simp only [f]; split_ifs <;> positivity
  have hf : ∀ C, Summable (f C) := fun C => by
    refine Summable.of_nonneg_of_le (hf0 C) (fun k => ?_) summable_geometric_two
    simp only [f]; split_ifs
    · exact le_rfl
    · positivity
  refine ⟨fun C => ∑' k, f C k, fun C C' h1 hne => ?_⟩
  -- a point close to `C'` that is strictly earlier than `C'` and not earlier than `C`
  have h2 : ¬ m.Le C'.1 C.1 := fun k => hne (Subtype.ext (h1.antisymm C.2 k))
  have h3 : {P : m.Point | ¬ m.Le P.1 C.1} ∈ 𝓝 C' :=
    (isClosed_le.isOpen_compl.preimage (by fun_prop : Continuous fun P : m.Point => (P, C))).mem_nhds h2
  rw [show 𝓝 C' = comap Subtype.val (𝓝 C'.1) from isInducing_val.nhds_eq_comap C'] at h3
  obtain ⟨V, hV, hV'⟩ := mem_comap.1 h3
  obtain ⟨P, p1, p2, p3⟩ := (le_of_line C'.2 rfl le_rfl).exists_before_left C'.2 hV
  have h4 : {P : m.Point | ¬ m.Le P.1 C.1} ∩ {P : m.Point | m.Before P.1 C'.1} ∈ 𝓝 (⟨P, p2⟩ : m.Point) := by
    refine inter_mem ?_ ?_
    · exact (isClosed_le.isOpen_compl.preimage (by fun_prop : Continuous fun P : m.Point => (P, C))).mem_nhds
        (hV' (a := ⟨P, p2⟩) p1)
    · exact (isOpen_before.preimage (by fun_prop : Continuous fun P : m.Point => (P, C'))).mem_nhds p3
  obtain ⟨_, ⟨k, rfl⟩, a1, a2⟩ := (TopologicalSpace.denseRange_denseSeq m.Point).inter_nhds_nonempty h4
  refine Summable.tsum_lt_tsum (i := k) (fun l => ?_) ?_ (hf C) (hf C')
  · simp only [f]
    by_cases k1 : m.Before (Q l).1 C.1
    · rw [ite_eq_left k1, ite_eq_left (Before.trans_le hm (Q l).2 C.2 C'.2 k1 h1)]
    · rw [ite_eq_right k1]; split_ifs <;> positivity
  · simp only [f]
    have a3 : m.Before (Q k).1 C'.1 := a2
    rw [ite_eq_right fun k1 => a1 k1.le, ite_eq_left a3]
    positivity

/-- The order of a plane wave has the properties that the extension of maps needs. -/
def order [ProperSpace F] (hm : m.IsOrder) : CausalOrder m.Point where
  before P Q := m.Before P.1 Q.1
  le P Q := m.Le P.1 Q.1
  isOpen_before := isOpen_before
  isClosed_le := isClosed_le
  refl P := le_of_line P.2 rfl le_rfl
  trans P Q R := hm.trans _ _ _ P.2 Q.2 R.2
  antisymm P _ h h' := Subtype.ext (h.antisymm P.2 h')
  irrefl _ h := lt_irrefl _ h.1
  le_of_before _ _ h := h.le
  before_of_le_of_before P Q R h h' := Le.trans_before hm P.2 Q.2 R.2 h h'
  before_of_before_of_le P Q R h h' := Before.trans_le hm P.2 Q.2 R.2 h h'
  corner P Q R R' h hne h1 hn h1' hn' := corner hm P.2 Q.2 R.2 R'.2 h (fun k => hne (Subtype.ext k)) h1 hn h1' hn'
  time _ _ := (exists_time hm).imp fun _ h C C' _ _ => h C C'
  isCompact_diamond := isCompact_diamond

end WaveForm

end PhysicalMemory
