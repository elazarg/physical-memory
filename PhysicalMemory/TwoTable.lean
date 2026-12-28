module

public import PhysicalMemory.TwoTableProgram
public import PhysicalMemory.TwoTableBoundary
public import PhysicalMemory.TwoTableCycle
public import PhysicalMemory.TwoTableSigned
public import PhysicalMemory.TwoTableGroups
public import PhysicalMemory.TableAffine

/-!
# Two threads and two registers can hide a positive delay ratio

The equivalence theorem from `notes/TWOBYTWO.md`. Each run fixes a finite
system of strict comparisons. If varying the longer round trip destroyed
feasibility, there would be a boundary parameter with a tight cycle. At
the original parameter its weight would be strictly negative. Grouping
the starts of its intervals shows that this weight is nonnegative.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

theorem Full.trans {I R : Type} [Finite I] [Finite R] {D E F : Table I R}
    (h : Full D E) (k : Full E F) : Full D F := by
  intro C t v ht hv
  obtain ⟨u, hu, hu', h₁⟩ := h C t v ht hv
  obtain ⟨s, hs, hs', h₂⟩ := k C u v hu hu'
  exact ⟨s, hs, hs', fun i j hi hj he => (h₁ i j hi hj he).trans (h₂ i j hi hj he)⟩

namespace Two

private theorem continuous_weight (C : Code Bool Bool) (i j : C.Op) :
    Continuous (fun u => weight C u i j) := by
  simp only [weight, duration]
  split_ifs <;> first | exact continuous_const | exact continuous_id | exact continuous_id.neg

/-- Any two normalized tables in this half-open interval admit the same finite programs,
including repeated write values, with the complete landing order preserved. -/
theorem full {q r : ℝ} (hq : q ∈ Set.Ioc (3:ℝ) 6) (hr : r ∈ Set.Ioc (3:ℝ) 6) :
    Full (table q hq) (table r hr) := by
  intro C t v ht hv
  obtain ⟨G, shape, ok, replay⟩ := constraints C t v ht hv
  suffices h : ∃ z : C.Op → ℝ, ∀ i j, G i j → z i + weight C r i j < z j by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, replay r hr z hz⟩
  by_contra bad
  obtain ⟨u, hu, w, weak, strict⟩ :=
    boundary G (weight C) (continuous_weight C) q r hq hr ok bad
  obtain ⟨Z⟩ := cycle C.thread G (weight C u) w
    (fun i j hi => ⟨shape.same i j hi, by simp [weight, hi]⟩) weak strict
  exact (negative shape Z ok).not_ge
    (groups hu _ _ _ (count_support (C := C) (t := w) Z.F) (laws shape hu weak ok Z) q hq.2)

/-- Write delays have constant row difference. The round trips are p on
the diagonal and q off it. -/
def Layout (D : Table Bool Bool) (p q : ℝ) : Prop :=
  D.send false false - D.send true false = D.send false true - D.send true true ∧
  ∀ i x, D.send i x + D.back i x = if i = x then p else q

/-- The indistinguishable interval 1 < q/p ≤ 2. -/
def Family (D : Table Bool Bool) (p q : ℝ) : Prop :=
  0 < p ∧ p < q ∧ q ≤ 2*p ∧ Layout D p q

theorem Family.normalize {D : Table Bool Bool} {p q : ℝ} (hD : Family D p q) :
    ∃ u : ℝ, ∃ hu : u ∈ Set.Ioc (3:ℝ) 6, Affine D (table u hu) := by
  obtain ⟨hp, hl, hr, diff, d⟩ := hD
  let k := 3 / p
  have hk : 0 < k := div_pos (by norm_num) hp
  have hp3 : k * p = 3 := div_mul_cancel₀ _ hp.ne'
  have hu : k * q ∈ Set.Ioc (3:ℝ) 6 := by
    constructor
    · exact hp3 ▸ mul_lt_mul_of_pos_left hl hk
    · linarith [mul_le_mul_of_nonneg_left hr hk.le]
  refine ⟨k*q, hu, k, fun i => k * D.send i false - 1,
    fun x => k * (D.send false false - D.send false x), hk, fun i x => ?_⟩
  have hw : D.send i x + (D.send false false - D.send false x) = D.send i false := by
    cases i <;> cases x <;> linarith
  have e : (1:ℝ) = k * D.send i x + k * (D.send false false - D.send false x) -
      (k * D.send i false - 1) := by
    rw [← hw]
    ring
  refine ⟨e, ?_⟩
  have hs := congrArg (fun a : ℝ => k*a) (d i x)
  rw [mul_add] at hs
  change (if i = x then 2 else k*q - 1) = _
  split_ifs at hs ⊢ <;> linarith only [hs, e, hp3]

/-- No normalization of the delays is required in the original coordinates. -/
theorem Family.full {D E : Table Bool Bool} {p q r s : ℝ} (hD : Family D p q)
    (hE : Family E r s) : Full D E := by
  obtain ⟨u, hu, h₁⟩ := hD.normalize
  obtain ⟨v, hv, h₂⟩ := hE.normalize
  exact h₁.full.trans ((Two.full hu hv).trans h₂.symm.full)

theorem Layout.not_affine {D E : Table Bool Bool} {p q r s : ℝ} (hD : Layout D p q)
    (hE : Layout E r s) (hn : q*r ≠ s*p) : ¬ Affine D E := by
  rintro ⟨a, _, _, _, h⟩
  have sum (i x : Bool) : (if i = x then r else s) = a * (if i = x then p else q) := by
    rw [← hD.2, ← hE.2, (h i x).1, (h i x).2]
    ring
  have hp : r = a*p := sum false false
  have hq : s = a*q := sum false true
  apply hn
  rw [hp, hq]
  ring

theorem layout {q : ℝ} (hq : q ∈ Set.Ioc (3:ℝ) 6) : Layout (table q hq) 3 q := by
  refine ⟨rfl, fun i x => ?_⟩
  simp only [table]
  split <;> ring

theorem not_affine {q r : ℝ} (hq : q ∈ Set.Ioc (3:ℝ) 6) (hr : r ∈ Set.Ioc (3:ℝ) 6)
    (hn : q ≠ r) : ¬ Affine (table q hq) (table r hr) :=
  (layout hq).not_affine (layout hr) (fun e => hn (by linarith))

/-- Each directed link is positive, and no three-link detour is shorter. -/
def DirectedDelays (D : Table Bool Bool) : Prop :=
  (∀ i x, 0 < D.send i x ∧ 0 < D.back i x) ∧
  ∀ i x j y, D.send i x ≤ D.send i y + D.back j y + D.send j x ∧
    D.back i x ≤ D.back j x + D.send j y + D.back i y

theorem DirectedDelays.positive {D : Table Bool Bool} (h : DirectedDelays D) : D.Positive :=
  fun i x => add_pos (h.1 i x).1 (h.1 i x).2

theorem directed_delays {q : ℝ} (hq : q ∈ Set.Ioc (3:ℝ) 6) : DirectedDelays (table q hq) := by
  have hb (i x : Bool) : 2 ≤ (table q hq).back i x ∧ (table q hq).back i x ≤ 5 := by
    simp only [table]
    split <;> constructor <;> linarith [hq.1, hq.2]
  have hs (i x : Bool) : (table q hq).send i x = 1 := rfl
  constructor
  · intro i x
    rw [hs]
    exact ⟨one_pos, by linarith [hb i x]⟩
  intro i x j y
  simp only [hs]
  constructor <;> linarith [hb i x, hb j y, hb j x, hb i y]

/-- A positive pair with round trips (3,4) and (3,5), satisfying the
directed triangle inequalities through three links in both directions. -/
theorem counterexample : ∃ D E : Table Bool Bool, DirectedDelays D ∧ DirectedDelays E ∧
    Full D E ∧ Full E D ∧ ¬ Affine D E := by
  have hq : 4 ∈ Set.Ioc (3:ℝ) 6 := by constructor <;> norm_num
  have hr : 5 ∈ Set.Ioc (3:ℝ) 6 := by constructor <;> norm_num
  exact ⟨_, _, directed_delays hq, directed_delays hr, full hq hr, full hr hq,
    not_affine hq hr (by norm_num)⟩

theorem positive_counterexample : ∃ D E : Table Bool Bool, D.Positive ∧ E.Positive ∧
    Full D E ∧ Full E D ∧ ¬ Affine D E := by
  obtain ⟨D, E, hD, hE, h⟩ := counterexample
  exact ⟨D, E, hD.positive, hE.positive, h⟩

end Two
end PhysicalMemory.Fixed
