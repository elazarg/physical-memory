module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import PhysicalMemory.Geometry.Region

/-!
# Limits of pasts

Let the orders on the events converge to an order on `M`, as in Lemma 7.1 of the geometry paper. For events `y n` that
need not converge, we define the limit of their pasts, a closed subset of `M`. The properties here follow from the
convergence of the order alone. They cover the first statement of Lemma 7.2, the remarks after it, and the part of
Lemma 7.3 that does not use the direction of the boundary.

The limit is taken along an ultrafilter, so that it exists for all sequences `y` at once. The paper passes to a
subsequence for each `y` instead.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

variable {X : Type} [MetricSpace X] {M : Type*} [TopologicalSpace M]

/-- The orders of the events `χ n A`, for `A` in `M`, converge along `l` to the order with the strict relation `before`
and the causal relation `le`. The relations are arguments so that time can be reversed. -/
structure OrderLimit (before le : M → M → Prop) (χ : ℕ → M → ℝ × X) (l : Filter ℕ) : Prop where
  isOpen_before : IsOpen {x : M × M | before x.1 x.2}
  isClosed_le : IsClosed {x : M × M | le x.1 x.2}
  le_of_before : ∀ {A B}, before A B → le A B
  before_of_le_of_before : ∀ {A B C}, le A B → before B C → before A C
  before_of_before_of_le : ∀ {A B C}, before A B → le B C → before A C
  mem_closure_past : ∀ A, A ∈ closure {B | before B A}
  mem_closure_future : ∀ A, A ∈ closure {B | before A B}
  eventually_before : ∀ {a b : ℕ → M} {A B}, Tendsto a l (𝓝 A) → Tendsto b l (𝓝 B) → before A B →
    ∀ᶠ n in l, Before (χ n (a n)) (χ n (b n))
  le_of_causal : ∀ {a b : ℕ → M} {A B}, Tendsto a l (𝓝 A) → Tendsto b l (𝓝 B) →
    (∀ᶠ n in l, Causal (χ n (a n)) (χ n (b n))) → le A B

/-- The reflection in time. -/
def reflect (p : ℝ × X) : ℝ × X := (-p.1, p.2)

theorem before_reflect {p q : ℝ × X} : Before (reflect p) (reflect q) ↔ Before q p := by
  simp only [Before, reflect, dist_comm p.2, neg_sub_neg]

theorem causal_reflect {p q : ℝ × X} : Causal (reflect p) (reflect q) ↔ Causal q p := by
  simp only [Causal, reflect, dist_comm p.2, neg_sub_neg]

namespace OrderLimit

variable {before le : M → M → Prop} {χ : ℕ → M → ℝ × X} {l : Filter ℕ} (h : OrderLimit before le χ l)
  {y y' : ℕ → ℝ × X} {A B P Q R : M}

include h

/-- Statements about pasts become statements about futures. -/
theorem reverse : OrderLimit (fun A B => before B A) (fun A B => le B A) (fun n A => reflect (χ n A)) l where
  isOpen_before := h.isOpen_before.preimage continuous_swap
  isClosed_le := h.isClosed_le.preimage continuous_swap
  le_of_before k := h.le_of_before k
  before_of_le_of_before k k' := h.before_of_before_of_le k' k
  before_of_before_of_le k k' := h.before_of_le_of_before k' k
  mem_closure_past := h.mem_closure_future
  mem_closure_future := h.mem_closure_past
  eventually_before ha hb k := (h.eventually_before hb ha k).mono fun _ => before_reflect.2
  le_of_causal ha hb k := h.le_of_causal hb ha (k.mono fun _ => causal_reflect.1)

theorem isOpen_past (B : M) : IsOpen {A | before A B} :=
  h.isOpen_before.preimage (by fun_prop : Continuous fun A => (A, B))

theorem isOpen_future (A : M) : IsOpen {B | before A B} :=
  h.isOpen_before.preimage (by fun_prop : Continuous fun B => (A, B))

theorem exists_between (k : before A B) : ∃ C, before A C ∧ before C B :=
  mem_closure_iff.1 (h.mem_closure_past B) _ (h.isOpen_future A) k

omit h

variable (before χ l) in
/-- The points strictly before a point whose event is before `y n`. -/
def innerPast (y : ℕ → ℝ × X) : Set M := {A | ∃ B, before A B ∧ ∀ᶠ n in l, Causal (χ n B) (y n)}

variable (before χ l) in
/-- The limit of the pasts of `y n`, the set `J` in the paper. -/
def limitPast (y : ℕ → ℝ × X) : Set M := {A | ∀ A', before A' A → A' ∈ innerPast before χ l y}

omit [TopologicalSpace M] in
/-- A point strictly before a point of `J` is an interior point. -/
theorem mem_innerPast_of_before (k : before P Q) (hQ : Q ∈ limitPast before χ l y) : P ∈ innerPast before χ l y :=
  hQ P k

omit [TopologicalSpace M] in
theorem innerPast_mono (hy : ∀ᶠ n in l, Causal (y n) (y' n)) : innerPast before χ l y ⊆ innerPast before χ l y' :=
  fun _ ⟨B, k1, k2⟩ => ⟨B, k1, (k2.and hy).mono fun _ k => k.1.trans k.2⟩

omit [TopologicalSpace M] in
theorem limitPast_mono (hy : ∀ᶠ n in l, Causal (y n) (y' n)) : limitPast before χ l y ⊆ limitPast before χ l y' :=
  fun _ k A' hA' => innerPast_mono hy (k A' hA')

include h

theorem isOpen_innerPast : IsOpen (innerPast before χ l y) := by
  refine isOpen_iff_mem_nhds.2 fun A ⟨B, k1, k2⟩ => ?_
  filter_upwards [(h.isOpen_past B).mem_nhds k1] with C hC using ⟨B, hC, k2⟩

theorem innerPast_subset : innerPast before χ l y ⊆ limitPast before χ l y := fun _ ⟨B, k1, k2⟩ _ hA' =>
  ⟨B, h.before_of_before_of_le hA' (h.le_of_before k1), k2⟩

theorem mem_innerPast_of_le (k : le P Q) (hQ : Q ∈ innerPast before χ l y) : P ∈ innerPast before χ l y :=
  let ⟨B, k1, k2⟩ := hQ; ⟨B, h.before_of_le_of_before k k1, k2⟩

/-- Every point before a point of `J` is in `J`. -/
theorem mem_limitPast_of_le (k : le P Q) (hQ : Q ∈ limitPast before χ l y) : P ∈ limitPast before χ l y :=
  fun _ hA' => hQ _ (h.before_of_before_of_le hA' k)

theorem isClosed_limitPast : IsClosed (limitPast before χ l y) := by
  have : limitPast before χ l y = ⋂ A' ∈ (innerPast before χ l y)ᶜ, {A | before A' A}ᶜ := by
    ext A
    simp only [limitPast, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact forall_congr' fun _ => not_imp_not.symm
  rw [this]
  exact isClosed_biInter fun A' _ => (h.isOpen_future A').isClosed_compl

theorem interior_limitPast : interior (limitPast before χ l y) = innerPast before χ l y := by
  refine Subset.antisymm (fun A hA => ?_) (interior_maximal h.innerPast_subset h.isOpen_innerPast)
  obtain ⟨B, k1, k2⟩ := mem_closure_iff.1 (h.mem_closure_future A) _ isOpen_interior hA
  exact interior_subset k1 A k2

theorem closure_innerPast : closure (innerPast before χ l y) = limitPast before χ l y :=
  Subset.antisymm (closure_minimal h.innerPast_subset h.isClosed_limitPast) fun A hA =>
    closure_mono (fun B hB => hA B hB) (h.mem_closure_past A)

/-! ### The events close to a point -/

/-- Lemma 7.2, first statement: close to an interior point of `J` the events are before `y n`. -/
theorem eventually_before_of_mem {a : ℕ → M} (ha : Tendsto a l (𝓝 A)) (hA : A ∈ innerPast before χ l y) :
    ∀ᶠ n in l, Before (χ n (a n)) (y n) :=
  let ⟨_, k1, k2⟩ := hA
  ((h.eventually_before ha tendsto_const_nhds k1).and k2).mono fun _ k => k.1.trans_causal k.2

/-- A limit of events before `y n` is in `J`. -/
theorem mem_limitPast_of_causal {a : ℕ → M} (ha : Tendsto a l (𝓝 A)) (k : ∀ᶠ n in l, Causal (χ n (a n)) (y n)) :
    A ∈ limitPast before χ l y := fun A' hA' => by
  obtain ⟨B, k1, k2⟩ := h.exists_between hA'
  exact ⟨B, k1, ((h.eventually_before tendsto_const_nhds ha k2).and k).mono fun _ k => k.1.causal.trans k.2⟩

/-- A limit of events that are not before `y n` is not an interior point of `J`. -/
theorem notMem_innerPast {a : ℕ → M} (ha : Tendsto a l (𝓝 A)) (k : ∃ᶠ n in l, ¬ Before (χ n (a n)) (y n)) :
    A ∉ innerPast before χ l y := fun hA =>
  k ((h.eventually_before_of_mem ha hA).mono fun _ => not_not_intro)

/-- If `y n` converges to `Q`, then the interior of `J` consists of the points strictly before `Q`. -/
theorem innerPast_of_tendsto [l.NeBot] {b : ℕ → M} (hb : Tendsto b l (𝓝 Q)) (hy : ∀ᶠ n in l, y n = χ n (b n)) :
    innerPast before χ l y = {A | before A Q} := by
  ext A
  constructor
  · rintro ⟨B, k1, k2⟩
    exact h.before_of_before_of_le k1
      (h.le_of_causal tendsto_const_nhds hb ((k2.and hy).mono fun n k => k.2 ▸ k.1))
  · intro hA
    obtain ⟨B, k1, k2⟩ := h.exists_between hA
    exact ⟨B, k1, ((h.eventually_before tendsto_const_nhds hb k2).and hy).mono fun n k => k.2 ▸ k.1.causal⟩

/-- Lemma 7.2, case (1): if `y n` converges to `Q`, then `J` consists of the points before `Q`. -/
theorem limitPast_of_tendsto [l.NeBot] {b : ℕ → M} (hb : Tendsto b l (𝓝 Q)) (hy : ∀ᶠ n in l, y n = χ n (b n)) :
    limitPast before χ l y = {A | le A Q} := by
  have k := h.innerPast_of_tendsto hb hy
  refine Subset.antisymm ?_ fun A hA A' hA' => k ▸ h.before_of_before_of_le hA' hA
  rw [← h.closure_innerPast, k]
  exact closure_minimal (fun _ => h.le_of_before)
    (h.isClosed_le.preimage (by fun_prop : Continuous fun A => (A, Q)))

/-! ### The boundary -/

omit h [TopologicalSpace M] in
/-- A point `P` that is not in the interior of `J` is not strictly before any point `Q` of `J`. -/
theorem not_before_of_notMem (hP : P ∉ innerPast before χ l y) (hQ : Q ∈ limitPast before χ l y) : ¬ before P Q :=
  fun k => hP (mem_innerPast_of_before k hQ)

/-- The first part of Lemma 7.3: the points between a point `P` of the boundary and a point `Q` of `J` are on the
boundary too. -/
theorem mem_boundary (hP : P ∉ innerPast before χ l y) (hQ : Q ∈ limitPast before χ l y) (h1 : le P R) (h2 : le R Q) :
    R ∈ limitPast before χ l y \ innerPast before χ l y :=
  ⟨h.mem_limitPast_of_le h2 hQ, fun k => hP (h.mem_innerPast_of_le h1 k)⟩

/-- If events before `y n` and events that are not before `y n` have the same limit `P`, then `P` is on the boundary. -/
theorem mem_boundary_of_causal {a b : ℕ → M} (ha : Tendsto a l (𝓝 P)) (hb : Tendsto b l (𝓝 P))
    (k1 : ∀ᶠ n in l, Causal (χ n (a n)) (y n)) (k2 : ∃ᶠ n in l, ¬ Before (χ n (b n)) (y n)) :
    P ∈ limitPast before χ l y \ innerPast before χ l y :=
  ⟨h.mem_limitPast_of_causal ha k1, h.notMem_innerPast hb k2⟩

end OrderLimit

/-- Along an ultrafilter the events close to a point outside of `J` are not before `y n`. With
`eventually_before_of_mem` this is the first statement of Lemma 7.2. -/
theorem OrderLimit.eventually_not_causal {before le : M → M → Prop} {χ : ℕ → M → ℝ × X} {l : Ultrafilter ℕ}
    (h : OrderLimit before le χ l) {y : ℕ → ℝ × X} {A : M} {a : ℕ → M} (ha : Tendsto a l (𝓝 A))
    (hA : A ∉ limitPast before χ l y) : ∀ᶠ n in (l : Filter ℕ), ¬ Causal (χ n (a n)) (y n) :=
  Ultrafilter.eventually_not.2 fun k => hA (h.mem_limitPast_of_causal ha k)

namespace Magnified

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [ProperSpace F] [ChartedSpace E X] {q : X} {C : RayChart E q} {A : F →L[ℝ] E} {v₀ : E} {ρ K : ℝ}

/-- The magnified orders converge along every filter that is finer than the one of the large numbers. -/
theorem orderLimit (N : Magnified C A v₀ ρ K) (hX : ShortestPaths X) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) :
    OrderLimit (N.order hX).before (N.order hX).le (fun n P => N.event n P.1) l where
  isOpen_before := (N.order hX).isOpen_before
  isClosed_le := (N.order hX).isClosed_le
  le_of_before k := (N.order hX).le_of_before _ _ k
  before_of_le_of_before k k' := (N.order hX).before_of_le_of_before _ _ _ k k'
  before_of_before_of_le k k' := (N.order hX).before_of_before_of_le _ _ _ k k'
  mem_closure_past P := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    rw [WaveForm.isInducing_val.nhds_eq_comap, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨P', k1, k2, k3⟩ := WaveForm.Le.exists_before_left P.2 (WaveForm.le_of_line P.2 rfl le_rfl) hV
    exact ⟨⟨P', k2⟩, hVU k1, k3⟩
  mem_closure_future P := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    rw [WaveForm.isInducing_val.nhds_eq_comap, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨P', k1, k2, k3⟩ := WaveForm.Le.exists_before_right P.2 P.2 (WaveForm.le_of_line P.2 rfl le_rfl) hV
    exact ⟨⟨P', k2⟩, hVU k1, k3⟩
  eventually_before {_ _ P Q} ha hb k := N.eventually_before hl (WaveForm.isInducing_val.tendsto_nhds_iff.1 ha)
    (WaveForm.isInducing_val.tendsto_nhds_iff.1 hb) P.2 Q.2 k
  le_of_causal {_ _ P Q} ha hb k := N.le_of_causal hl (WaveForm.isInducing_val.tendsto_nhds_iff.1 ha)
    (WaveForm.isInducing_val.tendsto_nhds_iff.1 hb) P.2 Q.2 k

end Magnified

end PhysicalMemory
