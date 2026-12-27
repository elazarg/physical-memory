module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Events over a metric space

Section 2 of the geometry paper. An event over `X` is a pair of a time and a place. We define which events a signal
of speed one connects. For the points of a complete Riemannian manifold these are the causal relations of the product
spacetime.
-/

@[expose] public section

namespace PhysicalMemory

open Set Filter Topology

variable {X : Type*} [MetricSpace X] {p q r : ℝ × X}

/-- A signal from `p` arrives at the place of `q` before `q`. -/
def Before (p q : ℝ × X) : Prop := dist p.2 q.2 < q.1 - p.1

/-- A signal from `p` arrives at the place of `q` before `q` or exactly at `q`. -/
def Causal (p q : ℝ × X) : Prop := dist p.2 q.2 ≤ q.1 - p.1

def Spacelike (p q : ℝ × X) : Prop := |q.1 - p.1| < dist p.2 q.2

theorem Causal.refl (p : ℝ × X) : Causal p p := by simp [Causal]

theorem Causal.trans (h : Causal p q) (h' : Causal q r) : Causal p r := by
  unfold Causal at *; linarith [dist_triangle p.2 q.2 r.2]

theorem Causal.antisymm (h : Causal p q) (h' : Causal q p) : p = q := by
  unfold Causal at *
  have h1 := dist_nonneg (x := p.2) (y := q.2)
  rw [dist_comm q.2] at h'
  exact Prod.ext (by linarith) (dist_le_zero.1 (by linarith))

theorem Before.causal (h : Before p q) : Causal p q := h.le

theorem Before.irrefl (p : ℝ × X) : ¬ Before p p := by simp [Before]

theorem Before.trans_causal (h : Before p q) (h' : Causal q r) : Before p r := by
  unfold Before Causal at *; linarith [dist_triangle p.2 q.2 r.2]

theorem Causal.trans_before (h : Causal p q) (h' : Before q r) : Before p r := by
  unfold Before Causal at *; linarith [dist_triangle p.2 q.2 r.2]

theorem Before.trans (h : Before p q) (h' : Before q r) : Before p r := h.trans_causal h'.causal

theorem Before.lt (h : Before p q) : p.1 < q.1 := sub_pos.1 (dist_nonneg.trans_lt h)

theorem Spacelike.symm (h : Spacelike p q) : Spacelike q p := by
  unfold Spacelike at *; rwa [abs_sub_comm, dist_comm]

theorem Spacelike.not_causal (h : Spacelike p q) : ¬ Causal p q := fun h' => (h.trans_le h').not_ge (le_abs_self _)

theorem spacelike_iff : Spacelike p q ↔ ¬ Causal p q ∧ ¬ Causal q p := by
  unfold Spacelike Causal; rw [abs_lt, dist_comm q.2]
  constructor
  · rintro ⟨h, h'⟩; constructor <;> linarith
  · rintro ⟨h, h'⟩; constructor <;> linarith

theorem isOpen_before : IsOpen {x : (ℝ × X) × (ℝ × X) | Before x.1 x.2} :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem isClosed_causal : IsClosed {x : (ℝ × X) × (ℝ × X) | Causal x.1 x.2} :=
  isClosed_le (by fun_prop) (by fun_prop)

theorem isOpen_spacelike : IsOpen {x : (ℝ × X) × (ℝ × X) | Spacelike x.1 x.2} :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem Before.eventually_left (h : Before p q) : ∀ᶠ x in 𝓝 p, Before x q :=
  (isOpen_before.preimage (by fun_prop : Continuous fun x => (x, q))).mem_nhds h

theorem Before.eventually_right (h : Before p q) : ∀ᶠ x in 𝓝 q, Before p x :=
  (isOpen_before.preimage (by fun_prop : Continuous fun x => (p, x))).mem_nhds h

theorem Spacelike.eventually_left (h : Spacelike p q) : ∀ᶠ x in 𝓝 p, Spacelike x q :=
  (isOpen_spacelike.preimage (by fun_prop : Continuous fun x => (x, q))).mem_nhds h

theorem Spacelike.eventually_right (h : Spacelike p q) : ∀ᶠ x in 𝓝 q, Spacelike p x :=
  (isOpen_spacelike.preimage (by fun_prop : Continuous fun x => (p, x))).mem_nhds h

/-- Close to every event there are events before it. -/
theorem exists_before {U : Set (ℝ × X)} (hU : U ∈ 𝓝 p) : ∃ x ∈ U, Before x p := by
  have h : Tendsto (fun t : ℝ => (t, p.2)) (𝓝[<] p.1) (𝓝 p) :=
    ((by fun_prop : Continuous fun t : ℝ => (t, p.2)).tendsto p.1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((h.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨(t, p.2), h1, by simpa [Before] using h2⟩

theorem exists_after {U : Set (ℝ × X)} (hU : U ∈ 𝓝 p) : ∃ x ∈ U, Before p x := by
  have h : Tendsto (fun t : ℝ => (t, p.2)) (𝓝[>] p.1) (𝓝 p) :=
    ((by fun_prop : Continuous fun t : ℝ => (t, p.2)).tendsto p.1).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := ((h.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨(t, p.2), h1, by simpa [Before] using h2⟩

end PhysicalMemory
