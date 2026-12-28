module

public import PhysicalMemory.DistanceRatioNecessary
public import PhysicalMemory.DistanceRatioWitness

/-!
# Exact rational comparisons with three given thread sites

For p, q positive, a program fixed independently of the sites compares
p copies of the round trip by B to q copies of the round trip by C.
The sites can coincide and the registers are free. In the construction
`sufficient` each register is placed at one of the three thread sites.

The test with 4p + 6q operations observes just the read values. The test
with 4p + 4q operations replaces the last 2q reads by observations of
the final values on the link cells.
-/

@[expose] public section

namespace PhysicalMemory.DistanceRatio

variable {X : Type} [Nonempty X] {p q : ℕ}

theorem card_reads (p q : ℕ) : Nat.card (program p q true).Op = 4*p + 6*q := card p q true

theorem card_final (p q : ℕ) : Nat.card (program p q false).Op = 4*p + 4*q := card p q false

/-- Theorem 2 of `notes/COMPLETE.md` for two trips with a common thread.
The same construction handles arbitrary positive multiples. -/
theorem reads_iff (D : Delays X) (A B C : X) (hp : 0 < p) (hq : 0 < q) :
    (∃ E : Execution (program p q true) D.world, E.line = ![A,B,C] ∧ E.Produces (fun _ => 1)) ↔
    (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A) := by
  constructor
  · rintro ⟨E, he, hr⟩
    have h := necessary hp hq hr (by intro h; cases h)
    rw [he] at h
    exact h
  · intro h
    obtain ⟨E, he, _, hr, _⟩ := sufficient D A B C hp hq true h
    exact ⟨E, he, hr⟩

/-- The last-value variant of `notes/ORDERS.md`. Only the 2q link cells
need a final observation, as the other cells are each written once. -/
theorem final_iff (D : Delays X) (A B C : X) (hp : 0 < p) (hq : 0 < q) :
    (∃ E : Execution (program p q false) D.world, E.line = ![A,B,C] ∧
      E.Produces (fun _ => 1) ∧ (∀ j : Fin q, ∀ k, E.Final (link j k) 1)) ↔
    (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D A C + D C A) := by
  constructor
  · rintro ⟨E, he, hr, hf⟩
    have h := necessary hp hq hr (fun _ => hf)
    rw [he] at h
    exact h
  · intro h
    obtain ⟨E, he, _, hr, hf⟩ := sufficient D A B C hp hq false h
    exact ⟨E, he, hr, hf⟩

variable [MetricSpace X]

omit [Nonempty X] in
private theorem metric_round (A B C : X) :
    (p : ℝ)*(Delays.metric X A B + Delays.metric X B A) <
      (q : ℝ)*(Delays.metric X A C + Delays.metric X C A) ↔
    (p : ℝ)*dist A B < (q : ℝ)*dist A C := by
  change (p : ℝ)*(dist A B + dist B A) < (q : ℝ)*(dist A C + dist C A) ↔ _
  rw [dist_comm B A, dist_comm C A, mul_add, mul_add]
  constructor <;> intro h <;> linarith

theorem reads_metric_iff (A B C : X) (hp : 0 < p) (hq : 0 < q) :
    (∃ E : Execution (program p q true) (World.rest X), E.line = ![A,B,C] ∧ E.Produces (fun _ => 1)) ↔
    (p : ℝ)*dist A B < (q : ℝ)*dist A C :=
  (reads_iff (Delays.metric X) A B C hp hq).trans (metric_round A B C)

theorem final_metric_iff (A B C : X) (hp : 0 < p) (hq : 0 < q) :
    (∃ E : Execution (program p q false) (World.rest X), E.line = ![A,B,C] ∧
      E.Produces (fun _ => 1) ∧ (∀ j : Fin q, ∀ k, E.Final (link j k) 1)) ↔
    (p : ℝ)*dist A B < (q : ℝ)*dist A C :=
  (final_iff (Delays.metric X) A B C hp hq).trans (metric_round A B C)

end PhysicalMemory.DistanceRatio
