module

public import PhysicalMemory.DisjointRatioNecessary
public import PhysicalMemory.DisjointRatioWitness

/-!
# A read-only observation of a ratio on four given thread sites

Theorem 2 of `notes/COMPLETE.md` for two pairs of threads with no
thread in common. The sites of those threads may coincide. Every
register is free, and `sufficient` exhibits a placement at the thread
sites themselves. The message from A to C and the link back use five
operations in addition to the 4p + 6q for the two round trips.
-/

@[expose] public section

namespace PhysicalMemory.DisjointRatio

variable {X : Type} [Nonempty X] {p q : ℕ}

/-- The 4p + 6q + 5 operations compare round trips, even with directed
delays and arbitrary clock offsets. The observation consists only of 1s. -/
theorem reads_iff (D : Delays X) (A B C F : X) (hp : 0 < p) (hq : 0 < q) :
    (∃ E : Execution (program p q) D.world, E.line = ![A,B,C,F] ∧ E.Produces (fun _ => 1)) ↔
    (p : ℝ)*(D A B + D B A) < (q : ℝ)*(D C F + D F C) := by
  constructor
  · rintro ⟨E, he, hr⟩
    have h := necessary hr
    rw [he] at h
    exact h
  · intro h
    obtain ⟨E, he, _, hr⟩ := sufficient D A B C F hp hq h
    exact ⟨E, he, hr⟩

/-- In a metric space the same program compares two distances directly. -/
theorem reads_metric_iff [MetricSpace X] (A B C F : X) (hp : 0 < p) (hq : 0 < q) :
    (∃ E : Execution (program p q) (World.rest X), E.line = ![A,B,C,F] ∧ E.Produces (fun _ => 1)) ↔
    (p : ℝ)*dist A B < (q : ℝ)*dist C F := by
  refine (reads_iff (Delays.metric X) A B C F hp hq).trans ?_
  change (p : ℝ)*(dist A B + dist B A) < (q : ℝ)*(dist C F + dist F C) ↔ _
  rw [dist_comm B A, dist_comm F C, mul_add, mul_add]
  constructor <;> intro h <;> linarith

end PhysicalMemory.DisjointRatio
