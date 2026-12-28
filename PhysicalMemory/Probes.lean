module

public import PhysicalMemory.Table
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite comparisons between two tables

A probe has a thread, a register, a write flag and a real issue time.
Its effective time is the landing of a write or the view time of a read.
In a second table the schedule can change, subject to the comparisons below.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type}

structure Probe (I R : Type) where
  i : I
  x : R
  wr : Bool
  t : ℝ

noncomputable def Probe.shift (p : Probe I R) (D : Table I R) : ℝ :=
  if p.wr then D.send p.i p.x else -D.back p.i p.x

noncomputable def Probe.eff (p : Probe I R) (D : Table I R) : ℝ := p.t + p.shift D

/-- At an ordinary register a thread has one role. A designated reader
can record the landing order. At a special register all probes are writes. -/
structure Roles (S : Set (Probe I R)) (special : R → Prop) (reader : R → I) : Prop where
  fixed : ∀ p ∈ S, ∀ q ∈ S, p.x = q.x → p.i = q.i → p.wr = q.wr
  observer : ∀ p ∈ S, ¬special p.x → p.wr = true → p.i ≠ reader p.x
  writes : ∀ p ∈ S, special p.x → p.wr = true

/-- Separation lets the first writer read the second tag before its next write. -/
def Isolated (D : Table I R) (S : Set (Probe I R)) (p q : Probe I R) : Prop :=
  p.i ≠ q.i ∧ p.eff D < q.eff D ∧
    ∀ r ∈ S, r.x = p.x → r ≠ p → r ≠ q →
      r.eff D < p.eff D ∨ q.eff D + D.send p.i p.x + D.back p.i p.x < r.eff D

structure Preserves (D E : Table I R) (S : Set (Probe I R)) (special : R → Prop)
    (t : Probe I R → ℝ) : Prop where
  issue : ∀ p ∈ S, ∀ q ∈ S, p.i = q.i → p.t < q.t → t p < t q
  ordinary : ∀ p ∈ S, ∀ q ∈ S, p.x = q.x → ¬special p.x →
    (p.wr = true ∨ q.wr = true) → p.eff D < q.eff D → t p + p.shift E ≤ t q + q.shift E
  land : ∀ p ∈ S, ∀ q ∈ S, p.x = q.x → ¬special p.x → p.wr = true → q.wr = true →
    p.eff D < q.eff D → t p + p.shift E < t q + q.shift E
  pair : ∀ p ∈ S, ∀ q ∈ S, p.x = q.x → special p.x → Isolated D S p q →
    t p + p.shift E < t q + q.shift E

def Transfers (D E : Table I R) : Prop :=
  ∀ (S : Set (Probe I R)), S.Finite → ∀ special reader, Roles S special reader →
    ∃ t, Preserves D E S special t

end PhysicalMemory.Fixed
