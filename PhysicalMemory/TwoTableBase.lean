module

public import PhysicalMemory.FixedProgram

/-!
# Tight cycles for two threads and two registers

The definitions used by the boundary argument in `notes/TWOBYTWO.md`.
The short round trip takes three time units. The longer one takes q.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

def table (q : ℝ) (hq : q ∈ Set.Ioc (3:ℝ) 6) : Table Bool Bool where
  send _ _ := 1
  back i x := if i = x then 2 else q - 1
  send_nonneg _ _ := zero_le_one
  back_nonneg i x := by split <;> linarith [hq.1]

def duration (C : Code Bool Bool) (q : ℝ) (i : C.Op) : ℝ :=
  if C.thread i = C.reg i then 3 else q

def weight (C : Code Bool Bool) (q : ℝ) (i j : C.Op) : ℝ :=
  if C.thread i = C.thread j then 0 else
    if C.write i then (if C.write j then 0 else duration C q j)
    else -duration C q i

structure Shape (C : Code Bool Bool) (G : C.Op → C.Op → Prop) : Prop where
  same : ∀ i j, C.thread i = C.thread j → (G i j ↔ i < j)
  cross : ∀ i j, G i j → C.thread i ≠ C.thread j →
    C.reg i = C.reg j ∧ (C.write i = true ∨ C.write j = true)
  prior : ∀ w r, C.write w = true → C.write r = false → C.thread w ≠ C.thread r →
    (G w r ∨ G r w) → ∀ k, C.thread k = C.thread r → k < r →
      C.write k = true → C.reg k = C.reg r → G k w

/-- Cross-thread edges of a tight closed walk. Consecutive edges
are joined by a possibly empty run of local program order. -/
structure Cycle {O : Type} [LinearOrder O] (a : O → Bool) (G : O → O → Prop)
    (W : O → O → ℝ) (t : O → ℝ) where
  F : Finset (O × O)
  nonempty : F.Nonempty
  edge : ∀ e ∈ F, G e.1 e.2
  tight : ∀ e ∈ F, t e.1 + W e.1 e.2 = t e.2
  cross : ∀ e ∈ F, a e.1 ≠ a e.2
  uniqueSource : ∀ e ∈ F, ∀ f ∈ F, a e.1 = a f.1 → t e.1 = t f.1 → e = f
  uniqueTarget : ∀ e ∈ F, ∀ f ∈ F, a e.2 = a f.2 → t e.2 = t f.2 → e = f
  next : ∀ e ∈ F, ∃ f ∈ F, a e.2 = a f.1 ∧ t e.2 = t f.1 ∧ e.2 ≤ f.1
  prev : ∀ f ∈ F, ∃ e ∈ F, a e.2 = a f.1 ∧ t e.2 = t f.1 ∧ e.2 ≤ f.1

end PhysicalMemory.Fixed.Two
