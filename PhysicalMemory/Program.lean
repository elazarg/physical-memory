module

public import PhysicalMemory.World

/-!
# Programs, executions and outcomes

Section 2 of the memory paper. A thread is a finite sequence of operations. We represent all threads at
once by a finite, linearly ordered type of operations with a map to threads. Only the order between
operations of one thread has a meaning.
-/

@[expose] public section

namespace PhysicalMemory

/-- An operation on a register. Values are natural numbers, and every register holds `0` initially. -/
inductive Action (R : Type) where
  | write (r : R) (v : ℕ)
  | read (r : R)

structure Program where
  Thread : Type
  Reg : Type
  Op : Type
  finite : Finite Op
  order : LinearOrder Op
  thread : Op → Thread
  act : Op → Action Reg

attribute [instance] Program.finite Program.order

/-- The operation `w` is a write to `r`. -/
def Program.IsWrite (P : Program) (w : P.Op) (r : P.Reg) : Prop := ∃ v, P.act w = .write r v

/-- The operation `w` comes before `i` in the same thread. -/
def Program.Before (P : Program) (w i : P.Op) : Prop := P.thread w = P.thread i ∧ w < i

/-- A placement of threads and registers on lines, and times for the operations. -/
structure Execution (P : Program) (M : World) where
  line : P.Thread → M.Line
  regLine : P.Reg → M.Line
  time : ∀ o, M.clock (line (P.thread o))
  time_lt : ∀ o o', P.Before o o' → (time o : ℝ) < time o'
  /-- No two writes land on a register at the same moment. -/
  land_ne : ∀ r w w', P.IsWrite w r → P.IsWrite w' r → w ≠ w' → ∀ ℓ : M.clock (regLine r),
    M.arr _ (regLine r) (time w) = ℓ → M.arr _ (regLine r) (time w') ≠ ℓ

namespace Execution

variable {P : Program} {M : World} (E : Execution P M)

/-- When the write `w` lands on the register `r`. -/
def land (r : P.Reg) (w : P.Op) : WithTop (M.clock (E.regLine r)) :=
  M.arr (E.line (P.thread w)) (E.regLine r) (E.time w)

/-- The write `w` to `r` is known to the operation `i`: it has landed, and a signal from the landing
has arrived. -/
def Known (r : P.Reg) (w i : P.Op) : Prop :=
  ∃ ℓ : M.clock (E.regLine r), E.land r w = ℓ ∧ M.arr _ (E.line (P.thread i)) ℓ ≤ E.time i

/-- The read `i` of `r` returns `v`. The first case is forwarding. -/
def Returns (r : P.Reg) (i : P.Op) (v : ℕ) : Prop :=
  (∃ w, P.act w = .write r v ∧ P.Before w i ∧ ¬ E.Known r w i ∧
    ∀ w', P.IsWrite w' r → P.Before w' i → ¬ E.Known r w' i → w' ≤ w) ∨
  ((∀ w, P.IsWrite w r → P.Before w i → E.Known r w i) ∧
    ((∃ w, P.act w = .write r v ∧ E.Known r w i ∧
        ∀ w', P.IsWrite w' r → E.Known r w' i → E.land r w' ≤ E.land r w) ∨
      (v = 0 ∧ ∀ w, P.IsWrite w r → ¬ E.Known r w i)))

/-- The execution produces the outcome `v`. The value of `v` at a write has no meaning. -/
def Produces (v : P.Op → ℕ) : Prop := ∀ i r, P.act i = .read r → E.Returns r i (v i)

variable {E}

/-- A value other than `0` was written, and the write is known or forwarded. -/
theorem Returns.exists_write {r : P.Reg} {i : P.Op} {v : ℕ} (h : E.Returns r i v) (hv : v ≠ 0) :
    ∃ w, P.act w = .write r v ∧ (P.Before w i ∨ E.Known r w i) := by
  rcases h with ⟨w, hw, hb, -⟩ | ⟨-, ⟨w, hw, hk, -⟩ | ⟨h0, -⟩⟩
  exacts [⟨w, hw, .inl hb⟩, ⟨w, hw, .inr hk⟩, absurd h0 hv]

/-- If a register has one write and the read knows it, the read returns its value. -/
theorem returns_of_unique {r : P.Reg} {w i : P.Op} {v : ℕ} (hw : P.act w = .write r v)
    (h : ∀ w', P.IsWrite w' r → w' = w) (hk : E.Known r w i) : E.Returns r i v :=
  .inr ⟨fun w' hw' _ => h w' hw' ▸ hk, .inl ⟨w, hw, hk, fun w' hw' _ => h w' hw' ▸ le_rfl⟩⟩

/-- What a read returns depends only on the writes that it knows and on the order in which they land. -/
theorem returns_congr {M' : World} {E' : Execution P M'} {r : P.Reg} {i : P.Op} {v : ℕ}
    (hk : ∀ w, P.IsWrite w r → (E.Known r w i ↔ E'.Known r w i))
    (hl : ∀ w w', P.IsWrite w r → P.IsWrite w' r → E.Known r w i → E.Known r w' i →
      E.land r w ≤ E.land r w' → E'.land r w ≤ E'.land r w')
    (h : E.Returns r i v) : E'.Returns r i v := by
  rcases h with ⟨w, hw, hb, hn, hmax⟩ | ⟨hown, ⟨w, hw, hkw, hmax⟩ | ⟨h0, hn⟩⟩
  · exact .inl ⟨w, hw, hb, fun h => hn ((hk w ⟨_, hw⟩).2 h),
      fun w' hw' hb' hn' => hmax w' hw' hb' fun h => hn' ((hk w' hw').1 h)⟩
  · exact .inr ⟨fun w' hw' hb' => (hk w' hw').1 (hown w' hw' hb'), .inl ⟨w, hw, (hk w ⟨_, hw⟩).1 hkw,
      fun w' hw' hk' => hl w' w hw' ⟨_, hw⟩ ((hk w' hw').2 hk') hkw
        (hmax w' hw' ((hk w' hw').2 hk'))⟩⟩
  · exact .inr ⟨fun w' hw' hb' => (hk w' hw').1 (hown w' hw' hb'),
      .inr ⟨h0, fun w' hw' hk' => hn w' hw' ((hk w' hw').2 hk')⟩⟩

end Execution

/-- The outcome `v` of the program `P` is possible in the world `M`. -/
def Possible (M : World) (P : Program) (v : P.Op → ℕ) : Prop := ∃ E : Execution P M, E.Produces v

end PhysicalMemory
