module

public import PhysicalMemory.World
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Programs, executions and outcomes

Section 2 of the memory paper. A thread is a finite sequence of operations. We represent all threads at
once by a finite, linearly ordered type of operations with a map to threads. Only the order between
operations of one thread has a meaning. There are finitely many threads and registers.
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
  finite_thread : Finite Thread
  finite_reg : Finite Reg
  finite : Finite Op
  order : LinearOrder Op
  thread : Op → Thread
  act : Op → Action Reg

attribute [instance] Program.finite_thread Program.finite_reg Program.finite Program.order

/-- The operation `w` is a write to `r`. -/
def Program.IsWrite (P : Program) (w : P.Op) (r : P.Reg) : Prop := ∃ v, P.act w = .write r v

/-- The operation `w` comes before `i` in the same thread. -/
def Program.Before (P : Program) (w i : P.Op) : Prop := P.thread w = P.thread i ∧ w < i

/-- The rule for reads: the read `i` of `r` returns `a`, where `K` are the writes that `i` knows, and `le` is the
order in which they land. The first case is forwarding. -/
def ReadsValue (P : Program) (i : P.Op) (r : P.Reg) (a : ℕ) (K : P.Op → Prop) (le : P.Op → P.Op → Prop) :
    Prop :=
  (∃ w, P.act w = .write r a ∧ P.Before w i ∧ ¬ K w ∧
    ∀ w', P.IsWrite w' r → P.Before w' i → ¬ K w' → w' ≤ w) ∨
  ((∀ w, P.IsWrite w r → P.Before w i → K w) ∧
    ((∃ w, P.act w = .write r a ∧ K w ∧ ∀ w', P.IsWrite w' r → K w' → le w' w) ∨
      (a = 0 ∧ ∀ w, P.IsWrite w r → ¬ K w)))

/-- The value depends only on the known writes to the register and on their order. -/
theorem ReadsValue.congr {P : Program} {i : P.Op} {r : P.Reg} {a : ℕ} {K K' : P.Op → Prop} {le le' : P.Op → P.Op → Prop}
    (hK : ∀ w, P.IsWrite w r → (K w ↔ K' w))
    (hle : ∀ w w', P.IsWrite w r → P.IsWrite w' r → K w → K w' → le w w' → le' w w')
    (h : ReadsValue P i r a K le) : ReadsValue P i r a K' le' := by
  rcases h with ⟨w, hw, hb, hn, hmax⟩ | ⟨hown, ⟨w, hw, hkw, hmax⟩ | ⟨h0, hn⟩⟩
  · exact .inl ⟨w, hw, hb, fun h => hn ((hK w ⟨_, hw⟩).2 h),
      fun w' hw' hb' hn' => hmax w' hw' hb' fun h => hn' ((hK w' hw').1 h)⟩
  · exact .inr ⟨fun w' hw' hb' => (hK w' hw').1 (hown w' hw' hb'), .inl ⟨w, hw, (hK w ⟨_, hw⟩).1 hkw,
      fun w' hw' hk' => hle w' w hw' ⟨_, hw⟩ ((hK w' hw').2 hk') hkw (hmax w' hw' ((hK w' hw').2 hk'))⟩⟩
  · exact .inr ⟨fun w' hw' hb' => (hK w' hw').1 (hown w' hw' hb'),
      .inr ⟨h0, fun w' hw' hk' => hn w' hw' ((hK w' hw').2 hk')⟩⟩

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

/-- The read `i` of `r` returns `v`. -/
def Returns (r : P.Reg) (i : P.Op) (v : ℕ) : Prop :=
  ReadsValue P i r v (E.Known r · i) (E.land r · ≤ E.land r ·)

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
    (h : E.Returns r i v) : E'.Returns r i v :=
  ReadsValue.congr hk hl h

/-- Two writes that land on a register do so at different times. -/
theorem land_inj {r : P.Reg} {w w' i i' : P.Op} (hw : P.IsWrite w r) (hw' : P.IsWrite w' r)
    (hk : E.Known r w i) (_ : E.Known r w' i') (h : E.land r w = E.land r w') : w = w' := by
  by_contra hne
  obtain ⟨ℓ, hℓ, -⟩ := hk
  exact E.land_ne r w w' hw hw' hne ℓ hℓ (h.symm.trans hℓ)

/-- The rule for reads determines exactly one value. -/
theorem existsUnique_returns (E : Execution P M) (r : P.Reg) (i : P.Op) : ∃! v, E.Returns r i v := by
  classical
  by_cases hO : ∃ w, P.IsWrite w r ∧ P.Before w i ∧ ¬ E.Known r w i
  · obtain ⟨w, ⟨⟨v, hv⟩, hb, hn⟩, hmax⟩ := Set.exists_max_image
      {w | P.IsWrite w r ∧ P.Before w i ∧ ¬ E.Known r w i} id (Set.toFinite _) hO
    refine ⟨v, .inl ⟨w, hv, hb, hn, fun w' h h' h'' => hmax w' ⟨h, h', h''⟩⟩, fun v' h => ?_⟩
    rcases h with ⟨w', hv', hb', hn', hmax'⟩ | ⟨hown, -⟩
    · obtain rfl := le_antisymm (hmax w' ⟨⟨_, hv'⟩, hb', hn'⟩) (hmax' w ⟨_, hv⟩ hb hn)
      exact (Action.write.inj (hv'.symm.trans hv)).2
    · exact absurd (hown w ⟨_, hv⟩ hb) hn
  have hown : ∀ w, P.IsWrite w r → P.Before w i → E.Known r w i := fun w h h' => by
    by_contra hn; exact hO ⟨w, h, h', hn⟩
  by_cases hK : ∃ w, P.IsWrite w r ∧ E.Known r w i
  · obtain ⟨w, ⟨⟨v, hv⟩, hk⟩, hmax⟩ := Set.exists_max_image
      {w | P.IsWrite w r ∧ E.Known r w i} (E.land r) (Set.toFinite _) hK
    refine ⟨v, .inr ⟨hown, .inl ⟨w, hv, hk, fun w' h h' => hmax w' ⟨h, h'⟩⟩⟩, fun v' h => ?_⟩
    rcases h with ⟨w', hv', hb', hn', -⟩ | ⟨-, ⟨w', hv', hk', hmax'⟩ | ⟨-, hn⟩⟩
    · exact absurd (hown w' ⟨_, hv'⟩ hb') hn'
    · obtain rfl := land_inj ⟨_, hv'⟩ ⟨_, hv⟩ hk' hk
        (le_antisymm (hmax w' ⟨⟨_, hv'⟩, hk'⟩) (hmax' w ⟨_, hv⟩ hk))
      exact (Action.write.inj (hv'.symm.trans hv)).2
    · exact absurd hk (hn w ⟨_, hv⟩)
  · refine ⟨0, .inr ⟨hown, .inr ⟨rfl, fun w h h' => hK ⟨w, h, h'⟩⟩⟩, fun v' h => ?_⟩
    rcases h with ⟨w', hv', hb', hn', -⟩ | ⟨-, ⟨w', hv', hk', -⟩ | ⟨h0, -⟩⟩
    · exact absurd (hown w' ⟨_, hv'⟩ hb') hn'
    · exact absurd ⟨w', ⟨_, hv'⟩, hk'⟩ hK
    · exact h0

end Execution

/-- The outcome `v` of the program `P` is possible in the world `M`. -/
def Possible (M : World) (P : Program) (v : P.Op → ℕ) : Prop := ∃ E : Execution P M, E.Produces v

end PhysicalMemory
