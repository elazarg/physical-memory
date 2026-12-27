module

public import PhysicalMemory.World

/-!
# Patterns

Definition 3.1 of the memory paper. As for programs, the chains are given by one finite, linearly
ordered type of events with a map to chains. There are finitely many chains, and some may be empty.
-/

@[expose] public section

namespace PhysicalMemory

structure Pattern where
  Chain : Type
  Event : Type
  finite_chain : Finite Chain
  finite : Finite Event
  order : LinearOrder Event
  chain : Event → Chain
  Reaches : Event → Event → Prop
  Misses : Event → Event → Prop
  reaches_ne : ∀ e f, Reaches e f → chain e ≠ chain f
  misses_ne : ∀ e f, Misses e f → chain e ≠ chain f

attribute [instance] Pattern.finite_chain Pattern.finite Pattern.order

/-- Lines for the chains and times for the events, as the pattern requires. -/
structure Occurrence (Q : Pattern) (M : World) where
  line : Q.Chain → M.Line
  time : ∀ e, M.clock (line (Q.chain e))
  time_lt : ∀ e f, Q.chain e = Q.chain f → e < f → (time e : ℝ) < time f
  reaches : ∀ e f, Q.Reaches e f → M.arr _ (line (Q.chain f)) (time e) < time f
  misses : ∀ e f, Q.Misses e f → time f < M.arr _ (line (Q.chain f)) (time e)

def Occurs (Q : Pattern) (M : World) : Prop := Nonempty (Occurrence Q M)

end PhysicalMemory
