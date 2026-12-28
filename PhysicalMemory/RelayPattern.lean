module

public import PhysicalMemory.Speed
public import PhysicalMemory.PatternProgram

/-!
# A single pattern comparing two echo routes

Part 4 of Theorem 3 in `notes/ECHOES.md`. Start and finish on the
same chain. One route goes via the third line and then a times via
the second. Every signal on it must arrive early. The other goes b
times via the second and then via the third. Every signal on it must
arrive late. We choose one order on each chain for every speed.
-/

@[expose] public section

namespace PhysicalMemory.Relay

abbrev Event (a b : ℕ) :=
  (Fin (b+1) ⊕ Fin b) ⊕ Bool ⊕ (Fin (a+1) ⊕ Fin a)

variable {a b : ℕ}

/-- The two blocks on chain 0. They include the departure and the finish. -/
def start (i : Fin (b+1)) : Event a b := .inl (.inl i)
def finish (i : Fin (a+1)) : Event a b := .inr (.inr (.inl i))

/-- Reflections on chain 1. -/
def late (i : Fin b) : Event a b := .inl (.inr i)
def early (i : Fin a) : Event a b := .inr (.inr (.inr i))

/-- The early and late reflections on chain 2. -/
def mirror (j : Bool) : Event a b := .inr (.inl j)

def chain : Event a b → Fin 3
  | .inl (.inl _) | .inr (.inr (.inl _)) => 0
  | .inl (.inr _) | .inr (.inr (.inr _)) => 1
  | .inr (.inl _) => 2

def rank : Event a b → ℕ
  | .inl (.inl i) => i.val
  | .inl (.inr i) => i.val
  | .inr (.inl j) => j.toNat
  | .inr (.inr (.inl i)) => b + 1 + i.val
  | .inr (.inr (.inr i)) => b + 1 + i.val

def index (e : Event a b) : Fin 3 ×ₗ ℕ := toLex (chain e, rank e)

theorem index_inj : Function.Injective (index (a := a) (b := b)) := by
  rintro ((i|i)|(_|i|i)) ((j|j)|(_|j|j)) h <;>
    simp [index, chain, rank, Fin.ext_iff, Bool.toNat] at h ⊢ <;> grind

abbrev Edge (n : ℕ) := Option (Fin n) × Bool

def hit : Edge a → Event a b × Event a b
  | (none, false) => (start 0, mirror false)
  | (none, true) => (mirror false, finish 0)
  | (some i, false) => (finish i.castSucc, early i)
  | (some i, true) => (early i, finish i.succ)

def miss : Edge b → Event a b × Event a b
  | (none, false) => (start (Fin.last b), mirror true)
  | (none, true) => (mirror true, finish (Fin.last a))
  | (some i, false) => (start i.castSucc, late i)
  | (some i, true) => (late i, start i.succ)

def pattern (a b : ℕ) : Pattern where
  Chain := Fin 3
  Event := Event a b
  finite_chain := inferInstance
  finite := inferInstance
  order := LinearOrder.lift' index index_inj
  chain := chain
  Reaches e f := ∃ i, hit i = (e,f)
  Misses e f := ∃ i, miss i = (e,f)
  reaches_ne := by
    rintro e f ⟨⟨(_|i), (_|_)⟩, h⟩ <;> cases h <;> simp [chain, start, finish, mirror, early]
  misses_ne := by
    rintro e f ⟨⟨(_|i), (_|_)⟩, h⟩ <;> cases h <;> simp [chain, start, finish, mirror, late]

end PhysicalMemory.Relay
