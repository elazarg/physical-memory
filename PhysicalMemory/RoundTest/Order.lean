module

public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Defs.PartialOrder

/-!
# The 35 events of ROUND

Each side is an antichain. The later of two groups supplies the sign
of the comparison, except that the last two groups always miss.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

abbrev Triple := Bool × Bool × Bool

/-- The last two groups omit just the all-minus copy. -/
abbrev Last := {s : Triple // s ≠ (false, false, false)}

inductive Source
  | x₁
  | x₂ (a : Bool)
  | x₃ (s : Bool × Bool)
  | x₄ (s : Last)
  deriving DecidableEq, Fintype

inductive Target
  | y₁ (a : Bool)
  | y₂ (s : Bool × Bool)
  | y₃ (s : Triple)
  | y₄ (s : Last)
  deriving DecidableEq, Fintype

abbrev Event := Source ⊕ Target

open Source Target

def hit : Source → Target → Bool
  | x₁, y₁ a => a
  | x₁, y₂ s => s.1
  | x₁, y₃ s => s.1
  | x₁, y₄ s => s.val.1
  | x₂ a, y₁ _ => a
  | x₂ _, y₂ s => s.2
  | x₂ _, y₃ s => s.2.1
  | x₂ _, y₄ s => s.val.2.1
  | x₃ s, y₁ _ => s.1
  | x₃ s, y₂ _ => s.2
  | x₃ _, y₃ s => s.2.2
  | x₃ _, y₄ s => s.val.2.2
  | x₄ s, y₁ _ => s.val.1
  | x₄ s, y₂ _ => s.val.2.1
  | x₄ s, y₃ _ => s.val.2.2
  | x₄ _, y₄ _ => false

def before : Event → Event → Prop
  | .inl x, .inr y => hit x y = true
  | _, _ => False

instance : IsStrictOrder Event before where
  irrefl e := by cases e <;> exact id
  trans a b c := by cases a <;> cases b <;> cases c <;> simp [before]

theorem card : Fintype.card Event = 35 := by decide

/-- This miss supplies the upper time bound in the spherical case. -/
theorem exists_miss (y : Target) : ∃ x, hit x y = false := by
  cases y with
  | y₁ => exact ⟨x₂ false, rfl⟩
  | y₂ => exact ⟨x₃ (false, false), rfl⟩
  | y₃ => exact ⟨x₄ ⟨(true, false, false), by decide⟩, rfl⟩
  | y₄ => exact ⟨x₄ ⟨(true, false, false), by decide⟩, rfl⟩

end PhysicalMemory.RoundTest
