module

public import PhysicalMemory.RoundTest.Order
public import PhysicalMemory.Free
public import PhysicalMemory.OrderConstraints

/-!
# A pattern forcing the 35-event order

Forcing the strict order takes only its positive pairs and the misses
at critical pairs. A matching puts fourteen of the positive pairs on
single threads. No test of their arrival is needed.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest

open Source Target

/-- Pair each source with a distinct target it reaches. -/
def partner : Source → Target
  | x₁ => y₄ ⟨(true,false,false), by decide⟩
  | x₂ a => y₄ ⟨(a,true,false), by simp⟩
  | x₃ (a,b) => y₄ ⟨(a,b,true), by simp⟩
  | x₄ s => if s.val.2.2 then y₃ s.val else if s.val.2.1 then y₂ (s.val.1,true) else y₁ s.val.1

private theorem matched : ∀ x, hit x (partner x) = true := by decide +kernel

private theorem unique_partner : ∀ x z, partner x = partner z → x = z := by decide +kernel

def chain : Event → Target := Sum.elim partner id

theorem same_chain (i j : Event) (h : chain i = chain j) :
    i = j ∨ before i j ∨ before j i := by
  rcases i with x | y <;> rcases j with z | w
  · exact .inl (congrArg Sum.inl (unique_partner x z h))
  · change partner x = w at h
    exact .inr (.inl (h ▸ matched x))
  · change y = partner z at h
    exact .inr (.inr (h.symm ▸ matched z))
  · exact .inl (congrArg Sum.inr (show y = w from h))

def reach (i j : Event) := before i j ∧ chain i ≠ chain j

private instance : DecidableRel before := by
  rintro (x|y) (z|w) <;> simp only [before] <;> infer_instance

private instance : DecidableRel reach := fun i j => by unfold reach; infer_instance

private instance : DecidableRel (CriticalPair before) := fun i j => by
  unfold CriticalPair
  infer_instance

set_option maxHeartbeats 1500000 in
theorem count_reach : Nat.card {x : Event × Event // reach x.1 x.2} = 119 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem count_miss : Nat.card {x : Event × Event // CriticalPair before x.1 x.2} = 247 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem count_hit : Nat.card {x : Source × Target // hit x.1 x.2 = true} = 133 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- Order the copies within each side by group and then by sign list. -/
def sourceIndex : Source → ℕ
  | x₁ => 0
  | x₂ a => 1 + a.toNat
  | x₃ (a,b) => 3 + 2*a.toNat + b.toNat
  | x₄ s => 6 + 4*s.val.1.toNat + 2*s.val.2.1.toNat + s.val.2.2.toNat

def targetIndex : Target → ℕ
  | y₁ a => a.toNat
  | y₂ (a,b) => 2 + 2*a.toNat + b.toNat
  | y₃ (a,b,c) => 6 + 4*a.toNat + 2*b.toNat + c.toNat
  | y₄ s => 13 + 4*s.val.1.toNat + 2*s.val.2.1.toNat + s.val.2.2.toNat

local instance : LinearOrder Source := LinearOrder.lift' sourceIndex (by
  have h : ∀ i j, sourceIndex i = sourceIndex j → i = j := by decide +kernel
  exact fun i j => h i j)

local instance : LinearOrder Target := LinearOrder.lift' targetIndex (by
  have h : ∀ i j, targetIndex i = targetIndex j → i = j := by decide +kernel
  exact fun i j => h i j)

def pattern : Pattern where
  Chain := Target
  Event := Event
  finite_chain := inferInstance
  finite := inferInstance
  order := LinearOrder.lift' toLex toLex.injective
  chain := chain
  Reaches := reach
  Misses := CriticalPair before
  reaches_ne _ _ h := h.2
  misses_ne i j h he := (same_chain i j he).elim h.1 fun h' => h'.elim h.2.1 h.2.2.1

theorem forces : pattern.Forces (Equiv.refl Event) before := by
  refine ⟨inferInstance,?_,?_⟩
  · refine ⟨?_,fun _ _ h => h.1,fun _ _ h => h.2.1⟩
    intro i j he hlt
    rcases same_chain i j he with h|h|h
    · subst j
      exact (lt_irrefl _ hlt).elim
    · exact h
    rcases i with x | y <;> rcases j with z | w <;> contradiction
  · intro s hs ha
    refine eq_of_no_critical_pair (s := s) ?_ ha.miss
    intro i j h
    by_cases he : chain i = chain j
    · apply ha.chain i j he
      rcases i with x | y <;> rcases j with z | w <;> try contradiction
      exact Sum.Lex.inl_lt_inr _ _
    exact ha.reach i j ⟨h,he⟩

theorem pattern_iff {X : Type} [MetricSpace X] [Nonempty X] (hp : ShortestPaths X) :
    Occurs pattern (World.moving X) ↔ OccursOver X before := by
  rw [occurs_moving_iff hp]
  constructor
  · rintro ⟨s,hs,ho,hc,hr,hm⟩
    exact (forces.unique s hs ⟨hc,hr,hm⟩) ▸ ho
  · exact fun ho => ⟨before,(inferInstance : IsStrictOrder Event before),ho,
      forces.accepts.chain,forces.accepts.reach,forces.accepts.miss⟩

end PhysicalMemory.RoundTest
