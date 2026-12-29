module

public import PhysicalMemory.Pattern
public import Mathlib.Order.WellFoundedSet

/-!
# Which comparisons must a pattern test?

Consider strict orders on the labelled events of a pattern, before any
geometric restrictions. A critical pair can be added by itself and a
cover can be deleted by itself. Thus a pattern forcing the order must
test every critical pair and every cover between distinct chains.
-/

@[expose] public section

namespace PhysicalMemory

/-- In a strict order one can add just the comparison from `x` to `y`
when they are incomparable and all consequences already hold. -/
def CriticalPair {E : Type} (r : E → E → Prop) (x y : E) : Prop :=
  x ≠ y ∧ ¬ r x y ∧ ¬ r y x ∧ (∀ z, r z x → r z y) ∧ ∀ z, r y z → r x z

/-- Every proper extension of a finite order compares a critical pair
in its indicated direction. Choose a new comparison with minimal
left endpoint and then maximal right endpoint. -/
theorem eq_of_no_critical_pair {E : Type} [Finite E] {r s : E → E → Prop}
    [IsStrictOrder E r] [IsStrictOrder E s] (le : ∀ x y, r x y → s x y)
    (miss : ∀ x y, CriticalPair r x y → ¬ s x y) : s = r := by
  let _ := partialOrderOfSO r
  have wl : WellFounded r := wellFounded_lt
  have wr : WellFounded (flip r) := wellFounded_gt
  funext i j
  refine propext ⟨fun h => ?_,le i j⟩
  by_contra hn
  obtain ⟨x,⟨y,hxy,hnxy⟩,hx⟩ := wl.has_min {a | ∃ b, s a b ∧ ¬ r a b} ⟨i,j,h,hn⟩
  obtain ⟨z,⟨hxz,hnxz⟩,hz⟩ := wr.has_min {b | s x b ∧ ¬ r x b} ⟨y,hxy,hnxy⟩
  refine miss x z ⟨?_,hnxz,?_,?_,?_⟩ hxz
  · rintro rfl
    exact irrefl_of s x hxz
  · exact fun hzx => irrefl_of s x (trans_of s hxz (le z x hzx))
  · intro w hw
    by_contra hn'
    exact hx w ⟨z,trans_of s (le w x hw) hxz,hn'⟩ hw
  · intro w hw
    by_contra hn'
    exact hz w ⟨trans_of s hxz (le z w hw),hn'⟩ hw

namespace Pattern

variable {E : Type}

/-- The chain order, arrivals and misses required by the pattern, with
events named by `e`. -/
structure Accepts (Q : Pattern) (e : E ≃ Q.Event) (r : E → E → Prop) : Prop where
  chain : ∀ i j, Q.chain (e i) = Q.chain (e j) → e i < e j → r i j
  reach : ∀ i j, Q.Reaches (e i) (e j) → r i j
  miss : ∀ i j, Q.Misses (e i) (e j) → ¬ r i j

/-- Among all strict orders on the same events, exactly `r` satisfies
the pattern. The identification of events is fixed. -/
structure Forces (Q : Pattern) (e : E ≃ Q.Event) (r : E → E → Prop) : Prop where
  strict : IsStrictOrder E r
  accepts : Q.Accepts e r
  unique : ∀ s, IsStrictOrder E s → Q.Accepts e s → s = r

variable {Q : Pattern} {e : E ≃ Q.Event} {r : E → E → Prop}

theorem Forces.miss (h : Q.Forces e r) {x y : E} (hc : CriticalPair r x y) :
    Q.Misses (e x) (e y) := by
  have := h.strict
  by_contra hn
  obtain ⟨hne,hnew,_,pred,succ⟩ := hc
  let s (a b : E) := r a b ∨ (a = x ∧ b = y)
  have hs : IsStrictOrder E s := by
    refine { irrefl := fun a ha => ha.elim (irrefl_of r a) fun he => hne (he.1.symm.trans he.2), trans := ?_ }
    · rintro a b c (hab|⟨rfl,rfl⟩) (hbc|⟨rfl,rfl⟩)
      · exact .inl (trans_of r hab hbc)
      · exact .inl (pred a hab)
      · exact .inl (succ c hbc)
      · exact (hne rfl).elim
  have he : s = r := by
    apply h.unique s hs
    refine ⟨fun a b h₁ h₂ => .inl (h.accepts.chain a b h₁ h₂),
      fun a b h₁ => .inl (h.accepts.reach a b h₁), ?_⟩
    rintro a b hm (hh|⟨rfl,rfl⟩)
    · exact h.accepts.miss a b hm hh
    · exact hn hm
  exact hnew (he ▸ (show s x y from .inr ⟨rfl,rfl⟩))

theorem Forces.reach (h : Q.Forces e r) {x y : E} (hxy : r x y)
    (cover : ∀ z, r x z → ¬ r z y) (hne : Q.chain (e x) ≠ Q.chain (e y)) :
    Q.Reaches (e x) (e y) := by
  have := h.strict
  by_contra hn
  let s (a b : E) := r a b ∧ ¬ (a = x ∧ b = y)
  have hs : IsStrictOrder E s := by
    refine { irrefl := fun a ha => irrefl_of r a ha.1, trans := ?_ }
    · rintro a b c hab hbc
      refine ⟨trans_of r hab.1 hbc.1, ?_⟩
      rintro ⟨rfl,rfl⟩
      exact cover b hab.1 hbc.1
  have he : s = r := by
    apply h.unique s hs
    refine ⟨fun a b h₁ h₂ => ⟨h.accepts.chain a b h₁ h₂, ?_⟩,
      fun a b h₁ => ⟨h.accepts.reach a b h₁, ?_⟩, fun a b hm hh => h.accepts.miss a b hm hh.1⟩
    · rintro ⟨rfl,rfl⟩
      exact hne h₁
    · rintro ⟨rfl,rfl⟩
      exact hn h₁
  have hh : s x y := he.symm ▸ hxy
  exact hh.2 ⟨rfl,rfl⟩

end Pattern
end PhysicalMemory
