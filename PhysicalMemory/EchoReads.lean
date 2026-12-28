module

public import PhysicalMemory.EchoSlots

/-!
# The two register orders for the repeated echo test

A read occupies a slot immediately after the write it sees, except for
the first read on U, which precedes all writes to x. In particular each
reset on U is followed by a fresh tag from V before the next hit.
-/

@[expose] public section

namespace PhysicalMemory.Echo

open Action

/-- Slots distinguish all events on one register, including reads. -/
theorem slot_inj {m : ℕ} {i j : Op m} (hr : reg i = reg j) (he : slot i = slot j) : i = j := by
  cases i <;> cases j <;> simp [reg, slot] at hr he ⊢ <;> omega

/-- In the proposed orders no read needs forwarding. -/
private theorem own_visible {m : ℕ} (i : Op m) (r : Bool) (hi : act i = read r)
    (w : Op m) (hw : (program m).IsWrite w r) (hb : (program m).Before w i) :
    slot w ≤ slot i := by
  rw [before_iff] at hb
  change ∃ v, act w = write r v at hw
  cases i <;> simp [act] at hi <;> subst r <;>
    cases w <;> simp [act, thread, rank, slot] at hw hb ⊢ <;> omega

/-- The slot orders produce exactly the specified read values for every length. -/
theorem slot_reads (m : ℕ) (i : Op m) (r : Bool) (hi : (program m).act i = read r) :
    ReadsValue (program m) i r (values i) (fun w => slot w ≤ slot i) (fun u w => slot u ≤ slot w) := by
  change act i = read r at hi
  refine .inr ⟨own_visible i r hi, ?_⟩
  cases i <;> simp [act] at hi <;> subst r
  case miss =>
    refine .inr ⟨rfl, ?_⟩
    intro w hw
    change ∃ v, act w = write false v at hw
    cases w <;> simp [act, slot] at hw ⊢
  case hit i =>
    refine .inl ⟨Op.tag i, rfl, ?_, ?_⟩
    · simp [slot]
    · intro w hw hk
      change ∃ v, act w = write false v at hw
      cases w <;> simp [act, slot] at hw hk ⊢ <;> omega
  case flash =>
    refine .inl ⟨Op.helper, rfl, by simp [slot], ?_⟩
    intro w hw hk
    change ∃ v, act w = write false v at hw
    cases w <;> simp [act, slot] at hw hk ⊢ <;> omega
  case done =>
    refine .inl ⟨Op.start, rfl, by simp [slot], ?_⟩
    intro w hw hk
    change ∃ v, act w = write true v at hw
    cases w <;> simp [act, slot] at hw hk ⊢

end PhysicalMemory.Echo
