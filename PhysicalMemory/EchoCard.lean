module

public import PhysicalMemory.EchoSlots

/-! # Operation count and alphabet of the repeated echo test -/

@[expose] public section

namespace PhysicalMemory.Echo

open Action

/-- Six single operations, two runs of m+1 operations and m resets. -/
theorem card_op (m : ℕ) : Nat.card (program m).Op = 3 * m + 8 := by
  change Nat.card (Op m) = _
  rw [← Nat.card_congr (proxy_equiv% (Op m))]
  simp
  omega

/-- x uses at most three values and y at most two, counting zero. -/
theorem reads_bounded {m : ℕ} (i : Op m) (r : Bool) (h : act i = read r) :
    values i ≤ if r then 1 else 2 := by
  cases i <;> cases h <;> simp [values]

theorem writes_bounded {m : ℕ} (i : Op m) (r : Bool) (v : ℕ) (h : act i = write r v) :
    v ≤ if r then 1 else 2 := by
  cases i <;> cases h <;> decide

end PhysicalMemory.Echo
