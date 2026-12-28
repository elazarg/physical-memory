module

public import PhysicalMemory.SpeedLine
public import PhysicalMemory.SpeedNecessary
public import PhysicalMemory.SpeedTags
public import PhysicalMemory.SpeedWitness

/-!
# Fourteen operations for a speed above one third

Only read values are observed. The helper, U, V and the two registers
can each be assigned freely to any of the three lines after the pass.
-/

@[expose] public section

namespace PhysicalMemory.Speed

theorem tagged_iff {v : ℝ} (hv : 0 < v) (hs : v < 1) :
    Possible (world (factor_gt hv hs)) program values ↔ 1/3 < v :=
  Iff.trans ⟨necessary (factor_gt hv hs), sufficient (factor_gt hv hs)⟩ (threshold hs)

theorem possible_iff {v : ℝ} (hv : 0 < v) (hs : v < 1) :
    Possible (world (factor_gt hv hs)) three answers ↔ 1/3 < v :=
  (three_iff _).trans (tagged_iff hv hs)

end PhysicalMemory.Speed
