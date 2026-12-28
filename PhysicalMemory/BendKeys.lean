module

public import PhysicalMemory.BendSchedule

/-!
# Ordering the landings and views in the 55-operation schedule

The shared first view at the centre occurs just once in `sorted`.
The lower bounds on the three distance gaps put each incoming write
after the local write. The upper bounds put it before the read.
-/

@[expose] public section

namespace PhysicalMemory.Bend

set_option maxHeartbeats 2000000 in
theorem keys {X : Type} [MetricSpace X] {o A B C : X} {t x e : ℝ}
    (h : Placement o A B C t x) (he : 0 < e) (he' : e ≤ x*t/10000)
    (hab : 100*e < dist A B - 3*dist A o)
    (hbc : 100*e < dist B C - 3*dist B o/2)
    (hca : 100*e < dist C A - 3*dist C o/2) :
    StrictMono (fun i => key o A B C t e (sorted i)) := by
  have bound := mul_le_mul_of_nonneg_right h.hx' h.ht.le
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> dsimp [sorted, key] <;>
    linarith only [he, he', h.ht, bound, h.hA, h.hB, h.hC, hab, h.hAB.2,
      hbc, h.hBC.2, hca, h.hCA.2]

end PhysicalMemory.Bend
