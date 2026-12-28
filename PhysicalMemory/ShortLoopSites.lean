module

public import PhysicalMemory.NineteenProgram
public import PhysicalMemory.IntegerSchedule

/-!
# A robust schedule for nineteen operations

Measure time in units of `d / 1000`. Multiply the schedule from
`NineteenWitness` by 125 and delay each read by three ticks. This leaves
room for an error of one tick on each of the two legs of a signal.
-/

namespace PhysicalMemory.Nineteen

private def lower : Fin 3 → Fin 3 → ℕ :=
  ![![999, 999, 3999], ![3999, 1999, 999], ![1999, 3999, 999]]

private def upper : Fin 3 → Fin 3 → ℕ :=
  ![![1001, 1001, 4001], ![4001, 2001, 1001], ![2001, 4001, 1001]]

private def delayed : Fin 19 → ℕ :=
  ![1375, 2750, 2875, 5128, 5250, 7753, 7878,
    5253, 5375, 6128, 6253, 7628, 7878,
    0, 3000, 3125, 4503, 4625, 5500]

set_option synthInstance.maxSize 4096 in
private theorem robust : IntegerSchedule.Valid program lower upper delayed values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

/-- Six sites whose thread-to-register distances approximate those on
the circle suffice for the nineteen-operation read outcome at rest. -/
public theorem approximate {X : Type} [MetricSpace X] [Nonempty X] {d : ℝ}
    (hd : 0 < d) (A B C x y z : X)
    (ax : |dist A x - d| ≤ d/1000) (ay : |dist A y - d| ≤ d/1000)
    (az : |dist A z - 4*d| ≤ d/1000) (bx : |dist B x - 4*d| ≤ d/1000)
    (by' : |dist B y - 2*d| ≤ d/1000) (bz : |dist B z - d| ≤ d/1000)
    (cx : |dist C x - 2*d| ≤ d/1000) (cy : |dist C y - 4*d| ≤ d/1000)
    (cz : |dist C z - d| ≤ d/1000) : Possible (World.rest X) program values := by
  refine IntegerSchedule.possible program lower upper delayed values robust ![A,B,C] ![x,y,z]
    (show 0 < d/1000 by linarith) ?_
  intro i r
  simp only [abs_le] at ax ay az bx by' bz cx cy cz
  fin_cases i <;> fin_cases r <;> norm_num [lower, upper] <;> constructor <;> linarith

end PhysicalMemory.Nineteen
