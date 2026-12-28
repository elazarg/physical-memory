module

public import PhysicalMemory.BendProgram

/-!
# The 55 issue times and the order of views

The parameters t and e are in physical time units. Thus e is the
epsilon of `notes/BEND.md` multiplied by t. The first three views at
O coincide. The helper supplies all three with one write.
-/

@[expose] public section

namespace PhysicalMemory.Bend

noncomputable def times (t x e : ℝ) : Fin 55 → ℝ :=
  let a := t
  let b := (4-2*x/3)*t
  let c := (2-x/6)*t
  let v (k r : ℝ) := k*(2*r + 10*e)
  let u (h r L : ℝ) := 5*r + 30*e - h*(L + 90*e)
  ![u 1 a (3*a) - 3*a - 100*e, v 0 a - a + 1*e, u 2 c (3*c/2) - 3*c/2 - 100*e,
    u 3 c (3*c/2), v 0 a + a + 5*e, v 1 a - a + 1*e,
    u 3 c (3*c/2) + t/10, v 1 a + a + 5*e, v 2 a - a + 1*e,
    v 2 a + a + 5*e, u 0 a (3*a), u 0 a (3*a) + t/10,
    u 0 c (3*c/2) - 3*c/2 - 100*e, u 1 c (3*c/2), u 1 c (3*c/2) + t/10,
    u 3 b (3*b/2) - 3*b/2 - 100*e, v 0 b - b + 2*e, u 0 a (3*a) - 3*a - 100*e,
    u 1 a (3*a), u 1 a (3*a) + t/10, v 0 b + b + 5*e,
    v 1 b - b + 2*e, u 1 b (3*b/2) - 3*b/2 - 100*e, u 2 b (3*b/2),
    u 2 b (3*b/2) + t/10, v 1 b + b + 5*e, v 2 b - b + 2*e,
    v 2 b + b + 5*e, u 0 b (3*b/2), u 0 b (3*b/2) + t/10,
    u 3 c (3*c/2) - 3*c/2 - 100*e, v 0 c - c + 3*e, u 2 b (3*b/2) - 3*b/2 - 100*e,
    u 3 b (3*b/2), v 0 c + c + 5*e, v 1 c - c + 3*e,
    u 3 b (3*b/2) + t/10, u 1 c (3*c/2) - 3*c/2 - 100*e, u 2 c (3*c/2),
    u 2 c (3*c/2) + t/10, v 1 c + c + 5*e, v 2 c - c + 3*e,
    v 2 c + c + 5*e, u 0 c (3*c/2), u 0 c (3*c/2) + t/10,
    u 0 b (3*b/2) - 3*b/2 - 100*e, u 1 b (3*b/2), u 1 b (3*b/2) + t/10,
    v 0 a + 4*e, v 1 a + 4*e, v 1 c + 4*e,
    v 2 a + 4*e, v 1 b + 4*e, v 2 c + 4*e,
    v 2 b + 4*e]

/-- Ranks of the landings and views. The reads at 4, 20, 34 share a slot. -/
def slot : Fin 55 → Fin 53 :=
  ![27, 0, 42, 47, 4, 5, 49, 7, 11, 13, 23, 25, 45, 50, 52,
    36, 1, 24, 26, 28, 4, 14, 39, 29, 31, 16, 20, 22, 32, 34,
    48, 2, 30, 35, 4, 8, 37, 51, 41, 43, 10, 17, 19, 44, 46,
    33, 38, 40, 3, 6, 9, 12, 15, 18, 21]

def sorted : Fin 53 → Fin 55 :=
  ![1, 16, 31, 48, 4, 5, 49, 7, 35, 50, 40, 8, 51, 9, 21,
    52, 25, 41, 53, 42, 26, 54, 27, 10, 17, 11, 18, 0, 19, 23,
    32, 24, 28, 45, 29, 33, 15, 36, 46, 22, 47, 38, 2, 39, 43,
    12, 44, 3, 30, 6, 13, 37, 14]

/-- The effective time at a register, plus a constant offset per
register to put all seven lists in a single strictly increasing order. -/
noncomputable def key {X : Type} [MetricSpace X] (o A B C : X) (t e : ℝ) : Fin 55 → ℝ :=
  let a := dist A o
  let b := dist B o
  let c := dist C o
  let v (k r : ℝ) := k*(2*r + 10*e)
  let u (h r L : ℝ) := 5*r + 30*e - h*(L + 90*e)
  ![u 1 a (3*a) - 3*a - 100*e + dist A B + 200*t, v 0 a + 1*e,
    u 2 c (3*c/2) - 3*c/2 - 100*e + dist C A + 500*t, u 3 c (3*c/2) + 600*t,
    v 0 a + 5*e, v 1 a + 1*e,
    u 3 c (3*c/2) + t/10 + 600*t, v 1 a + 5*e,
    v 2 a + 1*e, v 2 a + 5*e,
    u 0 a (3*a) + 100*t, u 0 a (3*a) + t/10 + 100*t,
    u 0 c (3*c/2) - 3*c/2 - 100*e + dist C A + 500*t, u 1 c (3*c/2) + 600*t,
    u 1 c (3*c/2) + t/10 + 600*t, u 3 b (3*b/2) - 3*b/2 - 100*e + dist B C + 400*t,
    v 0 b + 2*e, u 0 a (3*a) - 3*a - 100*e + dist A B + 100*t,
    u 1 a (3*a) + 200*t, u 1 a (3*a) + t/10 + 200*t,
    v 0 b + 5*e, v 1 b + 2*e,
    u 1 b (3*b/2) - 3*b/2 - 100*e + dist B C + 400*t, u 2 b (3*b/2) + 300*t,
    u 2 b (3*b/2) + t/10 + 300*t, v 1 b + 5*e,
    v 2 b + 2*e, v 2 b + 5*e,
    u 0 b (3*b/2) + 300*t, u 0 b (3*b/2) + t/10 + 300*t,
    u 3 c (3*c/2) - 3*c/2 - 100*e + dist C A + 600*t, v 0 c + 3*e,
    u 2 b (3*b/2) - 3*b/2 - 100*e + dist B C + 300*t, u 3 b (3*b/2) + 400*t,
    v 0 c + 5*e, v 1 c + 3*e,
    u 3 b (3*b/2) + t/10 + 400*t, u 1 c (3*c/2) - 3*c/2 - 100*e + dist C A + 600*t,
    u 2 c (3*c/2) + 500*t, u 2 c (3*c/2) + t/10 + 500*t,
    v 1 c + 5*e, v 2 c + 3*e,
    v 2 c + 5*e, u 0 c (3*c/2) + 500*t,
    u 0 c (3*c/2) + t/10 + 500*t, u 0 b (3*b/2) - 3*b/2 - 100*e + dist B C + 300*t,
    u 1 b (3*b/2) + 400*t, u 1 b (3*b/2) + t/10 + 400*t,
    v 0 a + 4*e, v 1 a + 4*e,
    v 1 c + 4*e, v 2 a + 4*e,
    v 1 b + 4*e, v 2 c + 4*e,
    v 2 b + 4*e]

end PhysicalMemory.Bend
