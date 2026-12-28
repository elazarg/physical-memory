module

public import PhysicalMemory.NineteenProgram
public import PhysicalMemory.IntegerSchedule
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# A closed loop realizes the nineteen-operation outcome

The stations and cells stand at six of eight equally spaced sites
on a circle with its intrinsic metric. We use the schedule computed by
`checks/minimal_check.py` with one eighth of the distance between
consecutive sites as time unit.
-/

@[expose] public section

namespace PhysicalMemory.Nineteen

private def distances : Fin 3 → Fin 3 → ℕ :=
  ![![8,8,32], ![32,16,8], ![16,32,8]]

private def times : Fin 19 → ℕ :=
  ![11,22,23,41,42,62,63, 42,43,49,50,61,63, 0,24,25,36,37,44]

set_option synthInstance.maxSize 4096 in
private theorem valid : IntegerSchedule.Valid program distances distances times values := by
  unfold IntegerSchedule.Valid ReadsValue Program.Before
  decide +kernel

variable {X : Type} [MetricSpace X] [Nonempty X]

/-- Six sites suffice. Only the distances from the threads to the cells
need to be the ones on the loop, in units of d. -/
theorem at_sites {d : ℝ} (hd : 0 < d) (A B C x y z : X)
    (ax : dist A x = d) (ay : dist A y = d) (az : dist A z = 4*d)
    (bx : dist B x = 4*d) (by' : dist B y = 2*d) (bz : dist B z = d)
    (cx : dist C x = 2*d) (cy : dist C y = 4*d) (cz : dist C z = d) :
    ∃ E : Execution program (World.rest X), E.line = ![A,B,C] ∧ E.regLine = ![x,y,z] ∧
      E.Produces values := by
  refine IntegerSchedule.at_sites program distances distances times values valid ![A,B,C] ![x,y,z]
    (show 0 < d/8 by linarith) ?_
  intro i r
  fin_cases i <;> fin_cases r <;>
    norm_num [distances, ax, ay, az, bx, by', bz, cx, cy, cz] <;> constructor <;> linarith

/-- Put A, B, C at eighths 0, 3, 5 and x, y, z at eighths 7, 1, 4.
This works inside any metric space containing an isometric circle. -/
theorem of_circle {L : ℝ} [hp : Fact (0 < L)] {f : AddCircle L → X} (hf : Isometry f) :
    Possible (World.rest X) program values := by
  let d := L/8
  have hd : 0 < d := div_pos hp.out (by norm_num)
  have hL : L = 8*d := by unfold d; ring
  let p (u : ℝ) := f (u : AddCircle L)
  have arc (u v : ℝ) (h : |u-v| ≤ L/2) : dist (p u) (p v) = |u-v| := by
    unfold p
    rw [hf.dist_eq, dist_eq_norm, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff L hp.out.ne').2 (by rwa [abs_of_pos hp.out])
  have hx : p (7*d) = p (-d) := by
    unfold p
    rw [show 7*d = -d+L by linarith, AddCircle.coe_add_period]
  suffices h : ∃ E : Execution program (World.rest X),
      E.line = ![p 0,p (3*d),p (5*d)] ∧ E.regLine = ![p (7*d),p d,p (4*d)] ∧ E.Produces values by
    exact h.imp fun _ hw => hw.2.2
  apply at_sites hd
  case' ax => rw [hx]
  all_goals
    rw [arc _ _ (abs_le.mpr (by constructor <;> linarith))]
    first | rw [abs_of_pos (by linarith)]; linarith | rw [abs_of_neg (by linarith)]; linarith

theorem circle (L : ℝ) [Fact (0 < L)] : Possible (World.rest (AddCircle L)) program values :=
  of_circle (f := id) isometry_id

end PhysicalMemory.Nineteen
