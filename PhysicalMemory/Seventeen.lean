module

public import PhysicalMemory.SeventeenProgram
public import PhysicalMemory.Quadrilateral

/-!
# Seventeen operations exclude the quadrilateral inequality

This is the obstruction in Theorem 1 of `notes/MINIMAL.md`. The four
comparisons we need follow directly from the nine reads, including the
rule for forwarding. No order of landings is supplied by the observer.
-/

@[expose] public section

namespace PhysicalMemory.Seventeen

variable {X : Type} [MetricSpace X]

/-- Four strict comparisons forced by the program at the given positions. -/
def Conditions (A B C x y z : X) : Prop :=
  dist A x + dist C x + dist C z + dist B z < dist A y + dist B y ∧
  3 * (dist A x + dist B x) < dist A y + dist B y ∧
  dist A y + dist C y < dist A z + dist C z ∧
  dist A y + dist B z + 2 * dist C z < dist A z + dist B y

/-- Every tag in a given cell is used by just one write. -/
private theorem unique {r : Fin 3} {v : ℕ} {i j : Fin 17}
    (hi : program.act i = .write r v) (hj : program.act j = .write r v) : i = j := by
  fin_cases i <;> cases hi <;> fin_cases j <;> first | rfl | cases hj

private theorem nonzero (r : Fin 3) (i : Fin 17) : program.act i ≠ .write r 0 := by
  intro h
  fin_cases i <;> cases h

/-- The first two loops share B's miss of A's first write. The last
loop uses B's miss of C's write and A's miss of B's write. -/
theorem necessary [Nonempty X] {E : Execution program (Delays.metric X).world} (hr : E.Produces values) :
    Conditions (X := X) (E.line 0) (E.line 1) (E.line 2) (E.regLine 0) (E.regLine 1) (E.regLine 2) := by
  let a : Fin 3 → X := E.line
  let b : Fin 3 → X := E.regLine
  let t := E.issue
  have g (i j : Fin 17) (h : program.Before i j) : t i < t j := E.time_lt i j h
  have known (r : Fin 3) (w i : Fin 17) : E.Known r w i ↔
      t w + dist (a (program.thread w)) (b r) + dist (a (program.thread i)) (b r) ≤ t i := by
    rw [dist_comm (a (program.thread i))]
    exact E.known_iff _ _ _
  have hit (i w : Fin 17) (r : Fin 3) (hi : program.act i = .read r)
      (hw : program.act w = .write r (values i)) (hn : ¬ program.Before w i) :
      t w + dist (a (program.thread w)) (b r) + dist (a (program.thread i)) (b r) ≤ t i :=
    (known r w i).1 ((hr i r hi).remote (fun h => nonzero r w (h ▸ hw))
      (fun _ hj => unique hj hw) hn).1
  have miss (i w : Fin 17) (r : Fin 3) (hi : program.act i = .read r)
      (h0 : values i = 0) (hw : program.IsWrite w r) :
      t i < t w + dist (a (program.thread w)) (b r) + dist (a (program.thread i)) (b r) := by
    apply lt_of_not_ge
    intro h
    have h' := hr i r hi
    rw [h0] at h'
    rcases h' with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj, -⟩ | ⟨-, hn⟩⟩
    exacts [nonzero r j hj, nonzero r j hj, hn w hw ((known r w i).2 h)]
  let A := a 0
  let B := a 1
  let C := a 2
  let x := b 0
  let y := b 1
  let z := b 2
  have cx : t 1 + dist A x + dist C x ≤ t 14 :=
    hit 14 1 0 rfl rfl (by unfold Program.Before; decide)
  have bz : t 16 + dist C z + dist B z ≤ t 10 :=
    hit 10 16 2 rfl rfl (by unfold Program.Before; decide)
  have by₁ : t 11 < t 0 + dist A y + dist B y := miss 11 0 1 rfl rfl ⟨1, rfl⟩
  have bx₁ : t 1 + dist A x + dist B x ≤ t 7 :=
    hit 7 1 0 rfl rfl (by unfold Program.Before; decide)
  have ax : t 8 + dist B x + dist A x ≤ t 2 :=
    hit 2 8 0 rfl rfl (by unfold Program.Before; decide)
  have bx₃ : t 3 + dist A x + dist B x ≤ t 9 :=
    hit 9 3 0 rfl rfl (by unfold Program.Before; decide)
  have ay : t 13 + dist C y + dist A y ≤ t 4 :=
    hit 4 13 1 rfl rfl (by unfold Program.Before; decide)
  have az₁ : t 5 < t 12 + dist C z + dist A z := miss 5 12 2 rfl rfl ⟨1, rfl⟩
  have az₂ : t 5 < t 6 + dist B z + dist A z := miss 5 6 2 rfl rfl ⟨2, rfl⟩
  have cz : t 6 + dist B z + dist C z ≤ t 15 :=
    hit 15 6 2 rfl rfl (by unfold Program.Before; decide)
  have by₂ : t 11 < t 13 + dist C y + dist B y := miss 11 13 1 rfl rfl ⟨2, rfl⟩
  change Conditions A B C x y z
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [g 0 1 ⟨rfl, by decide⟩, cx, g 14 16 ⟨rfl, by decide⟩, bz,
      g 10 11 ⟨rfl, by decide⟩, by₁]
  · linarith only [g 0 1 ⟨rfl, by decide⟩, bx₁, g 7 8 ⟨rfl, by decide⟩, ax,
      g 2 3 ⟨rfl, by decide⟩, bx₃, g 9 11 ⟨rfl, by decide⟩, by₁]
  · linarith only [ay, g 4 5 ⟨rfl, by decide⟩, az₁, g 12 13 ⟨rfl, by decide⟩]
  · linarith only [ay, g 4 5 ⟨rfl, by decide⟩, az₂, cz, g 15 16 ⟨rfl, by decide⟩, bz,
      g 10 11 ⟨rfl, by decide⟩, by₂]

/-- The quadrilateral with sides AB and zy contradicts the four
comparisons. The last step factors the difference into two positive terms. -/
theorem obstruction (hq : Quadrilateral X) (A B C x y z : X) : ¬ Conditions A B C x y z := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  let p := dist B y - dist B z
  let q := dist A z - dist A y
  have ab : 3 * dist A B < dist A y + dist B y := by
    linarith [dist_triangle A x B, dist_comm x B]
  have zy : dist z y < p + 2*q := by
    unfold p q
    linarith [dist_triangle z C y, dist_comm z C]
  have h₅ : 0 < p - q := by
    unfold p q
    linarith [dist_triangle A x C, dist_triangle A C z, dist_comm x C]
  have h₆ : 0 < 4 * dist B z + p - 2 * dist A y - 3*q := by
    unfold p q
    linarith [dist_triangle A B z]
  have h₇ : 3 * dist A B * dist z y < (dist A y + dist B y) * (p + 2*q) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ab.le dist_nonneg)
      (mul_lt_mul_of_pos_left zy (lt_of_le_of_lt (by positivity) ab))
  have h₈ := mul_pos h₅ h₆
  unfold p q at h₇ h₈
  linarith only [hq A B z y, h₇, h₈]

/-- Free placements, all parts at rest, read values only. -/
theorem impossible [Nonempty X] (hq : Quadrilateral X) :
    ¬ Possible (World.rest X) program values := by
  rintro ⟨E, hr⟩
  exact obstruction hq _ _ _ _ _ _ (necessary (X := X) (E := E) hr)

/-- No dimension bound is needed. -/
theorem inner (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ¬ Possible (World.rest V) program values :=
  impossible (quadrilateral_inner V)

end PhysicalMemory.Seventeen
