module

public import PhysicalMemory.Loop
public import PhysicalMemory.FourPoint

/-!
# Eight operations and the complete landing orders

In the second test from `notes/LOOP.md`, the observed order on x certifies
a comparison that the nine-operation program needs a read to make.
The exact timing threshold survives. An execution on the line shows
what happens when the observer keeps only the reads and final values.
-/

@[expose] public section

namespace PhysicalMemory.LoopOrders

open Action

/-- A, B and C have indices 0, 1 and 2. The registers x and y are false and true. -/
abbrev program := Program.numbered (![0,0,0,0,1,1,2,2] : Fin 8 → Fin 3)
  ![write false 2, write true 1, read false, read true,
    read true, write false 3, write true 2, write false 1]

def values : Fin 8 → ℕ := ![0,0,3,1,1,0,0,0]

variable {X : Type} [Nonempty X] {D : Delays X} {h : ℝ}

/-- The complete order of writes by tag is 1,2,3 on x and 1,2 on y. -/
def Orders (E : Execution program D.world) : Prop :=
  E.landing false 7 < E.landing false 0 ∧ E.landing false 0 < E.landing false 5 ∧
    E.landing true 1 < E.landing true 6

private theorem writes_x (i : Fin 8) (hi : program.IsWrite i false) : i = 7 ∨ i = 0 ∨ i = 5 := by
  fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                        | obtain ⟨_, h⟩ := hi; cases h

private theorem ypair : WritePair program true 1 6 1 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem final_x {E : Execution program D.world}
    (h₁ : E.landing false 7 < E.landing false 5) (h₂ : E.landing false 0 < E.landing false 5) :
    E.Final false 3 := by
  refine .inl ⟨5, rfl, E.lands _ _, fun j hj => (E.land_le _ _ _).2 ?_⟩
  rcases writes_x j hj with rfl | rfl | rfl
  exacts [h₁.le, h₂.le, le_rfl]

theorem finals {E : Execution program D.world} (ho : Orders E) :
    E.Final false 3 ∧ E.Final true 2 :=
  ⟨final_x (ho.1.trans ho.2.1) ho.2.1, ypair.final ho.2.2⟩

/-- The sites of A, y and x already witness the inequality. -/
theorem necessary {E : Execution program D.world} (g : E.Gap h) (r : E.Produces values)
    (ho : Orders E) :
    let A := E.line 0
    let x := E.regLine false
    let y := E.regLine true
    D A y + D y x + D x A + 4*h < D y A + D x y + D A x := by
  let A := E.line 0
  let B := E.line 1
  let C := E.line 2
  let x := E.regLine false
  let y := E.regLine true
  have h₁ := (E.known_iff _ _ _).1
    (ypair.hit_first (i := (4 : Fin 8)) (r 4 true rfl) (by decide) (by unfold Program.Before; decide))
  have h₂ := (E.known_iff _ _ _).1
    ((show E.Returns false 2 3 from r 2 false rfl).remote (w := (5 : Fin 8)) (by decide)
      (by intro i hi; fin_cases i <;> first | rfl | cases hi) (by unfold Program.Before; decide)).1
  have h₃ := lt_of_not_ge (mt (E.known_iff _ _ _).2
    (ypair.miss_second (i := (3 : Fin 8)) (r 3 true rfl) ho.2.2))
  change E.issue 1 + D A y + D y B ≤ E.issue 4 at h₁
  change E.issue 5 + D B x + D x A ≤ E.issue 2 at h₂
  change E.issue 3 < E.issue 6 + D C y + D y A at h₃
  have h₄ : E.issue 7 + D C x < E.issue 0 + D A x := ho.1
  change D A y + D y x + D x A + 4*h < D y A + D x y + D A x
  linarith [D.triangle y B x, D.triangle C x y, g 0 1 ⟨rfl, by decide⟩,
    g 4 5 ⟨rfl, by decide⟩, g 2 3 ⟨rfl, by decide⟩, g 6 7 ⟨rfl, by decide⟩]

/-- Keep open which of the first two writes to x arrives first. Both
orders can give the same three read values and both final values. -/
private theorem realize (D : Delays X) (A B C x y : X) (t : Fin 8 → ℝ)
    (ht : ∀ i j, program.Before i j → t i < t j)
    (by₁ : t 1 + D A y + D y B ≤ t 4)
    (ax : t 5 + D B x + D x A ≤ t 2)
    (ay : t 3 < t 6 + D C y + D y A)
    (by₂ : t 4 < t 6 + D C y + D y B)
    (hne : t 7 + D C x ≠ t 0 + D A x)
    (hx : t 7 + D C x < t 5 + D B x) :
    ∃ E : Execution program D.world, E.Produces values ∧ E.Final false 3 ∧ E.Final true 2 ∧
      (∀ i, E.issue i = t i) ∧ (Orders E ↔ t 7 + D C x < t 0 + D A x) := by
  let a : Fin 3 → X := ![A,B,C]
  let b : Bool → X := fun i => if i then y else x
  have ly : t 1 + D A y < t 6 + D C y := by linarith
  have lx : t 0 + D A x < t 5 + D B x := by
    linarith [D.triangle A y B, D.triangle A B x, ht 0 1 ⟨rfl, by decide⟩, ht 4 5 ⟨rfl, by decide⟩]
  let E := Execution.ofTimes (P := program) D a b t ht (by
    intro r
    cases r
    · intro i j hi hj h
      rcases writes_x i hi with rfl | rfl | rfl <;> rcases writes_x j hj with rfl | rfl | rfl
      exacts [False.elim (h rfl), hne, hx.ne, hne.symm, False.elim (h rfl), lx.ne,
        hx.ne', lx.ne', False.elim (h rfl)]
    · exact ypair.distinct (l := fun i => t i + D (a (program.thread i)) y) ly)
  refine ⟨E, ?_, final_x hx lx, ypair.final ly, fun _ => rfl, ⟨fun h => h.1, fun h => ⟨h, lx, ly⟩⟩⟩
  intro i r hi
  fin_cases i <;> cases hi
  · refine Execution.read_latest (w := (5 : Fin 8)) rfl ((E.known_iff false 5 2).2 ax) ?_
    intro j hj
    rcases writes_x j hj with rfl | rfl | rfl
    exacts [hx.le, lx.le, le_rfl]
  · exact ypair.read_first (.inl ⟨rfl, by decide⟩) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 ay.not_ge)
  · exact ypair.read_first (.inr ((E.known_iff _ _ _).2 by₁)) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 by₂.not_ge)

set_option maxHeartbeats 600000 in
/-- B stands at y and C at x. The available interval for the landing of
C's write to y is nonempty exactly when the triangle passes the test. -/
theorem timed_iff (D : Delays X) (hh : 0 ≤ h) :
    (∃ E : Execution program D.world, E.Gap h ∧ E.Produces values ∧ Orders E) ↔
    ∃ A y x, D A y + D y x + D x A + 4*h < D y A + D x y + D A x := by
  constructor
  · rintro ⟨E, g, hr, ho⟩
    exact ⟨E.line 0, E.regLine true, E.regLine false, necessary g hr ho⟩
  rintro ⟨A,y,x,hl⟩
  let T := D A y + D y x + D x A
  obtain ⟨k, hk, hk'⟩ := exists_between
    (show h < (D y A + D x y + D A x - T)/4 by unfold T; linarith)
  have k0 := hh.trans_lt hk
  obtain ⟨s, hs, hs'⟩ := exists_between
    (show T - D y A + 3*k < D A x + D x y - k by linarith)
  have hT : 0 ≤ T := by unfold T; linarith [D.round A x, D.triangle A y x]
  have hB : D A y + 3*k < s := by unfold T at hs; linarith [D.triangle y x A]
  let t : Fin 8 → ℝ := ![0,k,T+2*k,T+3*k,D A y+k,D A y+2*k,s-D x y,s-D x y+k]
  have g : ∀ i j, program.Before i j → t i + k ≤ t j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp [t]; linarith only [hT, k0]
  have lx : t 7 + D x x < t 0 + D A x := by dsimp [t]; linarith [D.self x]
  obtain ⟨E, hr, _, _, ht, ho⟩ := realize D A y x x y t
    (fun i j hij => by linarith only [g i j hij, k0])
    (by dsimp [t]; linarith [D.self y])
    (by dsimp [t,T]; linarith)
    (by dsimp [t]; linarith)
    (by dsimp [t]; linarith [D.self y])
    lx.ne (lx.trans (by dsimp [t]; linarith [D.triangle A y x]))
  refine ⟨E, ?_, hr, ho.mpr lx⟩
  intro i j hij
  rw [ht, ht]
  exact (add_le_add_right hk.le _).trans (g i j hij)

/-- The eight operations with complete orders and the nine operations with
reads alone work for exactly the same tables, even with a minimum local gap. -/
theorem nine_iff (D : Delays X) (hh : 0 ≤ h) :
    (∃ E : Execution program D.world, E.Gap h ∧ E.Produces values ∧ Orders E) ↔
    ∃ E : Execution Loop.program D.world, E.Gap h ∧ E.Produces Loop.values :=
  (timed_iff D hh).trans (Loop.timed_iff D hh).symm

theorem unequal_loop_iff (D : Delays X) :
    (∃ E : Execution program D.world, E.Produces values ∧ Orders E) ↔
    ∃ p rs, D.imbalance p p rs ≠ 0 := by
  rw [← Loop.unequal_loop_iff]
  constructor
  · rintro ⟨E,hr,ho⟩
    obtain ⟨F,_,hf⟩ := (nine_iff D le_rfl).1 ⟨E,E.gap_zero,hr,ho⟩
    exact ⟨F,hf⟩
  · rintro ⟨F,hf⟩
    obtain ⟨E,_,hr,ho⟩ := (nine_iff D le_rfl).2 ⟨F,F.gap_zero,hf⟩
    exact ⟨E,hr,ho⟩

/-- The line admits all three reads with these same final values.
There x receives 2 before 1, and 3 last. -/
theorem line_finals :
    ∃ E : Execution program (Delays.metric ℝ).world,
      E.Produces values ∧ E.Final false 3 ∧ E.Final true 2 ∧ ¬ Orders E := by
  let t : Fin 8 → ℝ := ![0,1,11,12,5,6,5,6]
  have ht : ∀ i j, program.Before i j → t i < t j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide) | norm_num [t]
  obtain ⟨E,hr,hx,hy,_,ho⟩ := realize (Delays.metric ℝ) 0 4 0 0 4 t ht
    (by norm_num [t, Delays.metric, Real.dist_eq])
    (by norm_num [t, Delays.metric, Real.dist_eq])
    (by norm_num [t, Delays.metric, Real.dist_eq])
    (by norm_num [t, Delays.metric, Real.dist_eq])
    (by norm_num [t, Delays.metric, Real.dist_eq])
    (by norm_num [t, Delays.metric, Real.dist_eq])
  exact ⟨E,hr,hx,hy,mt ho.mp (by norm_num [t, Delays.metric, Real.dist_eq])⟩

theorem line_impossible :
    ¬ ∃ E : Execution program (Delays.metric ℝ).world, E.Produces values ∧ Orders E := by
  rw [unequal_loop_iff, ← Loop.unequal_loop_iff, Loop.possible_iff, not_not]
  exact ⟨fun _ => 0, fun p q => by simp [Delays.metric, dist_comm]⟩

end PhysicalMemory.LoopOrders
