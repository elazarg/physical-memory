module

public import PhysicalMemory.Delays

/-!
# Eight operations that detect turning

The test in `notes/MOTION.md`. The four sites are fixed. Two separate
comparisons of two-leg signal times characterize the possible read values.
-/

@[expose] public section

namespace PhysicalMemory.Turning

open Action

/-- A reads y, writes y, reads x, writes x. B writes x and y, then reads x and y.
The two threads and the two registers use `false` for A and x, `true` for B and y. -/
abbrev program := Program.numbered ![false, false, false, false, true, true, true, true]
  ![read true, write true 1, read false, write false 1,
    write false 2, write true 2, read false, read true]

def values : Fin 8 → ℕ := ![2, 0, 0, 0, 0, 0, 1, 2]

private theorem xpair : WritePair program false 4 3 2 1 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem ypair : WritePair program true 5 1 2 1 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

variable {X : Type} [Nonempty X] {D : Delays X} {h : ℝ}

/-- The two hits force both of B's writes to land first. -/
private theorem orders {E : Execution program D.world} (hr : E.Produces values) :
    E.landing false 4 < E.landing false 3 ∧ E.landing true 5 < E.landing true 1 := by
  have hy := ypair.hit_first (i := (0 : Fin 8)) (hr 0 true rfl) (by decide) (by unfold Program.Before; decide)
  have hy' := E.prior_lands (u := 1) hy ⟨rfl, by decide⟩
  refine ⟨?_, hy'⟩
  have hy0 := (E.known_iff _ _ _).1 hy
  have hA : E.issue 0 < E.issue 3 := E.time_lt 0 3 ⟨rfl, by decide⟩
  have hB : E.issue 4 < E.issue 5 := E.time_lt 4 5 ⟨rfl, by decide⟩
  let A := E.line false
  let B := E.line true
  let x := E.regLine false
  let y := E.regLine true
  change E.issue 5 + D B y + D y A ≤ E.issue 0 at hy0
  change E.issue 4 + D B x < E.issue 3 + D A x
  linarith [D.triangle B y A, D.triangle B A x]

theorem finals {E : Execution program D.world} (hr : E.Produces values) :
    E.Final false 1 ∧ E.Final true 1 :=
  ⟨xpair.final (orders hr).1, ypair.final (orders hr).2⟩

def Fits (D : Delays X) (A B x y : X) (h : ℝ) : Prop :=
  ∃ E : Execution program D.world, E.line = (fun i => if i then B else A) ∧
    E.regLine = (fun i => if i then y else x) ∧ E.Gap h ∧ E.Produces values

private theorem necessary {A B x y : X} (hf : Fits D A B x y h) :
    3*h < D B x + D x A - (D B y + D y A) ∧
    3*h < D A y + D y B - (D A x + D x B) := by
  obtain ⟨E, ha, hb, g, r⟩ := hf
  have h₁ := (E.known_iff _ _ _).1
    (ypair.hit_first (i := (0 : Fin 8)) (r 0 true rfl) (by decide) (by unfold Program.Before; decide))
  have h₂ := (E.known_iff _ _ _).1
    (xpair.hit_second (i := (6 : Fin 8)) (r 6 false rfl) (by decide) (by unfold Program.Before; decide))
  have h₃ := lt_of_not_ge (mt (E.known_iff _ _ _).2
    (xpair.miss_zero (i := (2 : Fin 8)) (r 2 false rfl) (by decide) (by decide)).1)
  have h₄ := lt_of_not_ge (mt (E.known_iff _ _ _).2
    (ypair.miss_second (i := (7 : Fin 8)) (r 7 true rfl) (orders r).2))
  unfold Execution.landing at h₁ h₂ h₃ h₄
  rw [ha, hb] at h₁ h₂ h₃ h₄
  change E.issue 5 + D B y + D y A ≤ E.issue 0 at h₁
  change E.issue 3 + D A x + D x B ≤ E.issue 6 at h₂
  change E.issue 2 < E.issue 4 + D B x + D x A at h₃
  change E.issue 7 < E.issue 1 + D A y + D y B at h₄
  constructor
  · linarith only [h₁, h₃, g 0 1 ⟨rfl, by decide⟩, g 1 2 ⟨rfl, by decide⟩, g 4 5 ⟨rfl, by decide⟩]
  · linarith only [h₂, h₄, g 1 2 ⟨rfl, by decide⟩, g 2 3 ⟨rfl, by decide⟩, g 6 7 ⟨rfl, by decide⟩]

set_option maxHeartbeats 1000000 in
/-- Exact tolerance at the specified positions. Zero asks only for strict program order.
The construction allows reads at the very instant a signal arrives. -/
theorem fits_iff (D : Delays X) (A B x y : X) (hh : 0 ≤ h) :
    Fits D A B x y h ↔
      3*h < D B x + D x A - (D B y + D y A) ∧
      3*h < D A y + D y B - (D A x + D x B) := by
  refine ⟨necessary, ?_⟩
  rintro ⟨hx, hy⟩
  obtain ⟨k, hk, hk'⟩ := exists_between (lt_min
    (show h < (D B x + D x A - (D B y + D y A))/3 by linarith)
    (show h < (D A y + D y B - (D A x + D x B))/3 by linarith))
  obtain ⟨kx, ky⟩ := lt_min_iff.mp hk'
  have k0 := hh.trans_lt hk
  let a : Bool → X := fun i => if i then B else A
  let b : Bool → X := fun i => if i then y else x
  let α := D A x + D x B
  let β := D B y + D y A
  let t : Fin 8 → ℝ := ![β+k, β+2*k, β+3*k, β+4*k, 0, k, β+4*k+α, β+4*k+α+k]
  have cycle : 0 ≤ β + α := by
    unfold α β
    linarith [D.triangle B y A, D.triangle A x B, D.round A B]
  have g : ∀ i j, program.Before i j → t i + k ≤ t j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp [t]; linarith only [cycle, k0]
  have lx : (0:ℝ) + D B x < β+4*k + D A x := by
    unfold β
    linarith [D.triangle B y A, D.triangle B A x]
  have ly : k + D B y < β+2*k + D A y := by
    unfold β
    linarith [D.round y A]
  let E := Execution.ofTimes (P := program) D a b t
    (fun i j hij => by linarith only [g i j hij, k0]) (by
      intro r
      cases r
      · exact xpair.distinct (l := fun i => t i + D (a (program.thread i)) x) lx
      · exact ypair.distinct (l := fun i => t i + D (a (program.thread i)) y) ly)
  refine ⟨E, rfl, rfl, fun i j hij => (add_le_add_right hk.le _).trans (g i j hij), ?_⟩
  intro i r hi
  fin_cases i <;> cases hi
  · refine ypair.read_first (.inr ((E.known_iff _ _ _).2 ?_)) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 (not_le.mpr ?_))
    · change k + D B y + D y A ≤ β+k
      unfold β
      linarith
    · change β+k < β+2*k + D A y + D y A
      linarith [D.round A y]
  · refine xpair.read_zero (by unfold Program.Before; decide) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 (not_le.mpr ?_)) (mt (E.known_iff _ _ _).1 (not_le.mpr ?_))
    · change β+3*k < 0 + D B x + D x A
      unfold β
      linarith
    · change β+3*k < β+4*k + D A x + D x A
      linarith [D.round A x]
  · refine xpair.read_second lx ((E.known_iff _ _ _).2 ?_)
    change β+4*k + D A x + D x B ≤ β+4*k+α
    unfold α
    linarith
  · refine ypair.read_first (.inl ⟨rfl, by decide⟩) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 (not_le.mpr ?_))
    change β+4*k+α+k < β+2*k + D A y + D y B
    unfold α
    linarith

/-- Even with free placement, symmetric delays rule out the outcome. -/
theorem impossible (sym : ∀ p q, D p q = D q p) : ¬ Possible D.world program values := by
  rintro ⟨E, hr⟩
  have hf : Fits D (E.line false) (E.line true) (E.regLine false) (E.regLine true) 0 :=
    ⟨E, funext (by rintro (_|_) <;> rfl), funext (by rintro (_|_) <;> rfl), E.gap_zero, hr⟩
  obtain ⟨hx, hy⟩ := necessary hf
  rw [sym (E.line true) (E.regLine false), sym (E.regLine false) (E.line false),
    sym (E.line true) (E.regLine true), sym (E.regLine true) (E.line false)] at hx
  linarith

end PhysicalMemory.Turning
