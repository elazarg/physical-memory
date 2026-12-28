module

public import PhysicalMemory.Delays

/-!
# Nine operations that detect every unequal loop

The read-only observation from `notes/LOOP.md`. All positions may be chosen.
The four-gap bound measures the difference between the two senses of a triangle.
-/

@[expose] public section

namespace PhysicalMemory

variable {X : Type} [Nonempty X] {D : Delays X} {h : ℝ}

/-- Forward time minus reverse time for a path through the listed intermediate sites. -/
noncomputable def Delays.imbalance (D : Delays X) (p q : X) : List X → ℝ
  | [] => D p q - D q p
  | r :: rs => D p r - D r p + D.imbalance r q rs

/-- Offsets of the local clocks make all delays symmetric. -/
def Delays.Symmetrizable (D : Delays X) : Prop :=
  ∃ o : X → ℝ, ∀ p q, D p q + o q - o p = D q p + o p - o q

/-- Only triangles are needed. Choose the offset relative to one reference site. -/
theorem Delays.symmetrizable_iff :
    D.Symmetrizable ↔ ∀ p q r, D p q + D q r + D r p = D p r + D r q + D q p := by
  constructor
  · rintro ⟨o, ho⟩ p q r
    linarith [ho p q, ho q r, ho r p]
  · intro ht
    obtain ⟨s⟩ := ‹Nonempty X›
    refine ⟨fun p => (D p s - D s p)/2, fun p q => ?_⟩
    linarith [ht p q s]

theorem Delays.balanced_iff :
    (∀ p rs, D.imbalance p p rs = 0) ↔ D.Symmetrizable := by
  constructor
  · intro hb
    apply Delays.symmetrizable_iff.2
    intro p q r
    have h := hb p [q, r]
    simp only [imbalance] at h
    linarith
  · rintro ⟨o, ho⟩ p rs
    have gen : ∀ q, D.imbalance q p rs = 2 * (o q - o p) := by
      induction rs with
      | nil => intro q; rw [imbalance]; linarith [ho q p]
      | cons r rs ih => intro q; rw [imbalance, ih]; linarith [ho q r]
    simp [gen p]

namespace Loop

open Action

abbrev program := Program.numbered (![0,0,0,0,1,1,1,2,2] : Fin 9 → Fin 3)
  ![write false 1, write true 1, read false, read true,
    read true, write false 2, write true 2, read true, read false]

def values : Fin 9 → ℕ := ![0,0,2,1,1,0,0,2,0]

private theorem xpair : WritePair program false 0 5 1 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem ypair : WritePair program true 1 6 1 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

theorem orders {E : Execution program D.world} (hr : E.Produces values) :
    E.landing false 0 < E.landing false 5 ∧ E.landing true 1 < E.landing true 6 := by
  have hy := ypair.hit_first (i := (4 : Fin 9)) (hr 4 true rfl) (by decide) (by unfold Program.Before; decide)
  refine ⟨?_, E.prior_lands hy ⟨rfl, by decide⟩⟩
  have hy0 := (E.known_iff _ _ _).1 hy
  have hA : E.issue 0 < E.issue 1 := E.time_lt 0 1 ⟨rfl, by decide⟩
  have hB : E.issue 4 < E.issue 5 := E.time_lt 4 5 ⟨rfl, by decide⟩
  let A := E.line 0
  let B := E.line 1
  let x := E.regLine false
  let y := E.regLine true
  change E.issue 1 + D A y + D y B ≤ E.issue 4 at hy0
  change E.issue 0 + D A x < E.issue 5 + D B x
  linarith [D.triangle A y B, D.triangle A B x]

theorem finals {E : Execution program D.world} (hr : E.Produces values) :
    E.Final false 2 ∧ E.Final true 2 :=
  ⟨xpair.final (orders hr).1, ypair.final (orders hr).2⟩

/-- Even before optimizing positions, the three sites A, y and x must pass this test. -/
theorem necessary {E : Execution program D.world} (g : E.Gap h) (r : E.Produces values) :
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
    (ypair.hit_first (i := (4 : Fin 9)) (r 4 true rfl) (by decide) (by unfold Program.Before; decide))
  have h₂ := (E.known_iff _ _ _).1
    (xpair.hit_second (i := (2 : Fin 9)) (r 2 false rfl) (by decide) (by unfold Program.Before; decide))
  have h₃ := lt_of_not_ge (mt (E.known_iff _ _ _).2
    (ypair.miss_second (i := (3 : Fin 9)) (r 3 true rfl) (orders r).2))
  have h₄ := (E.known_iff _ _ _).1
    (ypair.hit_second (i := (7 : Fin 9)) (r 7 true rfl) (by decide) (by unfold Program.Before; decide))
  have h₅ := lt_of_not_ge (mt (E.known_iff _ _ _).2
    (xpair.miss_zero (i := (8 : Fin 9)) (r 8 false rfl) (by decide) (by decide)).1)
  change E.issue 1 + D A y + D y B ≤ E.issue 4 at h₁
  change E.issue 5 + D B x + D x A ≤ E.issue 2 at h₂
  change E.issue 3 < E.issue 6 + D B y + D y A at h₃
  change E.issue 6 + D B y + D y C ≤ E.issue 7 at h₄
  change E.issue 8 < E.issue 0 + D A x + D x C at h₅
  change D A y + D y x + D x A + 4*h < D y A + D x y + D A x
  linarith [D.triangle y B x, D.triangle x y C, g 0 1 ⟨rfl, by decide⟩,
    g 4 5 ⟨rfl, by decide⟩, g 2 3 ⟨rfl, by decide⟩, g 7 8 ⟨rfl, by decide⟩]

set_option maxHeartbeats 1000000 in
/-- Place both B and C at y. Use a slightly larger gap k to cover h = 0
as well. The last issue on B falls strictly between two deadlines. -/
theorem timed_iff (D : Delays X) (hh : 0 ≤ h) :
    (∃ E : Execution program D.world, E.Gap h ∧ E.Produces values) ↔
    ∃ A y x, D A y + D y x + D x A + 4*h < D y A + D x y + D A x := by
  constructor
  · rintro ⟨E, g, hr⟩
    exact ⟨E.line 0, E.regLine true, E.regLine false, necessary g hr⟩
  rintro ⟨A, y, x, hl⟩
  let T := D A y + D y x + D x A
  obtain ⟨k, hk, hk'⟩ := exists_between
    (show h < (D y A + D x y + D A x - T)/4 by unfold T; linarith)
  have k0 := hh.trans_lt hk
  obtain ⟨s, hs, hs'⟩ := exists_between
    (show T - D y A + 3*k < D A x + D x y - k by linarith)
  have hT : 0 ≤ T := by unfold T; linarith [D.round A x, D.triangle A y x]
  have hB : D A y + 3*k < s := by unfold T at hs; linarith [D.triangle y x A]
  let a : Fin 3 → X := ![A,y,y]
  let b : Bool → X := fun i => if i then y else x
  let t : Fin 9 → ℝ := ![0,k,T+2*k,T+3*k,D A y+k,D A y+2*k,s,s,s+k]
  have g : ∀ i j, program.Before i j → t i + k ≤ t j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp [t]; linarith only [hT, k0, hB]
  have lx : (0:ℝ) + D A x < D A y+2*k + D y x := by linarith [D.triangle A y x]
  have ly : k + D A y < s + D y y := by linarith [D.self y]
  let E := Execution.ofTimes (P := program) D a b t
    (fun i j hij => by linarith only [g i j hij, k0]) (by
      intro r
      cases r
      · exact xpair.distinct (l := fun i => t i + D (a (program.thread i)) x) lx
      · exact ypair.distinct (l := fun i => t i + D (a (program.thread i)) y) ly)
  refine ⟨E, fun i j hij => (add_le_add_right hk.le _).trans (g i j hij), ?_⟩
  intro i r hi
  fin_cases i <;> cases hi
  · refine xpair.read_second lx ((E.known_iff _ _ _).2 ?_)
    change D A y+2*k + D y x + D x A ≤ T+2*k
    unfold T
    linarith
  · refine ypair.read_first (.inl ⟨rfl, by decide⟩) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 (not_le.mpr ?_))
    change T+3*k < s + D y y + D y A
    linarith [D.self y]
  · refine ypair.read_first (.inr ((E.known_iff _ _ _).2 ?_)) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 (not_le.mpr ?_))
    · change k + D A y + D y y ≤ D A y+k
      linarith [D.self y]
    · change D A y+k < s + D y y + D y y
      linarith [D.self y]
  · refine ypair.read_second ly ((E.known_iff _ _ _).2 ?_)
    change s + D y y + D y y ≤ s
    linarith [D.self y]
  · refine xpair.read_zero (by unfold Program.Before; decide) (by unfold Program.Before; decide)
      (mt (E.known_iff _ _ _).1 (not_le.mpr ?_)) (mt (E.known_iff _ _ _).1 (not_le.mpr ?_))
    · change s+k < 0 + D A x + D x y
      linarith
    · change s+k < D A y+2*k + D y x + D x y
      linarith

/-- With no prescribed waiting time, this single test detects exactly
the failure of clock offsets to make all delays symmetric. -/
theorem possible_iff (D : Delays X) : Possible D.world program values ↔ ¬ D.Symmetrizable := by
  rw [Delays.symmetrizable_iff]
  constructor
  · rintro ⟨E, hr⟩ hs
    have h := necessary E.gap_zero hr
    linarith [hs (E.line 0) (E.regLine true) (E.regLine false)]
  · intro hn
    push Not at hn
    obtain ⟨p, q, r, h⟩ := hn
    have ex : ∃ A y x, D A y + D y x + D x A + 4*0 < D y A + D x y + D A x := by
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨p, q, r, by linarith⟩
      · exact ⟨p, r, q, by linarith⟩
    obtain ⟨E, _, hr⟩ := (timed_iff D le_rfl).2 ex
    exact ⟨E, hr⟩

theorem unequal_loop_iff (D : Delays X) :
    Possible D.world program values ↔ ∃ p rs, D.imbalance p p rs ≠ 0 := by
  rw [possible_iff, ← Delays.balanced_iff]
  simp

end Loop
end PhysicalMemory
