module

public import PhysicalMemory.FourPoint

/-!
# Comparing two distances with ten operations

The test from `notes/PLACES.md`. Three thread sites are given, possibly
coincident. The four cells may be placed anywhere. Only reads count.
In a directed table the test compares the two round trips, even with a
prescribed minimum time between operations on the same thread.
-/

@[expose] public section

namespace PhysicalMemory.CompareDistances

open Action

/-- Thread A sends a signal to B by x and receives the answer by y.
The two reads of w and z enforce opposite landing orders between A and C.
The cells x, y, z and w have indices 0, 1, 2 and 3. On the last two cells the lower tag n is 1 in the
notes and 0 on the slides. -/
abbrev program (n : ℕ) := Program.numbered (![0,0,0,0,0,1,1,2,2,2] : Fin 10 → Fin 3)
  (![write 2 (n+1), write 0 1, read 1, write 3 n, read 3,
    read 0, write 1 1, write 3 (n+1), write 2 n, read 2] : Fin 10 → Action (Fin 4))

def values (n : ℕ) : Fin 10 → ℕ := ![0,0,1,0,n+1,1,0,0,0,n+1]

variable {n : ℕ}

private theorem writes_x (i : Fin 10) (hi : (program n).IsWrite i 0) : i = 1 := by
  fin_cases i <;> first | rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem writes_y (i : Fin 10) (hi : (program n).IsWrite i 1) : i = 6 := by
  fin_cases i <;> first | rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem zpair : WritePair (program n) 2 8 0 n (n+1) := by
  refine ⟨rfl, rfl, ?_, Nat.ne_of_lt (Nat.lt_succ_self n)⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem wpair : WritePair (program n) 3 3 7 n (n+1) := by
  refine ⟨rfl, rfl, ?_, Nat.ne_of_lt (Nat.lt_succ_self n)⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

variable {X : Type} [Nonempty X] {D : Delays X} {h : ℝ}

/-- The separation rule for landings makes the read-implied order strict. -/
private theorem earlier {E : Execution (program n) D.world} {r : Fin 4} {u w : Fin 10}
    (hu : (program n).IsWrite u r) (hw : (program n).IsWrite w r) (hne : u ≠ w)
    (hl : E.landing r u ≤ E.landing r w) : E.landing r u < E.landing r w := by
  refine lt_of_le_of_ne hl fun he => E.land_ne _ _ _ hu hw hne ⟨E.landing r u, trivial⟩ rfl ?_
  exact congrArg (fun t : ℝ => ((⟨t, trivial⟩ : (Set.univ : Set ℝ)) : WithTop (Set.univ : Set ℝ))) he.symm

private theorem necessary {E : Execution (program n) D.world} (g : E.Gap h) (r : E.Produces (values n)) :
    let A := E.line 0
    let B := E.line 1
    let C := E.line 2
    D A B + D B A + 4*h < D A C + D C A := by
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  let x : X := E.regLine 0
  let y : X := E.regLine 1
  let z : X := E.regLine 2
  let w : X := E.regLine 3
  have hx := ((show E.Returns 0 5 1 from r 5 0 rfl).remote (w := (1 : Fin 10)) (by decide)
    (fun i hi => writes_x i ⟨_, hi⟩) (by simp [Program.Before, program, Program.numbered])).1
  have hy := ((show E.Returns 1 2 1 from r 2 1 rfl).remote (w := (6 : Fin 10)) (by decide)
    (fun i hi => writes_y i ⟨_, hi⟩) (by simp [Program.Before, program, Program.numbered])).1
  have hz := ((show E.Returns 2 9 (n+1) from r 9 2 rfl).remote (w := (0 : Fin 10)) (Nat.succ_ne_zero n)
    (by intro i hi; fin_cases i <;> first | rfl | cases hi) (by simp [Program.Before, program, Program.numbered])).2
      8 ⟨n, rfl⟩ ⟨rfl, show (8 : Fin 10) < 9 by decide⟩
  have hw := ((show E.Returns 3 4 (n+1) from r 4 3 rfl).remote (w := (7 : Fin 10)) (Nat.succ_ne_zero n)
    (by intro i hi; fin_cases i <;> first | rfl | cases hi) (by simp [Program.Before, program, Program.numbered])).2
      3 ⟨n, rfl⟩ ⟨rfl, show (3 : Fin 10) < 4 by decide⟩
  have hw' := earlier (E := E) (u := 3) (w := 7) (r := 3) ⟨n, rfl⟩ ⟨n+1, rfl⟩ (by decide) hw
  rw [E.known_iff] at hx hy
  change E.issue 1 + D A x + D x B ≤ E.issue 5 at hx
  change E.issue 6 + D B y + D y A ≤ E.issue 2 at hy
  change E.issue 8 + D C z ≤ E.issue 0 + D A z at hz
  change E.issue 3 + D A w < E.issue 7 + D C w at hw'
  have lower : E.issue 0 + D A B + D B A + 3*h ≤ E.issue 3 := by
    linarith only [hx, hy, D.triangle A x B, D.triangle B y A, g 0 1 ⟨rfl, show (0 : Fin 10) < 1 by decide⟩,
      g 5 6 ⟨rfl, show (5 : Fin 10) < 6 by decide⟩, g 2 3 ⟨rfl, show (2 : Fin 10) < 3 by decide⟩]
  change D A B + D B A + 4*h < D A C + D C A
  linarith only [lower, hz, hw', D.triangle A C z, D.triangle C A w, g 7 8 ⟨rfl, show (7 : Fin 10) < 8 by decide⟩]

set_option maxHeartbeats 1000000 in
/-- The round trip by B must beat the round trip by C by more than
four local gaps. In the converse, put x, y and w at A and z at C. -/
theorem timed_iff (n : ℕ) (D : Delays X) (A B C : X) (hh : 0 ≤ h) :
    (∃ E : Execution (program n) D.world, E.line = ![A,B,C] ∧ E.Gap h ∧ E.Produces (values n)) ↔
    D A B + D B A + 4*h < D A C + D C A := by
  constructor
  · rintro ⟨E, ha, g, hr⟩
    have h' := necessary g hr
    rw [ha] at h'
    exact h'
  intro hd
  let R := D A B + D B A
  have hR : 0 ≤ R := D.round A B
  obtain ⟨k, hk, hk'⟩ := exists_between (show h < (D A C + D C A - R)/4 by unfold R; linarith)
  have k0 := hh.trans_lt hk
  -- C's first write must beat two deadlines in opposite directions.
  obtain ⟨s, hs, hs'⟩ := exists_between (show R + 3*k - D C A < D A C - k by linarith)
  let a : Fin 3 → X := ![A,B,C]
  let b : Fin 4 → X := ![A,A,C,A]
  let t : Fin 10 → ℝ := ![0,k,R+2*k,R+3*k,s+D C A+k, k+D A B,2*k+D A B, s,s+k,D A C+k]
  have g : ∀ i j, (program n).Before i j → t i + k ≤ t j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp +decide [Program.Before, program, Program.numbered] at hij <;>
      dsimp [t] <;> linarith only [hR, k0, hs, hs']
  have lz : s+k + D C C < 0 + D A C := by linarith [D.self C]
  have lw : R+3*k + D A A < s + D C A := by linarith [D.self A]
  let E := Execution.ofTimes (P := program n) D a b t
    (fun i j hij => by linarith only [g i j hij, k0]) (by
      intro r
      fin_cases r
      · exact fun i j hi hj hne => False.elim (hne ((writes_x i hi).trans (writes_x j hj).symm))
      · exact fun i j hi hj hne => False.elim (hne ((writes_y i hi).trans (writes_y j hj).symm))
      · exact (zpair (n := n)).distinct (l := fun i => t i + D (a ((program n).thread i)) C) lz
      · exact (wpair (n := n)).distinct (l := fun i => t i + D (a ((program n).thread i)) A) lw)
  refine ⟨E, rfl, fun i j hij => (add_le_add_right hk.le _).trans (g i j hij), ?_⟩
  intro i r hi
  fin_cases i <;> cases hi
  · refine Execution.returns_of_unique (w := (6 : Fin 10)) rfl writes_y ((E.known_iff 1 6 2).2 ?_)
    change 2*k + D A B + D B A + D A A ≤ R+2*k
    unfold R; linarith [D.self A]
  · refine (wpair (n := n)).read_second lw ((E.known_iff 3 7 4).2 ?_)
    change s + D C A + D A A ≤ s+D C A+k
    linarith [D.self A]
  · refine Execution.returns_of_unique (w := (1 : Fin 10)) rfl writes_x ((E.known_iff 0 1 5).2 ?_)
    change k + D A A + D A B ≤ k + D A B
    linarith [D.self A]
  · refine (zpair (n := n)).read_second lz ((E.known_iff 2 0 9).2 ?_)
    change 0 + D A C + D C C ≤ D A C+k
    linarith [D.self C]

/-- The three threads are fixed. The positions of all four registers are free. -/
def Fits (n : ℕ) [MetricSpace X] (A B C : X) : Prop :=
  ∃ E : Execution (program n) (World.rest X), E.line = ![A,B,C] ∧ E.Produces (values n)

/-- The ten operations compare two distances by their four read values alone. -/
theorem possible_iff (n : ℕ) [MetricSpace X] (A B C : X) : Fits n A B C ↔ dist A B < dist A C := by
  have h := timed_iff n (Delays.metric X) A B C le_rfl
  change _ ↔ dist A B + dist B A + 4*0 < dist A C + dist C A at h
  rw [dist_comm B A, dist_comm C A] at h
  constructor
  · rintro ⟨E, ha, hr⟩
    have g : E.Gap 0 := E.gap_zero
    linarith [h.1 ⟨E, ha, g, hr⟩]
  · intro hd
    obtain ⟨E, ha, _, hr⟩ := h.2 (by linarith)
    exact ⟨E, ha, hr⟩

end PhysicalMemory.CompareDistances
