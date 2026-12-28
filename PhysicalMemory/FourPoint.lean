module

public import PhysicalMemory.NineWrites

/-!
# Twelve operations measure the four-point gap

The six reads in `notes/SPACES.md`. A waits more than h between its first
two reads. First solve for arbitrary fixed positions. Optimizing the positions
then reduces the two loop inequalities to a comparison of three pairing sums.
-/

@[expose] public section

namespace PhysicalMemory

namespace Execution

variable {X : Type} [Nonempty X] {D : Delays X} {P : Program}
  {E : Execution P D.world} {r : P.Reg} {v : ℕ} {w i : P.Op}

/-- Reading someone else's unique nonzero value rules out forwarding.
Every earlier write by the reader must already have landed by that write. -/
theorem Returns.remote (hr : E.Returns r i v) (hv : v ≠ 0)
    (hw : ∀ j, P.act j = .write r v → j = w) (hn : ¬ P.Before w i) :
    E.Known r w i ∧ ∀ u, P.IsWrite u r → P.Before u i → E.landing r u ≤ E.landing r w := by
  rcases hr with ⟨j, hj, hb, -⟩ | ⟨ho, ⟨j, hj, hk, hm⟩ | ⟨h0, -⟩⟩
  · exact False.elim (hn (hw j hj ▸ hb))
  · obtain rfl := hw j hj
    exact ⟨hk, fun u hu hb => (E.land_le _ _ _).1 (hm u hu (ho _ hu hb))⟩
  · exact False.elim (hv h0)

theorem read_latest (hw : P.act w = .write r v) (hk : E.Known r w i)
    (hm : ∀ u, P.IsWrite u r → E.landing r u ≤ E.landing r w) : E.Returns r i v :=
  .inr ⟨fun u hu _ => E.known_of_earlier (hm u hu) hk,
    .inl ⟨w, hw, hk, fun u hu _ => (E.land_le _ _ _).2 (hm u hu)⟩⟩

end Execution

namespace FourPoint

open Action

abbrev program := Program.numbered (![0,0,0,0,0,1,1,1,1,2,2,2] : Fin 12 → Fin 3)
  (![write 0 1, write 1 1, read 0, read 2, read 1,
    write 1 2, write 0 2, read 2, write 1 3, write 2 1, read 1, read 0] : Fin 12 → Action (Fin 3))

def values : Fin 12 → ℕ := ![0,0,2,0,2,0,0,1,0,0,3,0]

private theorem xpair : WritePair program 0 0 6 1 2 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro i hi
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | obtain ⟨_, h⟩ := hi; cases h

private theorem writes_y (i : Fin 12) (hi : program.IsWrite i 1) : i = 1 ∨ i = 5 ∨ i = 8 := by
  fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                        | obtain ⟨_, h⟩ := hi; cases h

private theorem writes_z (i : Fin 12) (hi : program.IsWrite i 2) : i = 9 := by
  fin_cases i <;> first | rfl | obtain ⟨_, h⟩ := hi; cases h

variable {X : Type} [MetricSpace X] [Nonempty X] {h : ℝ}

/-- At fixed positions, with the one specified wait between Rx and Rz. -/
def Fits (a b : Fin 3 → X) (h : ℝ) : Prop :=
  ∃ E : Execution program (Delays.metric X).world,
    E.line = a ∧ E.regLine = b ∧ E.issue 2 + h < E.issue 3 ∧ E.Produces values

def Conditions (a b : Fin 3 → X) (h : ℝ) : Prop :=
  dist (a 0) (b 0) + dist (a 1) (b 1) + dist (a 1) (b 2) + dist (a 2) (b 1) + h <
    dist (a 0) (b 2) + dist (a 2) (b 0) ∧
  dist (a 0) (b 1) + dist (a 1) (b 0) + dist (a 1) (b 2) + dist (a 2) (b 1) + h <
    dist (a 0) (b 2) + dist (a 2) (b 0)

private theorem necessary {a b : Fin 3 → X} (hf : Fits a b h) : Conditions a b h := by
  obtain ⟨E, rfl, rfl, wait, r⟩ := hf
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  let x : X := E.regLine 0
  let y : X := E.regLine 1
  let z : X := E.regLine 2
  obtain ⟨hx, ox⟩ := (show E.Returns 0 2 2 from r 2 0 rfl).remote (w := (6 : Fin 12)) (by decide)
    (by intro i hi; fin_cases i <;> first | rfl | cases hi) (by unfold Program.Before; decide)
  obtain ⟨_, oy⟩ := (show E.Returns 1 4 2 from r 4 1 rfl).remote (w := (5 : Fin 12)) (by decide)
    (by intro i hi; fin_cases i <;> first | rfl | cases hi) (by unfold Program.Before; decide)
  have lx := ox 0 ⟨1, rfl⟩ ⟨rfl, by decide⟩
  have ly := oy 1 ⟨1, rfl⟩ ⟨rfl, by decide⟩
  have hz := ((show E.Returns 2 7 1 from r 7 2 rfl).remote (w := (9 : Fin 12)) (by decide)
    (fun i hi => writes_z i ⟨_, hi⟩) (by unfold Program.Before; decide)).1
  have hy := ((show E.Returns 1 10 3 from r 10 1 rfl).remote (w := (8 : Fin 12)) (by decide)
    (by intro i hi; fin_cases i <;> first | rfl | cases hi) (by unfold Program.Before; decide)).1
  have nz : ¬ E.Known 2 9 3 := fun hk => by
    have hr : E.Returns 2 3 1 := Execution.returns_of_unique (w := (9 : Fin 12)) rfl writes_z hk
    exact zero_ne_one ((E.existsUnique_returns 2 3).unique (show E.Returns 2 3 0 from r 3 2 rfl) hr)
  have nx := (xpair.miss_zero (i := (11 : Fin 12)) (r 11 0 rfl) (by decide) (by decide)).1
  rw [E.known_iff] at hx hy hz nx nz
  change E.issue 0 + dist A x ≤ E.issue 6 + dist B x at lx
  change E.issue 1 + dist A y ≤ E.issue 5 + dist B y at ly
  change E.issue 6 + dist B x + dist x A ≤ E.issue 2 at hx
  change E.issue 8 + dist B y + dist y C ≤ E.issue 10 at hy
  change E.issue 9 + dist C z + dist z B ≤ E.issue 7 at hz
  change ¬ E.issue 0 + dist A x + dist x C ≤ E.issue 11 at nx
  change ¬ E.issue 9 + dist C z + dist z A ≤ E.issue 3 at nz
  rw [dist_comm x A] at hx
  rw [dist_comm y C] at hy
  rw [dist_comm z B] at hz
  rw [dist_comm x C] at nx
  rw [dist_comm z A] at nz
  have before (i j : Fin 12) (hb : program.Before i j) : E.issue i < E.issue j := E.time_lt i j hb
  have loop : E.issue 6 + dist B x + dist B y + dist B z + dist C y + h <
      E.issue 0 + dist C x + dist A z := by
    linarith only [wait, hx, hy, hz, nx, nz, before 7 8 ⟨rfl, by decide⟩, before 10 11 ⟨rfl, by decide⟩]
  change dist A x + dist B y + dist B z + dist C y + h < dist A z + dist C x ∧
    dist A y + dist B x + dist B z + dist C y + h < dist A z + dist C x
  constructor
  · linarith only [loop, lx]
  · linarith only [loop, ly, before 0 1 ⟨rfl, by decide⟩, before 5 6 ⟨rfl, by decide⟩]

/-- The issue times, the three landing orders and the six observations needed
for the construction. Symmetry lets us write every distance thread first. -/
private structure Schedule (a b : Fin 3 → X) (h : ℝ) where
  t : Fin 12 → ℝ
  before : ∀ i j, program.Before i j → t i < t j
  wait : t 2 + h < t 3
  x : t 0 + dist (a 0) (b 0) < t 6 + dist (a 1) (b 0)
  y : t 1 + dist (a 0) (b 1) < t 5 + dist (a 1) (b 1)
  hitX : t 6 + dist (a 1) (b 0) + dist (a 0) (b 0) ≤ t 2
  missZ : t 3 < t 9 + dist (a 2) (b 2) + dist (a 0) (b 2)
  hitY : t 5 + dist (a 1) (b 1) + dist (a 0) (b 1) ≤ t 4
  missY : t 4 < t 8 + dist (a 1) (b 1) + dist (a 0) (b 1)
  hitZ : t 9 + dist (a 2) (b 2) + dist (a 1) (b 2) ≤ t 7
  lastY : t 8 + dist (a 1) (b 1) + dist (a 2) (b 1) ≤ t 10
  missX : t 11 < t 0 + dist (a 0) (b 0) + dist (a 2) (b 0)

private theorem realize {a b : Fin 3 → X} (s : Schedule a b h) : Fits a b h := by
  have ly : s.t 5 + dist (a 1) (b 1) < s.t 8 + dist (a 1) (b 1) :=
    add_lt_add_left (s.before 5 8 ⟨rfl, by decide⟩) _
  let E := Execution.ofTimes (P := program) (Delays.metric X) a b s.t s.before (by
    intro r
    fin_cases r
    · exact xpair.distinct (l := fun i => s.t i + dist (a (program.thread i)) (b 0)) s.x
    · intro i j hi hj hne
      rcases writes_y i hi with rfl | rfl | rfl <;> rcases writes_y j hj with rfl | rfl | rfl
      exacts [False.elim (hne rfl), s.y.ne, (s.y.trans ly).ne, s.y.ne', False.elim (hne rfl),
        ly.ne, (s.y.trans ly).ne', ly.ne', False.elim (hne rfl)]
    · exact fun i j hi hj hne => False.elim (hne ((writes_z i hi).trans (writes_z j hj).symm)))
  have known (r : Fin 3) (w i : Fin 12) : E.Known r w i ↔
      s.t w + dist (a (program.thread w)) (b r) + dist (a (program.thread i)) (b r) ≤ s.t i := by
    rw [dist_comm (a (program.thread i))]
    exact E.known_iff _ _ _
  refine ⟨E, rfl, rfl, s.wait, ?_⟩
  intro i r hi
  fin_cases i <;> cases hi
  · exact xpair.read_second s.x ((known _ _ _).2 s.hitX)
  · have hn : ¬ E.Known 2 9 3 := mt (known _ _ _).1 s.missZ.not_ge
    refine .inr ⟨fun j hj hb => ?_, .inr ⟨rfl, fun j hj => ?_⟩⟩
    · obtain rfl := writes_z j hj
      exact False.elim ((by unfold Program.Before; decide : ¬ program.Before 9 3) hb)
    · obtain rfl := writes_z j hj
      exact hn
  · have hk : E.Known 1 5 4 := (known _ _ _).2 s.hitY
    have hn : ¬ E.Known 1 8 4 := mt (known _ _ _).1 s.missY.not_ge
    refine .inr ⟨fun j hj hb => ?_, .inl ⟨5, rfl, hk, fun j hj hjk => ?_⟩⟩
    · rcases writes_y j hj with rfl | rfl | rfl
      exacts [E.known_of_earlier s.y.le hk, hk, False.elim ((by unfold Program.Before; decide :
        ¬ program.Before 8 4) hb)]
    · rcases writes_y j hj with rfl | rfl | rfl
      exacts [(E.land_le _ _ _).2 s.y.le, le_rfl, False.elim (hn hjk)]
  · exact Execution.returns_of_unique (w := (9 : Fin 12)) rfl writes_z ((known 2 9 7).2 s.hitZ)
  · refine Execution.read_latest (w := (8 : Fin 12)) rfl ((known 1 8 10).2 s.lastY) ?_
    intro j hj
    rcases writes_y j hj with rfl | rfl | rfl
    exacts [(s.y.trans ly).le, ly.le, le_rfl]
  · have hn : ¬ E.Known 0 0 11 := mt (known _ _ _).1 s.missX.not_ge
    exact xpair.read_zero (by unfold Program.Before; decide) (by unfold Program.Before; decide) hn
      (fun hk => hn (E.known_of_earlier s.x.le hk))

set_option maxHeartbeats 1600000 in
/-- The triangle inequalities bound all three deadlines by the same slack.
Use one tenth of it as the step for spreading out simultaneous issues. -/
theorem fits_iff (a b : Fin 3 → X) (hh : 0 ≤ h) : Fits a b h ↔ Conditions a b h := by
  refine ⟨necessary, ?_⟩
  let A := a 0
  let B := a 1
  let C := a 2
  let x := b 0
  let y := b 1
  let z := b 2
  rintro ⟨h₁, h₂⟩
  change dist A x + dist B y + dist B z + dist C y + h < dist A z + dist C x at h₁
  change dist A y + dist B x + dist B z + dist C y + h < dist A z + dist C x at h₂
  let m := max (dist A x - dist B x) (dist A y - dist B y)
  let r := m + dist B x + dist A x
  let L := dist A x + dist C x - dist B y - dist C y
  let e := (L - (r+h-dist A z+dist B z))/10
  have mx : dist A x - dist B x ≤ m := le_max_left _ _
  have my : dist A y - dist B y ≤ m := le_max_right _ _
  have e0 : 0 < e := by
    unfold e L r m
    rcases max_choice (dist A x - dist B x) (dist A y - dist B y) with h | h <;> rw [h] <;> linarith
  let T := L - 2*e
  have bound : r+h-dist A z+8*e+dist B z = T := by unfold T e; ring
  have bx : dist A z ≤ dist A x + dist B x + dist B z := by
    linarith [dist_triangle A x B, dist_triangle A B z, dist_comm B x]
  have by' : dist A z ≤ dist A y + dist B y + dist B z := by
    linarith [dist_triangle A y B, dist_triangle A B z, dist_comm B y]
  have hm : m+4*e < T := by unfold r at bound; linarith
  let a₅ := max (r+h+5*e) (m+2*e+dist B y+dist A y)
  let b₃ := max (m+4*e) (r+h+5*e-dist A z+dist B z)
  let c₁ := r+h+5*e-dist A z-dist C z
  let c₂ := T+dist B y+dist C y
  have r0 : 0 ≤ r := by unfold r; linarith [dist_nonneg (x := A) (y := x)]
  have a₄₅ : r+h+4*e < a₅ := lt_max_of_lt_left (by linarith)
  have b₂₃ : m+3*e < b₃ := lt_max_of_lt_left (by linarith)
  have b₃₄ : b₃ < T := max_lt hm (by linarith)
  have c₁₂ : c₁ < c₂ := by
    unfold c₁ c₂
    linarith [dist_nonneg (x := B) (y := z), dist_nonneg (x := C) (y := z),
      dist_nonneg (x := B) (y := y), dist_nonneg (x := C) (y := y)]
  apply realize
  refine ⟨![0,e,r+3*e,r+h+4*e,a₅,m+2*e,m+3*e,b₃,T,c₁,c₂,c₂+e],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by unfold Program.Before; decide)
            | dsimp; linarith only [e0, hh, r0, a₄₅, b₂₃, b₃₄, c₁₂]
  · change r+3*e+h < r+h+4*e
    linarith
  · change 0 + dist A x < m+3*e + dist B x
    linarith
  · change e + dist A y < m+2*e + dist B y
    linarith
  · change m+3*e + dist B x + dist A x ≤ r+3*e
    unfold r
    linarith
  · change r+h+4*e < c₁ + dist C z + dist A z
    unfold c₁
    linarith
  · exact le_max_right _ _
  · change a₅ < T + dist B y + dist A y
    exact max_lt (by linarith) (by linarith)
  · change c₁ + dist C z + dist B z ≤ b₃
    unfold c₁
    exact le_max_of_le_right (by linarith)
  · exact le_rfl
  · change c₂+e < 0 + dist A x + dist C x
    unfold c₂ T L
    linarith

/-- Allow all six positions to vary. Both loops improve when y is moved
to C and z to B. This makes the inequalities precisely the four-point gap. -/
theorem timed_iff (hh : 0 ≤ h) :
    (∃ E : Execution program (Delays.metric X).world, E.issue 2 + h < E.issue 3 ∧ E.Produces values) ↔
    FourPointGap X h := by
  constructor
  · rintro ⟨E, wait, hr⟩
    let a : Fin 3 → X := E.line
    let b : Fin 3 → X := E.regLine
    obtain ⟨h₁, h₂⟩ := necessary (a := a) (b := b) ⟨E, rfl, rfl, wait, hr⟩
    have hz := dist_triangle (a 0) (a 1) (b 2)
    have hB : dist (a 1) (a 2) ≤ dist (a 1) (b 1) + dist (a 2) (b 1) := by
      rw [dist_comm (a 2) (b 1)]; exact dist_triangle _ _ _
    have hA : dist (a 0) (a 2) ≤ dist (a 0) (b 1) + dist (a 2) (b 1) := by
      rw [dist_comm (a 2) (b 1)]; exact dist_triangle _ _ _
    exact ⟨a 0, a 1, a 2, b 0, by linarith, by linarith⟩
  · rintro ⟨A, B, C, x, h₁, h₂⟩
    have hf : Fits ![A,B,C] ![x,C,B] h := by
      apply (fits_iff _ _ hh).2
      simp [Conditions]
      exact ⟨h₂, h₁⟩
    obtain ⟨E, _, _, wait, hr⟩ := hf
    exact ⟨E, wait, hr⟩

theorem possible_iff : Possible (World.rest X) program values ↔ FourPointGap X 0 := by
  rw [← timed_iff le_rfl]
  constructor
  · rintro ⟨E, hr⟩
    exact ⟨E, by rw [add_zero]; exact E.time_lt 2 3 ⟨rfl, by decide⟩, hr⟩
  · rintro ⟨E, _, hr⟩
    exact ⟨E, hr⟩

end FourPoint
end PhysicalMemory
