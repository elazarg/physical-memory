module

public import PhysicalMemory.FourPoint

/-!
# Nine operations for a strict triangle

The second nine-operation test of `notes/SPACES.md`. All positions are
free and at rest. The nine observe reads and both final values. Appending
a read to A and B replaces both final observations by read values alone.
-/

@[expose] public section

namespace PhysicalMemory.TriangleTest

open Action

/-- The first nine operations are A's four, B's three and C's two.
Registers x and y are false and true. Take n = 0 for the basic program
or n = 2 to append a read of y to A and a read of x to B. -/
abbrev program (n : ℕ) : Program where
  Thread := Fin 3
  Reg := Bool
  Op := Fin 9 ⊕ₗ Fin n
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread i := Sum.elim ![0,0,0,0,1,1,1,2,2] (fun j => if j.val = 0 then 0 else 1) (ofLex i)
  act i := Sum.elim ![read false, write false 3, read true, write true 2,
    read true, write true 3, write false 2, write true 1, write false 1]
    (fun j => read (decide (j.val = 0))) (ofLex i)

def values (n : ℕ) (i : (program n).Op) : ℕ :=
  Sum.elim ![1,0,0,0,1,0,0,0,0] (fun _ => 3) (ofLex i)

theorem card (n : ℕ) : Nat.card (program n).Op = 9 + n := by
  change Nat.card (Fin 9 ⊕ Fin n) = _
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]

def StrictTriangle (X : Type) [MetricSpace X] : Prop :=
  ∃ A x y : X, dist x y < dist A x + dist A y ∧ dist A y < dist A x + dist x y ∧
    dist A x < dist A y + dist x y

variable {n : ℕ}

private abbrev op (n : ℕ) (i : Fin 9) : (program n).Op := toLex (.inl i)
private abbrev extra (j : Fin n) : (program n).Op := toLex (.inr j)

private theorem writes_x (i : (program n).Op) (hi : (program n).IsWrite i false) :
    i = op n 8 ∨ i = op n 6 ∨ i = op n 1 := by
  obtain ⟨i|j, rfl⟩ := toLex.surjective i
  · fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                          | obtain ⟨_, h⟩ := hi; cases h
  · obtain ⟨_, h⟩ := hi; cases h

private theorem writes_y (i : (program n).Op) (hi : (program n).IsWrite i true) :
    i = op n 7 ∨ i = op n 3 ∨ i = op n 5 := by
  obtain ⟨i|j, rfl⟩ := toLex.surjective i
  · fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
                          | obtain ⟨_, h⟩ := hi; cases h
  · obtain ⟨_, h⟩ := hi; cases h

variable {X : Type} [MetricSpace X] [Nonempty X]
  {E : Execution (program n) (Delays.metric X).world}

private theorem miss (hr : E.Returns true (op n 2) 0) : ¬ E.Known true (op n 7) (op n 2) := by
  have nz : ∀ j, (program n).act j ≠ write true 0 := by
    intro j hj
    rcases writes_y j ⟨_, hj⟩ with rfl | rfl | rfl <;> cases hj
  rcases hr with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj, -⟩ | ⟨-, h⟩⟩
  exacts [False.elim (nz _ hj), False.elim (nz _ hj), h _ ⟨1,rfl⟩]

/-- The observations force the same two landing comparisons in both
versions. Together with the three original reads these give three loops. -/
private theorem necessary (r : E.Produces (values n))
    (ox : E.landing false (op n 6) ≤ E.landing false (op n 1))
    (oy : E.landing true (op n 3) ≤ E.landing true (op n 5)) : StrictTriangle X := by
  let A : X := E.line 0
  let B : X := E.line 1
  let C : X := E.line 2
  let x : X := E.regLine false
  let y : X := E.regLine true
  let t (i : Fin 9) := E.issue (op n i)
  have g (i j : Fin 9) (h : (program n).thread (op n i) = (program n).thread (op n j))
      (hij : i < j) : t i < t j := E.time_lt _ _ ⟨h, Sum.Lex.inl_lt_inl_iff.mpr hij⟩
  have ax := ((show E.Returns false (op n 0) 1 from r _ false rfl).remote (w := op n 8)
    (by decide) (by
      intro i hi
      rcases writes_x i ⟨_, hi⟩ with h | rfl | rfl
      exacts [h, (by cases hi), (by cases hi)]) (fun h => by cases h.1)).1
  have by₁ := ((show E.Returns true (op n 4) 1 from r _ true rfl).remote (w := op n 7)
    (by decide) (by
      intro i hi
      rcases writes_y i ⟨_, hi⟩ with h | rfl | rfl
      exacts [h, (by cases hi), (by cases hi)]) (fun h => by cases h.1)).1
  have ay := miss (E := E) (r (op n 2) true rfl)
  rw [E.known_iff] at ax by₁ ay
  change t 8 + dist C x + dist x A ≤ t 0 at ax
  change t 7 + dist C y + dist y B ≤ t 4 at by₁
  change ¬ t 7 + dist C y + dist y A ≤ t 2 at ay
  change t 6 + dist B x ≤ t 1 + dist A x at ox
  change t 3 + dist A y ≤ t 5 + dist B y at oy
  rw [dist_comm x A] at ax
  rw [dist_comm y B] at by₁
  rw [dist_comm y A] at ay
  refine ⟨A, x, y, ?_, ?_, ?_⟩
  · linarith only [ox, ay, by₁, g 1 2 rfl (by decide), g 4 6 rfl (by decide),
      dist_triangle x B y, dist_comm x B]
  · linarith only [oy, ox, g 1 3 rfl (by decide), g 5 6 rfl (by decide), dist_triangle B x y]
  · linarith only [ax, ay, g 0 2 rfl (by decide), g 7 8 rfl (by decide), dist_triangle C x y]

private theorem nine_necessary {F : Execution (program 0) (Delays.metric X).world}
    (r : F.Produces (values 0)) (hx : F.Final false 3) (hy : F.Final true 3) : StrictTriangle X := by
  apply necessary r
  · obtain ⟨i, hi, _, hm⟩ := hx.resolve_right (fun h => (by decide : 3 ≠ 0) h.1)
    rcases writes_x i ⟨_, hi⟩ with rfl | rfl | rfl
    exacts [(by cases hi), (by cases hi), (F.land_le _ _ _).1 (hm (op 0 6) ⟨2,rfl⟩)]
  · obtain ⟨i, hi, _, hm⟩ := hy.resolve_right (fun h => (by decide : 3 ≠ 0) h.1)
    rcases writes_y i ⟨_, hi⟩ with rfl | rfl | rfl
    exacts [(by cases hi), (by cases hi), (F.land_le _ _ _).1 (hm (op 0 3) ⟨2,rfl⟩)]

private theorem eleven_necessary {F : Execution (program 2) (Delays.metric X).world}
    (r : F.Produces (values 2)) : StrictTriangle X := by
  apply necessary r
  · have h := (show F.Returns false (extra 1) 3 from r _ false rfl).remote (w := op 2 1)
      (by decide) (by
        intro i hi
        rcases writes_x i ⟨_,hi⟩ with rfl | rfl | h
        exacts [(by cases hi), (by cases hi), h]) (fun h => by cases h.1)
    exact h.2 _ ⟨2,rfl⟩ ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩
  · have h := (show F.Returns true (extra 0) 3 from r _ true rfl).remote (w := op 2 5)
      (by decide) (by
        intro i hi
        rcases writes_y i ⟨_,hi⟩ with rfl | rfl | h
        exacts [(by cases hi), (by cases hi), h]) (fun h => by cases h.1)
    exact h.2 _ ⟨2,rfl⟩ ⟨rfl, Sum.Lex.inl_lt_inr _ _⟩

private theorem distinct {α : Type} {u v w : α} {f : α → ℝ} {P : α → Prop}
    (only : ∀ i, P i → i = u ∨ i = v ∨ i = w) (hu : f u < f v) (hv : f v < f w)
    (i j : α) (hi : P i) (hj : P j) (hne : i ≠ j) : f i ≠ f j := by
  rcases only i hi with rfl | rfl | rfl <;> rcases only j hj with rfl | rfl | rfl
  exacts [False.elim (hne rfl), hu.ne, (hu.trans hv).ne, hu.ne', False.elim (hne rfl),
    hv.ne, (hu.trans hv).ne', hv.ne', False.elim (hne rfl)]

set_option maxHeartbeats 1200000 in
/-- Stand B and C at x. Write y once at time 0. B sees that write at
2·xy. A just misses it before S = xy + Ay. A's and B's remaining writes
are placed so that the landings are in numerical order on both cells. -/
private theorem sufficient (h : StrictTriangle X) (n : ℕ) :
    ∃ E : Execution (program n) (Delays.metric X).world,
      E.Produces (values n) ∧ E.Final false 3 ∧ E.Final true 3 := by
  obtain ⟨A,x,y,h₁,h₂,h₃⟩ := h
  let a := dist A x
  let b := dist A y
  let c := dist x y
  let S := b+c
  let U := max (2*c) (2*b)
  change c < a+b at h₁
  change b < a+c at h₂
  change a < b+c at h₃
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hU : U < S+a := by unfold S; exact max_lt (by linarith) (by linarith)
  have uc : 2*c ≤ U := le_max_left _ _
  have ub : 2*b ≤ U := le_max_right _ _
  obtain ⟨e, he, he'⟩ := exists_between (show 0 < min ((S-a)/4) ((S+a-U)/4) by
    unfold S at *; exact lt_min (by linarith) (by linarith))
  rw [lt_min_iff] at he'
  have su : S ≤ U := by unfold S; linarith
  have sp : 0 < S := by unfold S; linarith
  let p : Fin 3 → X := ![A,x,x]
  let q : Bool → X := fun r => if r then y else x
  let T := U+a+S+4*e
  let t₀ : Fin 9 → ℝ := ![S-3*e, S-2*e, S-e, S, 2*c, U+e, U+2*e, 0, e]
  let t (i : (program n).Op) : ℝ := Sum.elim t₀ (fun j => T + j.val) (ofLex i)
  have ht : ∀ i j, (program n).Before i j → t i < t j := by
    intro i j hij
    obtain ⟨i|i,rfl⟩ := toLex.surjective i <;> obtain ⟨j|j,rfl⟩ := toLex.surjective j
    · have hlt : i < j := Sum.Lex.inl_lt_inl_iff.mp hij.2
      have heq : (![0,0,0,0,1,1,1,2,2] : Fin 9 → Fin 3) i = ![0,0,0,0,1,1,1,2,2] j := hij.1
      change t₀ i < t₀ j
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hlt (by decide) | exact absurd heq (by decide)
              | dsimp [t₀]; linarith only [he,uc]
    · change t₀ i < T + j.val
      unfold T
      fin_cases i <;> dsimp [t₀] <;>
        linarith only [he,ha,sp,su,uc,Nat.cast_nonneg (α := ℝ) j.val]
    · exact False.elim ((Sum.Lex.inl_lt_inr j i).asymm hij.2)
    · have hlt : i < j := Sum.Lex.inr_lt_inr_iff.mp hij.2
      change T + i.val < T + j.val
      exact add_lt_add_right (Nat.cast_lt.mpr hlt) T
  have lx : e + dist x x < U+2*e + dist x x := by linarith
  have lx' : U+2*e + dist x x < S-2*e + a := by rw [dist_self]; linarith
  have ly : 0 + c < S + b := by unfold S; linarith
  have ly' : S + b < U+e + c := by unfold S; linarith
  let E := Execution.ofTimes (P := program n) (Delays.metric X) p q t ht (by
    intro r
    cases r
    · exact distinct (f := fun i => t i + dist (p ((program n).thread i)) x) writes_x lx lx'
    · exact distinct (f := fun i => t i + dist (p ((program n).thread i)) y) writes_y ly ly')
  have known (r : Bool) (w i : (program n).Op) : E.Known r w i ↔
      t w + dist (p ((program n).thread w)) (q r) + dist (p ((program n).thread i)) (q r) ≤ t i := by
    rw [dist_comm (p ((program n).thread i))]
    exact E.known_iff _ _ _
  have lastx : ∀ i, (program n).IsWrite i false → E.landing false i ≤ E.landing false (op n 1) := by
    intro i hi
    rcases writes_x i hi with rfl | rfl | rfl
    exacts [(lx.trans lx').le, lx'.le, le_rfl]
  have lasty : ∀ i, (program n).IsWrite i true → E.landing true i ≤ E.landing true (op n 5) := by
    intro i hi
    rcases writes_y i hi with rfl | rfl | rfl
    exacts [(ly.trans ly').le, ly'.le, le_rfl]
  refine ⟨E, ?_, .inl ⟨op n 1, rfl, E.lands _ _, fun i hi => (E.land_le _ _ _).2 (lastx i hi)⟩,
    .inl ⟨op n 5, rfl, E.lands _ _, fun i hi => (E.land_le _ _ _).2 (lasty i hi)⟩⟩
  intro i r hi
  obtain ⟨i|j,rfl⟩ := toLex.surjective i
  · fin_cases i <;> cases hi
    · have h₈ : E.Known false (op n 8) (op n 0) := by
        apply (known _ _ _).2
        change e + dist x x + a ≤ S-3*e
        rw [dist_self]; linarith
      have h₆ : ¬ E.Known false (op n 6) (op n 0) := by
        apply mt (known _ _ _).1
        change ¬ U+2*e + dist x x + a ≤ S-3*e
        rw [dist_self]; linarith
      refine .inr ⟨fun i _ h => ?_, .inl ⟨op n 8, rfl, h₈, fun i hi hk => ?_⟩⟩
      · obtain ⟨i|j,rfl⟩ := toLex.surjective i
        · exact False.elim (Fin.not_lt_zero _ (Sum.Lex.inl_lt_inl_iff.mp h.2))
        · exact False.elim ((Sum.Lex.inl_lt_inr _ _).asymm h.2)
      · rcases writes_x i hi with rfl | rfl | rfl
        exacts [le_rfl, False.elim (h₆ hk), False.elim (h₆ (E.known_of_earlier (w := op n 1) lx'.le hk))]
    · have h₇ : ¬ E.Known true (op n 7) (op n 2) := by
        apply mt (known _ _ _).1
        change ¬ 0 + c + b ≤ S-e
        unfold S; linarith
      refine .inr ⟨fun i hi h => ?_, .inr ⟨rfl, fun i hi => ?_⟩⟩
      · rcases writes_y i hi with rfl | rfl | rfl <;>
          exact absurd (Sum.Lex.inl_lt_inl_iff.mp h.2) (by decide)
      · rcases writes_y i hi with rfl | rfl | rfl
        exacts [h₇, fun h => h₇ (E.known_of_earlier (w := op n 3) ly.le h),
          fun h => h₇ (E.known_of_earlier (w := op n 5) (ly.trans ly').le h)]
    · have h₇ : E.Known true (op n 7) (op n 4) := by
        apply (known _ _ _).2
        change 0 + c + c ≤ 2*c
        linarith
      have h₃ : ¬ E.Known true (op n 3) (op n 4) := by
        apply mt (known _ _ _).1
        change ¬ S + b + c ≤ 2*c
        unfold S; linarith
      refine .inr ⟨fun i hi h => ?_, .inl ⟨op n 7, rfl, h₇, fun i hi hk => ?_⟩⟩
      · rcases writes_y i hi with rfl | rfl | rfl
        · exact h₇
        · cases h.1
        · exact False.elim ((by decide : ¬ (5:Fin 9) < 4) (Sum.Lex.inl_lt_inl_iff.mp h.2))
      · rcases writes_y i hi with rfl | rfl | rfl
        exacts [le_rfl, False.elim (h₃ hk), False.elim (h₃ (E.known_of_earlier (w := op n 5) ly'.le hk))]
  · change read (decide (j.val = 0)) = read r at hi
    obtain rfl := Action.read.inj hi
    by_cases hzero : j.val = 0
    · rw [show decide (j.val = 0) = true from decide_eq_true hzero]
      refine Execution.read_latest (w := op n 5) rfl ((known true _ _).2 ?_) lasty
      change U+e + c + dist (p (if j.val = 0 then 0 else 1)) y ≤ T + j.val
      rw [ite_eq_left hzero]
      change U+e + c + b ≤ T + j.val
      unfold T S; linarith [Nat.cast_nonneg (α := ℝ) j.val]
    · rw [show decide (j.val = 0) = false from decide_eq_false hzero]
      refine Execution.read_latest (w := op n 1) rfl ((known false _ _).2 ?_) lastx
      change S-2*e + a + dist (p (if j.val = 0 then 0 else 1)) x ≤ T + j.val
      rw [ite_eq_right hzero]
      change S-2*e + a + dist x x ≤ T + j.val
      rw [dist_self]; unfold T; linarith [Nat.cast_nonneg (α := ℝ) j.val]

theorem nine_iff :
    (∃ E : Execution (program 0) (World.rest X), E.Produces (values 0) ∧ E.Final false 3 ∧ E.Final true 3) ↔
    StrictTriangle X := by
  constructor
  · rintro ⟨E, hr, hx, hy⟩
    exact nine_necessary (X := X) (F := E) hr hx hy
  · exact fun h => sufficient h 0

theorem eleven_iff : Possible (World.rest X) (program 2) (values 2) ↔ StrictTriangle X := by
  constructor
  · rintro ⟨E, hr⟩
    exact eleven_necessary (X := X) (F := E) hr
  · intro h
    obtain ⟨E, hr, _, _⟩ := sufficient h 2
    exact ⟨E, hr⟩

end PhysicalMemory.TriangleTest
