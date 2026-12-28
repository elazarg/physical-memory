module

public import PhysicalMemory.Examples
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Time-independent delays

Clocks run over all of ℝ and signals always arrive. A change of clock origins
may make a one-way delay negative. The relay condition still ensures that
every round trip has nonnegative duration. Metric distance gives `World.rest`.
-/

@[expose] public section

namespace PhysicalMemory

variable {X : Type} [Nonempty X] {P : Program} (D : Delays X)

namespace Execution

/-- The final value after all writes have arrived. Zero is the initial value. -/
def Final {M : World} (E : Execution P M) (r : P.Reg) (v : ℕ) : Prop :=
  (∃ w, P.act w = .write r v ∧ E.land r w ≠ ⊤ ∧ ∀ u, P.IsWrite u r → E.land r u ≤ E.land r w) ∨
    (v = 0 ∧ ∀ u, ¬ P.IsWrite u r)

/-- Real issue times for a schedule in a table of delays. -/
noncomputable def ofTimes (a : P.Thread → X) (b : P.Reg → X) (t : P.Op → ℝ)
    (ht : ∀ i j, P.Before i j → t i < t j)
    (hn : ∀ r i j, P.IsWrite i r → P.IsWrite j r → i ≠ j →
      t i + D (a (P.thread i)) (b r) ≠ t j + D (a (P.thread j)) (b r)) :
    Execution P D.world where
  line := a
  regLine := b
  time i := ⟨t i, trivial⟩
  time_lt := ht
  land_ne r i j hi hj h _ e f :=
    hn r i j hi hj h (congrArg Subtype.val (WithTop.coe_injective (e.trans f.symm)))

variable {D} (E : Execution P D.world)

noncomputable def issue (i : P.Op) : ℝ := E.time i
noncomputable def landing (r : P.Reg) (w : P.Op) : ℝ :=
  E.issue w + D (E.line (P.thread w)) (E.regLine r)

theorem lands (r : P.Reg) (w : P.Op) : E.land r w ≠ ⊤ := WithTop.coe_ne_top

theorem land_le (r : P.Reg) (u w : P.Op) :
    E.land r u ≤ E.land r w ↔ E.landing r u ≤ E.landing r w :=
  WithTop.coe_le_coe

theorem known_iff (r : P.Reg) (w i : P.Op) :
    E.Known r w i ↔ E.landing r w + D (E.regLine r) (E.line (P.thread i)) ≤ E.issue i := by
  constructor
  · rintro ⟨ℓ, h, ht⟩
    have eq : (⟨E.landing r w, trivial⟩ : (Set.univ : Set ℝ)) = ℓ := WithTop.coe_injective h
    subst ℓ
    exact (WithTop.coe_le_coe (α := (Set.univ : Set ℝ))).mp ht
  · exact fun h => ⟨⟨E.landing r w, trivial⟩, rfl, WithTop.coe_le_coe.mpr h⟩

/-- Requiring this of all ordered pairs is equivalent to imposing it on adjacent operations. -/
def Gap (h : ℝ) : Prop := ∀ i j, P.Before i j → E.issue i + h ≤ E.issue j

theorem gap_zero : E.Gap 0 :=
  fun i j hij => (add_zero _).le.trans (E.time_lt i j hij).le

theorem prior_lands {r : P.Reg} {w i u : P.Op} (hk : E.Known r w i) (hb : P.Before i u) :
    E.landing r w < E.landing r u := by
  have h : E.issue i < E.issue u := E.time_lt i u hb
  have k := (E.known_iff _ _ _).mp hk
  unfold landing at k ⊢
  rw [hb.1] at k
  linarith [D.round (E.regLine r) (E.line (P.thread u))]

theorem known_of_earlier {r : P.Reg} {u w i : P.Op} (h : E.landing r u ≤ E.landing r w)
    (hk : E.Known r w i) : E.Known r u i :=
  (E.known_iff _ _ _).2 ((add_le_add_left h _).trans ((E.known_iff _ _ _).1 hk))

end Execution

/-- A program presented in thread order, with operations numbered from zero. -/
abbrev Program.numbered {n : ℕ} {T R : Type} [Finite T] [Finite R] (a : Fin n → T)
    (b : Fin n → Action R) : Program where
  Thread := T
  Reg := R
  Op := Fin n
  thread := a
  act := b
  order := inferInstance
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance

/-- Two competing writes, in the intended landing order. -/
structure WritePair (P : Program) (r : P.Reg) (u w : P.Op) (a b : ℕ) : Prop where
  first : P.act u = .write r a
  second : P.act w = .write r b
  only : ∀ i, P.IsWrite i r → i = u ∨ i = w
  diff : a ≠ b

namespace WritePair

variable {D} {r : P.Reg} {u w i : P.Op} {a b : ℕ} (H : WritePair P r u w a b)
  {E : Execution P D.world}

include H

theorem hit_first (hr : E.Returns r i a) (ha : a ≠ 0) (hn : ¬ P.Before u i) : E.Known r u i := by
  obtain ⟨j, hj, h⟩ := hr.exists_write ha
  rcases H.only j ⟨_, hj⟩ with rfl | rfl
  · exact h.resolve_left hn
  · exact False.elim (H.diff (Action.write.inj (hj.symm.trans H.second)).2)

theorem hit_second (hr : E.Returns r i b) (hb : b ≠ 0) (hn : ¬ P.Before w i) : E.Known r w i := by
  obtain ⟨j, hj, h⟩ := hr.exists_write hb
  rcases H.only j ⟨_, hj⟩ with rfl | rfl
  · exact False.elim (H.diff (Action.write.inj (H.first.symm.trans hj)).2)
  · exact h.resolve_left hn

theorem read_second (hl : E.landing r u < E.landing r w) (hk : E.Known r w i) :
    E.Returns r i b := by
  refine .inr ⟨fun j hj _ => ?_, .inl ⟨w, H.second, hk, fun j hj _ => ?_⟩⟩
  · rcases H.only j hj with rfl | rfl
    exacts [E.known_of_earlier hl.le hk, hk]
  · rcases H.only j hj with rfl | rfl
    exacts [(E.land_le _ _ _).2 hl.le, le_rfl]

theorem miss_second (hr : E.Returns r i a) (hl : E.landing r u < E.landing r w) :
    ¬ E.Known r w i :=
  fun hk => H.diff ((E.existsUnique_returns r i).unique hr (H.read_second hl hk))

theorem read_first (hu : P.Before u i ∨ E.Known r u i) (hn : ¬ P.Before w i)
    (hw : ¬ E.Known r w i) : E.Returns r i a := by
  by_cases hk : E.Known r u i
  · refine .inr ⟨fun j hj hb => ?_, .inl ⟨u, H.first, hk, fun j hj h => ?_⟩⟩
    · rcases H.only j hj with rfl | rfl
      exacts [hk, False.elim (hn hb)]
    · rcases H.only j hj with rfl | rfl
      exacts [le_rfl, False.elim (hw h)]
  · refine .inl ⟨u, H.first, hu.resolve_right hk, hk, fun j hj hb _ => ?_⟩
    rcases H.only j hj with rfl | rfl
    exacts [le_rfl, False.elim (hn hb)]

theorem read_zero (nu : ¬ P.Before u i) (nw : ¬ P.Before w i)
    (hu : ¬ E.Known r u i) (hw : ¬ E.Known r w i) : E.Returns r i 0 := by
  refine .inr ⟨fun j hj hb => ?_, .inr ⟨rfl, fun j hj => ?_⟩⟩
  · rcases H.only j hj with rfl | rfl
    exacts [False.elim (nu hb), False.elim (nw hb)]
  · rcases H.only j hj with rfl | rfl
    exacts [hu, hw]

theorem miss_zero (hr : E.Returns r i 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ E.Known r u i ∧ ¬ E.Known r w i := by
  have nz : ∀ j, P.act j ≠ .write r 0 := by
    intro j hj
    rcases H.only j ⟨_, hj⟩ with rfl | rfl
    exacts [ha (Action.write.inj (H.first.symm.trans hj)).2,
      hb (Action.write.inj (H.second.symm.trans hj)).2]
  rcases hr with ⟨j, hj, -⟩ | ⟨-, ⟨j, hj, -⟩ | ⟨-, h⟩⟩
  exacts [False.elim (nz _ hj), False.elim (nz _ hj), ⟨h u ⟨_, H.first⟩, h w ⟨_, H.second⟩⟩]

theorem final (hl : E.landing r u < E.landing r w) : E.Final r b := by
  refine .inl ⟨w, H.second, E.lands _ _, fun j hj => ?_⟩
  rcases H.only j hj with rfl | rfl
  exacts [(E.land_le _ _ _).2 hl.le, le_rfl]

theorem distinct {l : P.Op → ℝ} (hl : l u < l w) :
    ∀ j k, P.IsWrite j r → P.IsWrite k r → j ≠ k → l j ≠ l k := by
  intro j k hj hk hne
  rcases H.only j hj with rfl | rfl <;> rcases H.only k hk with rfl | rfl
  exacts [False.elim (hne rfl), hl.ne, hl.ne', False.elim (hne rfl)]

end WritePair

end PhysicalMemory
