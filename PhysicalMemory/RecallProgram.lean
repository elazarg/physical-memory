module

public import PhysicalMemory.Trace
public import PhysicalMemory.Delays

/-!
# A pattern test with one or two reads per thread

One register per chain, one tag per event or mark. Each reach from d to
e adds a mark on e's register. A fresh messenger writes that mark after
reading d. We test that e is later than the mark by requiring a miss from
e to the mark on their common line. We test each ordered pair on a
chain by the same construction.

Each miss has an auxiliary register y. The event thread first writes
one to all its auxiliary registers and then publishes its tag. A helper
reads the other tag, writes zero to y, and optionally reads back one.
When it omits that last read, the test asks for the final value one on y.
-/

@[expose] public section

namespace PhysicalMemory.Recall

variable (Q : Pattern)

abbrev Mark := {p : Q.Event × Q.Event // Q.Reaches p.1 p.2}
abbrev Node := Q.Event ⊕ Mark Q

variable {Q}

def chain : Node Q → Q.Chain
  | .inl e => Q.chain e
  | .inr m => Q.chain m.val.2

/-- The signal from `e` must miss this event or mark. -/
def requires (e : Q.Event) : Node Q → Prop
  | .inl f => Q.Misses e f ∨ (Q.chain f = Q.chain e ∧ f < e)
  | .inr m => m.val.2 = e

variable (Q)

abbrev Edge := {p : Q.Event × Node Q // requires p.1 p.2}
abbrev Thread := Q.Event ⊕ Mark Q ⊕ Edge Q
abbrev Reg := Q.Chain ⊕ Edge Q

variable {Q}

noncomputable def idx {A : Type} [Finite A] : A → ℕ :=
  (Countable.exists_injective_nat A).choose

theorem idx_inj {A : Type} [Finite A] : Function.Injective (idx (A := A)) :=
  (Countable.exists_injective_nat A).choose_spec

/-- Tags are distinct and positive so the read cannot see the initial value. -/
noncomputable def tag (n : Node Q) : ℕ := idx n + 1

theorem tag_pos (n : Node Q) : 0 < tag n := Nat.succ_pos _

theorem tag_inj : Function.Injective (tag (Q := Q)) :=
  fun _ _ h => idx_inj (Nat.succ.inj h)

variable (Q) (b : Bool)

inductive Op
  | event (e : Q.Event)
  | recv (m : Mark Q)
  | send (m : Mark Q)
  | get (y : Edge Q)
  | lo (y : Edge Q)
  | hi (y : Edge Q)
  | check (y : Edge Q) (h : b = true)

variable {Q b}

def writer : Node Q → Op Q b
  | .inl e => .event e
  | .inr m => .send m

def thread : Op Q b → Thread Q
  | .event e => .inl e
  | .recv m | .send m => .inr (.inl m)
  | .get y | .lo y | .check y _ => .inr (.inr y)
  | .hi y => .inl y.val.1

noncomputable def act : Op Q b → Action (Reg Q)
  | .event e => .write (.inl (Q.chain e)) (tag (Q := Q) (.inl e))
  | .recv m => .read (.inl (Q.chain m.val.1))
  | .send m => .write (.inl (Q.chain m.val.2)) (tag (Q := Q) (.inr m))
  | .get y => .read (.inl (chain y.val.2))
  | .lo y => .write (.inr y) 0
  | .hi y => .write (.inr y) 1
  | .check y _ => .read (.inr y)

noncomputable def outcome : Op Q b → ℕ
  | .recv m => tag (Q := Q) (.inl m.val.1)
  | .get y => tag y.val.2
  | .check .. => 1
  | _ => 0

/-- Only order within a thread matters. The indices break ties among
the writes of one by the same event thread. -/
noncomputable def key : Op Q b → ℕ ×ₗ ℕ
  | .recv m => toLex (0, idx m)
  | .get y => toLex (1, idx y)
  | .hi y => toLex (2, idx y)
  | .lo y => toLex (3, idx y)
  | .event e => toLex (4, idx e)
  | .send m => toLex (5, idx m)
  | .check y _ => toLex (6, idx y)

theorem key_inj : Function.Injective (key (Q := Q) (b := b)) := by
  intro i j h
  cases i <;> cases j <;> simp_all [key, idx_inj.eq_iff]

private def code : Op Q b → Fin 7 × (Q.Event ⊕ Mark Q ⊕ Edge Q)
  | .recv m => (0, .inr (.inl m))
  | .get y => (1, .inr (.inr y))
  | .hi y => (2, .inr (.inr y))
  | .lo y => (3, .inr (.inr y))
  | .event e => (4, .inl e)
  | .send m => (5, .inr (.inl m))
  | .check y _ => (6, .inr (.inr y))

instance : Finite (Op Q b) := Finite.of_injective code (by
  intro i j h
  cases i <;> cases j <;> simp_all [code])

noncomputable instance : LinearOrder (Op Q b) := LinearOrder.lift' key key_inj

variable (Q b)

/-- When `b` is true the helpers read the auxiliary registers back. -/
noncomputable def program : Program where
  Thread := Thread Q
  Reg := Reg Q
  Op := Op Q b
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := inferInstance
  order := inferInstance
  thread := thread
  act := act

variable {Q b}

theorem before_hi (y : Edge Q) : (program Q b).Before (.hi y) (.event y.val.1) :=
  ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : (2:ℕ) < 4))⟩

theorem before_send (m : Mark Q) : (program Q b).Before (.recv m) (.send m) :=
  ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : (0:ℕ) < 5))⟩

theorem before_lo (y : Edge Q) : (program Q b).Before (.get y) (.lo y) :=
  ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : (1:ℕ) < 3))⟩

theorem before_check (y : Edge Q) (h : b = true) : (program Q b).Before (.lo y) (.check y h) :=
  ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : (3:ℕ) < 6))⟩

end PhysicalMemory.Recall
