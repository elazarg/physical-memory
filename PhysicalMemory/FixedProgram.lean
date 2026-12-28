module

public import PhysicalMemory.Probes
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Programs using a fixed table

The thread and register types are fixed. Duties, order and tags are
part of the program. Read values use the usual `ReadsValue` rule.
Table entries are independent of whether any metric realizes them.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} [Finite I] [Finite R]

structure Code (I R : Type) where
  Op : Type
  finite : Finite Op
  order : LinearOrder Op
  thread : Op → I
  reg : Op → R
  write : Op → Bool
  tag : Op → ℕ

attribute [instance] Code.finite Code.order

namespace Code

variable (C : Code I R)

abbrev program : Program where
  Thread := I
  Reg := R
  Op := C.Op
  finite_thread := inferInstance
  finite_reg := inferInstance
  finite := C.finite
  order := C.order
  thread := C.thread
  act w := if C.write w then .write (C.reg w) (C.tag w) else .read (C.reg w)

def Tagged : Prop :=
  (∀ w, C.write w = true → C.tag w ≠ 0) ∧
    ∀ w v, C.write w = true → C.write v = true → C.tag w = C.tag v → w = v

noncomputable def mark (D : Table I R) (t : C.Op → ℝ) (w : C.Op) : ℝ :=
  t w + if C.write w then D.send (C.thread w) (C.reg w) else -D.back (C.thread w) (C.reg w)

structure Valid (D : Table I R) (t : C.Op → ℝ) : Prop where
  ordered : ∀ i j, C.thread i = C.thread j → i < j → t i < t j
  distinct : ∀ i j, C.write i = true → C.write j = true → C.reg i = C.reg j → i ≠ j →
    C.mark D t i ≠ C.mark D t j

def Returns (D : Table I R) (t : C.Op → ℝ) (i : C.Op) (v : ℕ) : Prop :=
  ReadsValue C.program i (C.reg i) v (fun w => C.mark D t w ≤ C.mark D t i)
    (fun w w' => C.mark D t w ≤ C.mark D t w')

def Produces (D : Table I R) (t : C.Op → ℝ) (v : C.Op → ℕ) : Prop :=
  ∀ i, C.write i = false → C.Returns D t i (v i)

def SameLandings (D E : Table I R) (t u : C.Op → ℝ) : Prop :=
  ∀ i j, C.write i = true → C.write j = true → C.reg i = C.reg j →
    (C.mark D t i ≤ C.mark D t j ↔ C.mark E u i ≤ C.mark E u j)

theorem write_iff {i : C.Op} {x : R} {v : ℕ} :
    C.program.act i = .write x v ↔ C.write i = true ∧ C.reg i = x ∧ C.tag i = v := by
  cases h : C.write i <;> simp [program, h]

theorem isWrite {i : C.Op} {x : R} :
    C.program.IsWrite i x ↔ C.write i = true ∧ C.reg i = x := by
  simp only [Program.IsWrite, C.write_iff]
  simp

end Code

variable {D E : Table I R}

/-- Inclusion of read outcomes on all finite programs with distinct nonzero write tags. -/
def Includes (D E : Table I R) : Prop :=
  ∀ C : Code I R, C.Tagged → ∀ t v, C.Valid D t → C.Produces D t v →
    ∃ u, C.Valid E u ∧ C.Produces E u v

/-- Keep the entire landing order as well, even with repeated write values. -/
def Full (D E : Table I R) : Prop :=
  ∀ C : Code I R, ∀ t v, C.Valid D t → C.Produces D t v →
    ∃ u, C.Valid E u ∧ C.Produces E u v ∧ C.SameLandings D E t u

theorem Full.includes (h : Full D E) : Includes D E := by
  intro C _ t v ht hv
  obtain ⟨u, hu, hv', _⟩ := h C t v ht hv
  exact ⟨u, hu, hv'⟩

end PhysicalMemory.Fixed
