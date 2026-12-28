module

public import PhysicalMemory.TwoTableBase

/-!
# Signed intervals of tight read constraints

A cross-thread edge between a write and a read is regarded as an
interval from the time of the write to the time of the read. Its sign
distinguishes the two directions of traversal.
-/

@[expose] public section

namespace PhysicalMemory.Fixed.Two

def span (u : ℝ) (l : Bool) : ℝ := if l then u else 3

section Edges

variable (C : Code Bool Bool)

def reader (e : C.Op × C.Op) : C.Op := if C.write e.1 then e.2 else e.1

def writer (e : C.Op × C.Op) : C.Op := if C.write e.1 then e.1 else e.2

def long (e : C.Op × C.Op) : Bool := C.thread (reader C e) != C.reg (reader C e)

def sign (e : C.Op × C.Op) : ℝ := if C.write e.1 then 1 else -1

def start (t : C.Op → ℝ) (e : C.Op × C.Op) : ℝ := t (writer C e)

def finish (t : C.Op → ℝ) (e : C.Op × C.Op) : ℝ := t (reader C e)

def Interval (F : Finset (C.Op × C.Op)) (e : C.Op × C.Op) : Prop :=
  e ∈ F ∧ C.write e.1 ≠ C.write e.2

noncomputable def count (t : C.Op → ℝ) (F : Finset (C.Op × C.Op)) (l : Bool) (s : ℝ) : ℝ :=
  ∑ e ∈ F, if C.write e.1 ≠ C.write e.2 ∧ long C e = l ∧ start C t e = s then sign C e else 0

end Edges

theorem interval_finish {C : Code Bool Bool} {G : C.Op → C.Op → Prop}
    {u : ℝ} {t : C.Op → ℝ} (_shape : Shape C G) (Z : Cycle C.thread G (weight C u) t)
    {e : C.Op × C.Op} (he : Interval C Z.F e) :
    finish C t e = start C t e + span u (long C e) := by
  have h := Z.tight e he.1
  have hne := Z.cross e he.1
  have hdiff := he.2
  unfold weight at h
  rw [ite_eq_right hne] at h
  have aux (i : C.Op) :
      span u (C.thread i != C.reg i) = duration C u i := by
    by_cases hi : C.thread i = C.reg i <;> simp [span, duration, hi]
  cases h₁ : C.write e.1 <;> cases h₂ : C.write e.2 <;>
    simp [h₁, h₂] at hdiff h <;>
    simp only [finish, start, long, reader, writer, h₁, Bool.false_eq_true, ite_false, ite_true, aux] <;>
    linarith

/-- Balance and the local exclusions needed for the grouping argument. -/
structure Laws (u : ℝ) (P Q : ℝ → ℝ) : Prop where
  balance : ∀ s, P s + Q s = P (s-3) + Q (s-u)
  both : ∀ s, P s ≠ 0 → Q s ≠ 0 → (P s = 1 ∨ P s = -1) ∧ (Q s = 1 ∨ Q s = -1)
  short : ∀ s a, P s ≠ 0 → Q (s+3-u) = 0 → Q a ≠ 0 → a < s+3 → s+3 < a+u →
    P s = 1 ∧ ∀ b, s < b → b < s+3 → P b = 0
  long : ∀ s a, Q s ≠ 0 → P (s+u-3) = 0 → P a ≠ 0 → a < s+u → s+u < a+3 →
    Q s = 1 ∧ ∀ b, s < b → b < s+u → Q b = 0

end PhysicalMemory.Fixed.Two
