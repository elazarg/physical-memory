module

public import PhysicalMemory.Program
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Sort

/-!
# Programs of bounded size do not separate infinitely many worlds

Used for Corollary 7.6 of the memory paper. What matters about a program and an outcome is which operations are
writes, which have the same thread or the same register, their order, and which writes have the value of which
reads. For programs with at most `n` operations there are finitely many possibilities.
-/

@[expose] public section

namespace PhysicalMemory

open Set

/-- The register of an operation. -/
def Action.reg {R : Type} : Action R → R
  | .write r _ | .read r => r

/-- The value `a` that the action writes, or nothing if it is a read. -/
def Action.val? {R : Type} : Action R → Option ℕ
  | .write _ a => some a
  | .read _ => none

theorem Action.eq_write {R : Type} {x : Action R} {r : R} {a : ℕ} : x = .write r a ↔ x.reg = r ∧ x.val? = some a := by
  cases x <;> simp [Action.reg, Action.val?]

theorem Action.eq_read {R : Type} {x : Action R} {r : R} : x = .read r ↔ x.reg = r ∧ x.val? = none := by
  cases x <;> simp [Action.reg, Action.val?]

/-- What matters about a program with `k` operations and an outcome. -/
structure Code (k : ℕ) where
  sameThread : Fin k → Fin k → Prop
  sameReg : Fin k → Fin k → Prop
  isRead : Fin k → Prop
  /-- The first operation writes the value of the second. -/
  hasValue : Fin k → Fin k → Prop
  isZero : Fin k → Prop

instance (k : ℕ) : Finite (Code k) :=
  Finite.of_injective (fun c : Code k => (c.sameThread, c.sameReg, c.isRead, c.hasValue, c.isZero))
    fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simpa using h

/-- The code of the program `P` and the outcome `v`, where `φ` numbers the operations in their order. -/
def Program.code (P : Program) (v : P.Op → ℕ) {k : ℕ} (φ : Fin k ≃o P.Op) : Code k where
  sameThread a b := P.thread (φ a) = P.thread (φ b)
  sameReg a b := (P.act (φ a)).reg = (P.act (φ b)).reg
  isRead a := (P.act (φ a)).val? = none
  hasValue a b := (P.act (φ a)).val? = some (v (φ b))
  isZero a := v (φ a) = 0

namespace World

variable {M : World} {p p' q q' r r' : M.Line} {s : M.clock p} {s' : M.clock p'} {t : M.clock q} {t' : M.clock q'}

theorem arr_eq_congr (hp : p = p') (hq : q = q') (hs : (s : ℝ) = s') (ht : (t : ℝ) = t') :
    M.arr p q s = t ↔ M.arr p' q' s' = t' := by
  subst hp hq; obtain rfl := Subtype.ext hs; obtain rfl := Subtype.ext ht; rfl

theorem arr_le_arr_congr (hp : p = p') (hq : q = q') (hr : r = r') (hs : (s : ℝ) = s') (ht : (t : ℝ) = t') :
    M.arr p r s ≤ M.arr q r t ↔ M.arr p' r' s' ≤ M.arr q' r' t' := by
  subst hp hq hr; obtain rfl := Subtype.ext hs; obtain rfl := Subtype.ext ht; rfl

theorem known_congr (hp : p = p') (hq : q = q') (hr : r = r') (hs : (s : ℝ) = s') (ht : (t : ℝ) = t') :
    (∃ ℓ : M.clock r, M.arr p r s = ℓ ∧ M.arr r q ℓ ≤ t) ↔
      ∃ ℓ : M.clock r', M.arr p' r' s' = ℓ ∧ M.arr r' q' ℓ ≤ t' := by
  subst hp hq hr; obtain rfl := Subtype.ext hs; obtain rfl := Subtype.ext ht; rfl

end World

/-- Two programs and outcomes with the same code are possible in the same worlds. -/
theorem Possible.of_code_eq {M : World} {P P' : Program} {v : P.Op → ℕ} {v' : P'.Op → ℕ} {k : ℕ}
    {φ : Fin k ≃o P.Op} {φ' : Fin k ≃o P'.Op} (h : P.code v φ = P'.code v' φ') (hv : Possible M P v) :
    Possible M P' v' := by
  classical
  obtain ⟨E, hE⟩ := hv
  -- the operation of `P` for an operation of `P'`
  let ψ : P'.Op ≃o P.Op := φ'.symm.trans φ
  have hφ : ∀ o, φ (φ'.symm o) = ψ o := fun _ => rfl
  have t : ∀ o o', P.thread (ψ o) = P.thread (ψ o') ↔ P'.thread o = P'.thread o' := fun o o' => by
    simpa [Program.code, hφ] using congrFun₂ (congrArg Code.sameThread h) (φ'.symm o) (φ'.symm o')
  have g : ∀ o o', (P.act (ψ o)).reg = (P.act (ψ o')).reg ↔ (P'.act o).reg = (P'.act o').reg := fun o o' => by
    simpa [Program.code, hφ] using congrFun₂ (congrArg Code.sameReg h) (φ'.symm o) (φ'.symm o')
  have n : ∀ o, (P.act (ψ o)).val? = none ↔ (P'.act o).val? = none := fun o => by
    simpa [Program.code, hφ] using congrFun (congrArg Code.isRead h) (φ'.symm o)
  have a : ∀ o o', (P.act (ψ o)).val? = some (v (ψ o')) ↔ (P'.act o).val? = some (v' o') := fun o o' => by
    simpa [Program.code, hφ] using congrFun₂ (congrArg Code.hasValue h) (φ'.symm o) (φ'.symm o')
  have z : ∀ o, v (ψ o) = 0 ↔ v' o = 0 := fun o => by
    simpa [Program.code, hφ] using congrFun (congrArg Code.isZero h) (φ'.symm o)
  have b : ∀ o o', P.Before (ψ o) (ψ o') ↔ P'.Before o o' := fun o o' =>
    and_congr (t o o') ψ.lt_iff_lt
  have w : ∀ o o', P.IsWrite (ψ o) (P.act (ψ o')).reg ↔ P'.IsWrite o (P'.act o').reg := fun o o' => by
    simp only [Program.IsWrite, Action.eq_write, exists_and_left, ← Option.isSome_iff_exists, g,
      ← Option.ne_none_iff_isSome, Ne, n]
  -- lines for the threads and registers of `P'`
  have : Nonempty M.Line := M.nonempty
  let lin : P'.Thread → M.Line := fun p =>
    if h : ∃ o, P'.thread o = p then E.line (P.thread (ψ h.choose)) else Classical.arbitrary _
  let reg : P'.Reg → M.Line := fun r =>
    if h : ∃ o, (P'.act o).reg = r then E.regLine (P.act (ψ h.choose)).reg else Classical.arbitrary _
  have hlin : ∀ o, lin (P'.thread o) = E.line (P.thread (ψ o)) := fun o => by
    have h : ∃ o', P'.thread o' = P'.thread o := ⟨o, rfl⟩
    exact (dite_eq_left h).trans (congrArg _ ((t _ _).2 h.choose_spec))
  have hreg : ∀ o, reg (P'.act o).reg = E.regLine (P.act (ψ o)).reg := fun o => by
    have h : ∃ o', (P'.act o').reg = (P'.act o).reg := ⟨o, rfl⟩
    exact (dite_eq_left h).trans (congrArg _ ((g _ _).2 h.choose_spec))
  let E' : Execution P' M :=
    { line := lin
      regLine := reg
      time := fun o => ⟨E.time (ψ o), by rw [hlin o]; exact (E.time (ψ o)).2⟩
      time_lt := fun o o' h => E.time_lt _ _ ((b o o').2 h)
      land_ne := by
        rintro r x x' ⟨_, hx⟩ ⟨_, hx'⟩ hne ℓ h1 h2
        obtain rfl := (Action.eq_write.1 hx).1
        have h3 := (Action.eq_write.1 hx').1
        have hr := hreg x
        exact E.land_ne _ (ψ x) (ψ x') ((w x x).2 ⟨_, hx⟩) ((w x' x).2 ⟨_, hx'⟩) (fun h => hne (ψ.injective h))
          ⟨ℓ, hr ▸ ℓ.2⟩ ((World.arr_eq_congr (hlin x) hr rfl rfl).1 h1)
          ((World.arr_eq_congr (hlin x') hr rfl rfl).1 h2) }
  have hk : ∀ o x i, E'.Known (P'.act o).reg x i ↔ E.Known (P.act (ψ o)).reg (ψ x) (ψ i) := fun o x i =>
    World.known_congr (hlin x) (hlin i) (hreg o) rfl rfl
  have hl : ∀ o x x', E'.land (P'.act o).reg x ≤ E'.land (P'.act o).reg x' ↔
      E.land (P.act (ψ o)).reg (ψ x) ≤ E.land (P.act (ψ o)).reg (ψ x') := fun o x x' =>
    World.arr_le_arr_congr (hlin x) (hlin x') (hreg o) rfl rfl
  have hw : ∀ o x, P'.act x = .write (P'.act o).reg (v' o) ↔
      P.act (ψ x) = .write (P.act (ψ o)).reg (v (ψ o)) := fun o x => by
    rw [Action.eq_write, Action.eq_write, a, g]
  refine ⟨E', fun i r hi => ?_⟩
  obtain rfl := (Action.eq_read.1 hi).1
  have h1 := hE (ψ i) _ (Action.eq_read.2 ⟨rfl, (n i).2 (Action.eq_read.1 hi).2⟩)
  rcases h1 with ⟨x, hx, hb, hn, hmax⟩ | ⟨hown, ⟨x, hx, hkx, hmax⟩ | ⟨h0, hn⟩⟩
  · obtain ⟨x, rfl⟩ := ψ.surjective x
    exact .inl ⟨x, (hw i x).2 hx, (b _ _).1 hb, (hk i x i).not.2 hn, fun y hy hyb hyn =>
      ψ.le_iff_le.1 (hmax (ψ y) ((w y i).2 hy) ((b _ _).2 hyb) ((hk i y i).not.1 hyn))⟩
  · obtain ⟨x, rfl⟩ := ψ.surjective x
    exact .inr ⟨fun y hy hyb => (hk i y i).2 (hown _ ((w y i).2 hy) ((b _ _).2 hyb)), .inl ⟨x, (hw i x).2 hx,
      (hk i x i).2 hkx, fun y hy hyk => (hl i y x).2 (hmax _ ((w y i).2 hy) ((hk i y i).1 hyk))⟩⟩
  · exact .inr ⟨fun y hy hyb => (hk i y i).2 (hown _ ((w y i).2 hy) ((b _ _).2 hyb)),
      .inr ⟨(z i).1 h0, fun y hy hyk => hn _ ((w y i).2 hy) ((hk i y i).1 hyk)⟩⟩

/-- Among infinitely many worlds there are two that no program with at most `n` operations distinguishes. -/
theorem exists_ne_possible_iff {ι : Type*} [Infinite ι] (M : ι → World) (n : ℕ) : ∃ i j, i ≠ j ∧
    ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n → (Possible (M i) P v ↔ Possible (M j) P v) := by
  let S : ι → Set (Σ k : Fin (n + 1), Code k) := fun i =>
    {c | ∃ (P : Program) (v : P.Op → ℕ) (φ : Fin c.1 ≃o P.Op), P.code v φ = c.2 ∧ Possible (M i) P v}
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite S
  suffices H : ∀ {i j}, S i = S j → ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n →
      Possible (M i) P v → Possible (M j) P v from
    ⟨i, j, hij, fun P v hP => ⟨H h P v hP, H h.symm P v hP⟩⟩
  intro i j h P v hP hv
  have := Fintype.ofFinite P.Op
  let φ : Fin (Nat.card P.Op) ≃o P.Op := Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card).symm
  have h1 : (⟨⟨_, Nat.lt_succ_of_le hP⟩, P.code v φ⟩ : Σ k : Fin (n + 1), Code k) ∈ S i := ⟨P, v, φ, rfl, hv⟩
  rw [h] at h1
  obtain ⟨P', v', φ', h2, h3⟩ := h1
  exact h3.of_code_eq h2

end PhysicalMemory
