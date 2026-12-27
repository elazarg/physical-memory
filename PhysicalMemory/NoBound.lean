module

public import PhysicalMemory.PatternProgram
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# The number of operations has no bound

Proposition 4.4 of the memory paper. A world whose lines do not see each other is known by the number of its
lines, and a program with few operations uses few lines.
-/

@[expose] public section

namespace PhysicalMemory

open Set

open Classical in
/-- A signal arrives where it is sent, and nowhere else. -/
noncomputable def isolatedArr {L : Type} (p q : L) (s : (univ : Set ℝ)) : WithTop (univ : Set ℝ) :=
  if p = q then s else ⊤

theorem isolatedArr_eq {L : Type} {p q : L} (h : p = q) (s) : isolatedArr p q s = s := ite_eq_left h

theorem isolatedArr_ne {L : Type} {p q : L} (h : p ≠ q) (s) : isolatedArr p q s = ⊤ := ite_eq_right h

/-- Lines without any signals between them. -/
noncomputable def World.isolated (L : Type) [h : Nonempty L] : World where
  Line := L
  nonempty := h
  clock _ := univ
  clock_isOpen _ := isOpen_univ
  clock_ordConnected _ := ordConnected_univ
  clock_nonempty _ := univ_nonempty
  arr := isolatedArr
  arr_self _ s := isolatedArr_eq rfl s
  arr_isArrival p q := by
    by_cases h : p = q
    · rw [show isolatedArr p q = fun s : (univ : Set ℝ) => (s : WithTop (univ : Set ℝ)) from
        funext (isolatedArr_eq h)]
      exact ⟨by simp [IsLowerSet], by simp, fun _ _ _ _ h => WithTop.coe_lt_coe.2 h,
        fun _ t _ _ => ⟨t, rfl⟩, by simp⟩
    · rw [show isolatedArr p q = fun _ => ⊤ from funext (isolatedArr_ne h)]
      exact ⟨by simp [IsLowerSet], by simp, fun _ h => absurd rfl h,
        fun _ _ _ ⟨_, h⟩ => absurd h WithTop.top_ne_coe, by simp⟩
  relay p q r s t h := by
    by_cases hpq : p = q
    · rw [isolatedArr_eq hpq] at h
      rw [hpq, WithTop.coe_injective h]
    · exact absurd ((isolatedArr_ne hpq s).symm.trans h) WithTop.top_ne_coe

variable {L L' : Type} [Nonempty L] [Nonempty L']

/-- A program does not notice more lines, or fewer, if the lines suffice for its operations. -/
theorem possible_isolated [Finite L'] {P : Program} {v : P.Op → ℕ}
    (hcard : 2 * Nat.card P.Op ≤ Nat.card L') (h : Possible (World.isolated L) P v) :
    Possible (World.isolated L') P v := by
  classical
  obtain ⟨E, hE⟩ := h
  have := Fintype.ofFinite P.Op
  have := Fintype.ofFinite L'
  let lin : P.Thread → L := E.line
  let reg : P.Reg → L := E.regLine
  let regOf : P.Op → P.Reg := fun o => match P.act o with | .write r _ | .read r => r
  let S : Finset L := Finset.univ.image (fun o => lin (P.thread o)) ∪
    Finset.univ.image fun o => reg (regOf o)
  have hS : S.card ≤ Fintype.card L' := by
    rw [← Nat.card_eq_fintype_card]
    refine le_trans (Finset.card_union_le _ _) (le_trans ?_ hcard)
    rw [Nat.card_eq_fintype_card, two_mul]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  obtain ⟨f, -, hf⟩ : ∃ f : L → L', (∀ x ∈ S, f x ∈ (Finset.univ : Finset L')) ∧ InjOn f S := by
    obtain ⟨e⟩ : Nonempty (S ↪ L') := Function.Embedding.nonempty_of_card_le (by simpa using hS)
    refine ⟨fun x => if h : x ∈ S then e ⟨x, h⟩ else Classical.arbitrary _, by simp, ?_⟩
    intro x hx y hy h
    simp only [Finset.mem_coe.1 hx, Finset.mem_coe.1 hy, dite_eq_left] at h
    exact congrArg Subtype.val (e.injective h)
  have hlin : ∀ o, lin (P.thread o) ∈ S := fun o =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))
  have hregw : ∀ {w r}, P.IsWrite w r → reg r ∈ S := by
    rintro w r ⟨a, ha⟩
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, Finset.mem_univ _, ?_⟩)
    simp only [regOf, ha]
  have key : ∀ {x y}, x ∈ S → y ∈ S → ∀ s, (World.isolated L').arr (f x) (f y) s =
      (World.isolated L).arr x y s := by
    intro x y hx hy s
    by_cases h : x = y
    · exact (isolatedArr_eq (congrArg f h) s).trans (isolatedArr_eq h s).symm
    · exact (isolatedArr_ne (fun h' => h (hf hx hy h')) s).trans (isolatedArr_ne h s).symm
  let E' : Execution P (World.isolated L') :=
    { line := fun k => f (lin k)
      regLine := fun r => f (reg r)
      time := E.time
      time_lt := E.time_lt
      land_ne := fun r w w' hw hw' hne ℓ h h' => E.land_ne r w w' hw hw' hne ℓ
        ((key (hlin w) (hregw hw) _).symm.trans h) ((key (hlin w') (hregw hw) _).symm.trans h') }
  have hland : ∀ {r w}, P.IsWrite w r → E'.land r w = E.land r w := fun hw =>
    key (hlin _) (hregw hw) _
  have hknown : ∀ {r w} i, P.IsWrite w r → (E.Known r w i ↔ E'.Known r w i) := fun i hw =>
    exists_congr fun ℓ => and_congr (by rw [hland hw]; exact Iff.rfl)
      (Eq.to_iff (congrArg (· ≤ _) (key (hregw hw) (hlin i) ℓ).symm))
  exact ⟨E', fun i r hi => Execution.returns_congr (E := E) (fun w hw => hknown i hw)
    (fun w w' hw hw' _ _ h => by rw [hland hw, hland hw']; exact h) (hE i r hi)⟩

/-- One event on each of `n` chains, such that each misses all others. -/
def Pattern.antichain (n : ℕ) : Pattern where
  Chain := Fin n
  Event := Fin n
  finite_chain := inferInstance
  finite := inferInstance
  order := inferInstance
  chain := id
  Reaches _ _ := False
  Misses e f := e ≠ f
  reaches_ne _ _ := False.elim
  misses_ne _ _ := id

theorem occurs_antichain (n : ℕ) (hn : 0 < n) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    Occurs (.antichain n) (World.isolated (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨id, fun _ => ⟨0, trivial⟩, fun e f h h' => absurd h h'.ne, fun _ _ h => h.elim, ?_⟩⟩
  intro e f h
  exact lt_of_lt_of_eq (WithTop.coe_lt_top _) (isolatedArr_ne (L := Fin n) h _).symm

theorem not_occurs_antichain [Finite L] {n : ℕ} (hn : Nat.card L < n) (M : World)
    (hM : M = World.isolated L) : ¬ Occurs (.antichain n) M := by
  subst hM
  rintro ⟨O⟩
  have := Fintype.ofFinite L
  let line : Fin n → L := O.line
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt line (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hn)
  have key : ∀ i j, line i = line j → i ≠ j → (O.time j : (univ : Set ℝ)) < O.time i := by
    intro i j h hij
    exact WithTop.coe_lt_coe.1 ((O.misses i j hij).trans_eq (isolatedArr_eq (L := L) h _))
  exact lt_asymm (key i j h hij) (key j i h.symm hij.symm)

/-- Proposition 4.4. -/
theorem exists_large_test (n : ℕ) : ∃ M M' : World,
    (∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v) ∧
      ∀ (P : Program) (v : P.Op → ℕ), Nat.card P.Op ≤ n → (Possible M P v ↔ Possible M' P v) := by
  refine ⟨World.isolated (Fin (2 * n + 2)), World.isolated (Fin (2 * n + 1)),
    ⟨(Pattern.antichain (2 * n + 2)).program, Pattern.intended _,
      Pattern.possible_of_occurs (occurs_antichain _ (by omega)),
      fun h => not_occurs_antichain (L := Fin (2 * n + 1)) (n := 2 * n + 2) (by simp) _ rfl
        (Pattern.occurs_of_possible h)⟩,
    fun P v hP => ⟨possible_isolated ?_, possible_isolated ?_⟩⟩
  all_goals rw [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]; omega

end PhysicalMemory
