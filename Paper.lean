module

public import PhysicalMemory

/-!
# Audit of the paper statements

The entry point for comparing Lean with the manuscript "Spacetime as a Memory Model". Statements appear in
print order under their manuscript labels. The proofs are in the library. Definitions are in
`PhysicalMemory/World.lean`, `Program.lean` and `Pattern.lean`; read them first.

Formulation:

* Threads, chains and their order. A finite set of finite sequences is given by one finite linearly
  ordered type with a map to threads or chains. Only the order within one thread or chain is used.
* An outcome assigns a number to every operation. Only the numbers at reads matter.
* "Never" is `⊤`. The lines of a world form a type in the lowest universe.

Every statement below must depend on no axioms besides `propext`, `Classical.choice` and `Quot.sound`.
`papers/README.md` lists what is not covered yet.
-/

@[expose] public section

namespace Paper

open PhysicalMemory

/-- `thm:main`, Theorem 1.1. -/
theorem thm_main (M M' : World) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v ↔ Possible M' P v) ↔
      ∀ Q : Pattern, Occurs Q M ↔ Occurs Q M' :=
  possible_iff_iff_occurs_iff

/-- `thm:main`, for inclusion. -/
theorem thm_main_inclusion (M M' : World) :
    (∀ (P : Program) (v : P.Op → ℕ), Possible M P v → Possible M' P v) ↔
      ∀ Q : Pattern, Occurs Q M → Occurs Q M' :=
  possible_imp_iff_occurs_imp

/-- `thm:program`, Theorem 3.2: the program tests the pattern. -/
theorem thm_program (Q : Pattern) (M : World) :
    Possible M Q.program Q.intended ↔ Occurs Q M :=
  Pattern.possible_iff_occurs

/-- `thm:program`: two operations for a pair that reaches and three for a pair that misses, bits, one
write and at most two reads for every register. -/
theorem thm_program_size (Q : Pattern) :
    Nat.card Q.program.Op = 2 * Nat.card {x : Q.Event × Q.Event // Q.Reaches x.1 x.2} +
        3 * Nat.card {x : Q.Event × Q.Event // Q.Misses x.1 x.2} ∧
      (∀ w r a, Q.program.act w = .write r a → a = 1) ∧
      (∀ w w' r, Q.program.IsWrite w r → Q.program.IsWrite w' r → w = w') ∧
      ∀ r, {i | Q.program.act i = .read r}.ncard ≤ 2 :=
  ⟨Pattern.card_op, fun _ _ _ => Pattern.value_eq_one, fun _ _ _ => Pattern.written_once,
    Pattern.read_at_most_twice⟩

/-- `lem:strict`, Lemma 3.5. -/
theorem lem_strict (M : World) (P : Program) (v : P.Op → ℕ) (h : Possible M P v) :
    ∃ E : Execution P M, E.Strict ∧ E.Produces v :=
  exists_strict h

/-- `lem:trace`, Lemma 3.6. -/
theorem lem_trace (M : World) (P : Program) (v : P.Op → ℕ) (h : Possible M P v) :
    ∃ Q : Pattern, Occurs Q M ∧ ∀ M' : World, Occurs Q M' → Possible M' P v :=
  exists_pattern h

/-- `cor:bits`, Corollary 4.1. -/
theorem cor_bits (M M' : World) (h : ∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v) :
    ∃ (P : Program) (v : P.Op → ℕ), Possible M P v ∧ ¬ Possible M' P v ∧
      (∀ w r a, P.act w = .write r a → a = 1) ∧
      (∀ w w' r, P.IsWrite w r → P.IsWrite w' r → w = w') ∧
      ∀ r, {i | P.act i = .read r}.ncard ≤ 2 :=
  let ⟨_, _, h1, h2⟩ := h; exists_bit_program h1 h2

/-- `prop:lb`, Proposition 6.3. The operations `0` and `2` are the reads. -/
theorem prop_lb (M : World) (v : Fin 4 → ℕ) (hx : v 0 = 1) (hy : v 2 = 1) :
    ¬ Possible M loadBuffering v :=
  loadBuffering_impossible M v hx hy

end Paper
