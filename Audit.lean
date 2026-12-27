import Paper

/-!
Checks `Paper.lean` against a list of the statements that it must contain. Each must be a theorem, and must use
no axioms besides the three standard ones, so in particular no `sorry`. A statement that is missing, that
became an axiom, or that is not on the list is an error. Update the list by hand.
-/

open Lean Elab Command

/-- In the order of `Paper.lean`. -/
def statements : List Name :=
  [`thm_main, `thm_main_inclusion, `read_value, `prop_sb, `thm_program, `thm_program_size, `lem_strict,
    `lem_trace, `cor_bits, `prop_oneread, `prop_atwriter, `prop_atwriter_program, `prop_nobound,
    `hist_subset, `thm_laws, `cor_union, `prop_greatest, `prop_independent, `thm_tso, `thm_ra,
    `prop_lb, `prop_free, `cor_orders, `cor_manifold, `prop_sphere, `subsets_euclidean]

run_cmd do
  let env ← getEnv
  let expected := statements.map (`Paper ++ ·)
  for n in expected do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "{n} is not a theorem"
    | none => throwError "{n} is missing"
    let bad := (← liftCoreM (collectAxioms n)).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless bad.isEmpty do throwError "{n} depends on {bad}"
  for (n, _) in env.constants.toList do
    if (`Paper).isPrefixOf n && !n.isInternalDetail && n ∉ expected then
      throwError "{n} is not on the list"
  logInfo m!"{expected.length} statements, standard axioms only: {expected}"
