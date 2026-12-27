import Paper

/-!
Checks `Paper.lean` against a list of the statements that it must contain. Each must be a theorem, and must use
no axioms besides the three standard ones, so in particular no `sorry`. It is an error if a statement is missing
or became an axiom, and if `Paper.lean` has any other declaration, in whatever namespace. Update the list by hand.
-/

open Lean Elab Command

/-- In the order of `Paper.lean`. -/
def statements : List Name :=
  [`thm_main, `read_value, `prop_sb, `thm_program, `thm_program_size, `lem_strict,
    `lem_trace, `cor_bits, `prop_oneread, `prop_atwriter, `prop_atwriter_program, `prop_nobound,
    `hist_subset, `thm_laws, `lem_nofirst, `cor_union, `prop_greatest, `prop_independent, `thm_tso, `thm_ra,
    `prop_lb, `prop_free, `cor_orders, `cor_manifold, `cor_atwriter, `prop_sphere, `subsets_euclidean,
    `cor_incomparable, `cor_nobound]

run_cmd do
  let env ← getEnv
  let expected := statements.map (`Paper ++ ·)
  if expected.isEmpty then throwError "the list is empty"
  unless expected.Nodup do throwError "the list has duplicates"
  for n in expected do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "{n} is not a theorem"
    | none => throwError "{n} is missing"
  let some paper := env.getModuleIdx? `Paper | throwError "Paper is not imported"
  let names := env.constants.fold (init := #[]) fun l n _ =>
    if env.getModuleIdxFor? n == some paper then l.push n else l
  for n in names do
    -- apart from the statements there are only auxiliary declarations that Lean made for them
    let user := privateToUserName n
    unless n ∈ expected || (user.isInternalDetail && expected.any fun m => m != user && m.isPrefixOf user) do
      throwError "{n} is not on the list"
    let bad := (← liftCoreM (collectAxioms n)).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless bad.isEmpty do throwError "{n} depends on {bad}"
  logInfo m!"{expected.length} statements, standard axioms only: {expected}"
