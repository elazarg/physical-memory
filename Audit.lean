import Paper

/-!
Checks every theorem in `Paper.lean`: it must use no axioms besides the three standard ones, so in
particular no `sorry`. An empty list of theorems is an error.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n c =>
    if (`Paper).isPrefixOf n && !n.isInternal && c matches .thmInfo _ then acc.push n else acc
  if names.isEmpty then throwError "no statements to audit"
  for n in names.qsort Name.lt do
    let bad := (← liftCoreM (collectAxioms n)).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless bad.isEmpty do throwError "{n} depends on {bad}"
  logInfo m!"{names.size} statements, standard axioms only: {names.qsort Name.lt}"
