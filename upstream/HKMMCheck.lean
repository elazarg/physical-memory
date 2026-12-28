module

import all HKMM
meta import Lean

open Lean Elab Command

run_cmd do
  for name in [``PseudoRiemannian.TimeOrientation.hkmm, ``PseudoRiemannian.TimeOrientation.hkmm_timecone] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "{name} is not a theorem"
    let axioms ← liftCoreM (collectAxioms name)
    for ax in axioms do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
