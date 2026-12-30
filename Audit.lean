module

import Paper
import PaperGeometry
import Notes
meta import Lean

/-!
Checks `Paper.lean`, `PaperGeometry.lean` and `Notes.lean` against lists of the statements that they must contain. Each must be a
theorem that is declared in the file itself, and must use no axioms besides the three standard ones, so in particular
no `sorry`. It is an error if a statement is missing or became an axiom, and if one of the files has any other
declaration, in whatever namespace. Update the lists by hand.
The library is checked too: no declaration of a module `PhysicalMemory.…` may use another axiom, so this includes
results that no statement needs, such as the checks of the definitions in flat space.
-/

meta section

open Lean Elab Command

/-- In the order of `Paper.lean`. -/
def statements : List Name :=
  [`crown_program, `cor_manifold, `cor_incomparable, `round_sphere, `thm_main, `read_value, `without_rest, `prop_sb, `thm_program, `thm_program_size, `crown_events,
    `lem_strict, `lem_trace, `cor_bits, `prop_oneread, `two_reads, `prop_atwriter, `prop_atwriter_program,
    `prop_nobound, `hist_subset, `thm_laws, `lem_nofirst, `cor_union, `prop_greatest, `prop_independent,
    `series_parallel, `thm_tso, `thm_ra, `message_passing, `prop_lb, `prop_free, `crown_order, `cor_orders,
    `complete_manifold, `cor_atwriter, `cor_atwriter_inclusion, `prop_sphere, `subsets_euclidean, `cor_nobound]

/-- In the order of `PaperGeometry.lean`. -/
def geometryStatements : List Name :=
  [`lem_strict, `lem_conformal, `lem_similar, `prop_dimension, `prop_support, `prop_local, `thm_allevents, `lem_chains,
    `prop_extension,
    `thm_criterion, `finite_maps, `lem_waveorder, `prop_magnify, `thm_collapse, `prop_variable,
    `thm_inclusion, `thm_main, `cor_equivalent, `thm_sphere, `thm_sphere_analytic, `lem_regular, `rem_local,
    `curvature_example, `closed_exists, `sphere_closed, `sphere_round]

/-- In the order of `Notes.lean`. -/
def noteStatements : List Name :=
  [`nine_writes, `nine_moving, `line_plane, `four_point_reads, `four_point_wait, `seven_reads,
    `tree_circle_plane, `seven_sites, `tree_four_point, `distance_profiles, `seven_classification, `seven_strict,
    `clock_changes, `steady, `eight, `eight_finals, `rotating_square,
    `nine_loop, `nine_loop_wait, `eight_orders, `eight_orders_wait, `orders_vs_finals,
    `finals_only, `strict_triangle, `ten_distances, `ten_round_trips, `longest_wait,
    `quadrilateral_tests, `flat_exclusions, `seventeen, `nineteen, `twenty_nine, `three_branches,
    `fixed_table, `fixed_landings, `symmetric_table, `one_read, `finite_trees, `tree_exclusion,
    `tree_replay, `post_pass, `three_values, `fourteen,
    `fixed_table_zero, `fixed_landings_zero, `symmetric_table_zero, `single_exception,
    `one_thread, `one_register, `two_by_two, `two_by_two_example, `mixed_roles,
    `finals_local, `one_read_final, `two_per_thread,
    `ratio_shared, `ratio_final, `ratio_disjoint, `recover_distances,
    `repeated_echo, `echo_placement, `rational_speed, `recover_speed,
    `all_views, `distinguish_dimensions, `two_sided_views, `hamming_orders, `hamming_outcomes,
    `circle_orders, `circle_triples, `circle_shi, `circle_grid,
    `circle_three_chains, `circle_three_reads, `circle_three_arrivals,
    `subset_obstruction, `thirty_five, `thirty_five_curved,
    `sphere_subset_obstruction, `forty, `forty_curved, `forty_sites, `local_replay, `forty_local,
    `six_spaces, `seventeen_sites, `fifty_five, `bend_comparisons, `bend_schedule, `bend_obstruction, `bend_branch,
    `curvature_models, `wait_circle, `wait_sphere, `wait_hyperbolic, `wait_ptolemy,
    `sectional_curvature, `positive_section, `negative_section, `wait_cubic, `round_local, `schur, `round_constant,
    `seventeen_two_paths, `seventeen_closed, `seventeen_loop,
    `nineteen_loop, `bend_comparison, `both_impossible, `wait_loop, `wait_flat_bound, `wait_negative_bound,
    `local_to_global, `cartan_hadamard, `seventeen_criterion, `nineteen_nonpositive,
    `wait_flat_criterion, `seventeen_wait,
    `local_to_global_below, `toponogov_zero, `bend_weighted_criterion, `bend_criterion,
    `twenty_nine_nonnegative, `both_flat_criterion, `flat_euclidean, `profiles_in_dimension_one,
    `both_impossible_classification,
    `cartan_hyperbolic, `hyperbolic_ptolemy, `wait_negative_criterion, `wait_cutoff, `wait_criterion,
    `max_section, `wait_small_comparison, `wait_cubic_upper, `wait_asymptotic,
    `round_order, `round_exclusion, `round_flat, `round_or_short_cut, `round_two_paths, `round_iff,
    `round_shorter, `round_pattern, `round_program, `round_at_writer,
    `knowledge_replay, `knowledge_more, `knowledge_four, `knowledge_two, `knowledge_formulas,
    `knowledge_iterated, `knowledge_commute, `knowledge_depth, `knowledge_depth_minimum, `knowledge_order,
    `knowledge_deterministic, `knowledge_coins, `knowledge_shared, `knowledge_network,
    `knowledge_sites, `knowledge_causal, `knowledge_uniform_sites, `knowledge_one_release,
    `knowledge_later, `knowledge_release_bound, `knowledge_many_dates, `knowledge_pool_metric,
    `knowledge_bit_cut, `knowledge_bit_order, `knowledge_bit_equality, `knowledge_bit_prices,
    `knowledge_local_spectrum, `knowledge_local_shorten, `knowledge_local_weighted, `knowledge_local_bound,
    `knowledge_local_odd, `knowledge_joint_moments]

def badAxioms (n : Name) : CommandElabM (Array Name) := do
  return (← liftCoreM (collectAxioms n)).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])

/-- The module and its namespace have the same name. -/
def audit (module : Name) (statements : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let expected := statements.map (module ++ ·)
  if expected.isEmpty then throwError "the list for {module} is empty"
  unless expected.Nodup do throwError "the list for {module} has duplicates"
  let some paper := env.getModuleIdx? module | throwError "{module} is not imported"
  for n in expected do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "{n} is not a theorem"
    | none => throwError "{n} is missing"
    unless env.getModuleIdxFor? n == some paper do throwError "{n} is not declared in {module}"
  let names := env.constants.fold (init := #[]) fun l n _ =>
    if env.getModuleIdxFor? n == some paper then l.push n else l
  for n in names do
    -- Apart from the statements there are only auxiliary declarations that Lean made for them. These have no position
    -- in the source file.
    unless n ∈ expected do
      let user := privateToUserName n
      unless user.isInternalDetail && expected.any fun m => m != user && m.isPrefixOf user do
        throwError "{n} is not on the list"
      if (← findDeclarationRangesCore? n).isSome then throwError "{n} is declared by hand and is not on the list"
    let bad ← badAxioms n
    unless bad.isEmpty do throwError "{n} depends on {bad}"
  logInfo m!"{expected.length} statements, standard axioms only: {expected}"

/-- All declarations of the modules below `root`. -/
def auditLibrary (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let isLib (i : ModuleIdx) : Bool := root.isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (init := #[]) fun l n _ =>
    if (env.getModuleIdxFor? n).any isLib then l.push n else l
  if names.isEmpty then throwError "{root} has no declarations"
  for n in names do
    let bad ← badAxioms n
    unless bad.isEmpty do throwError "{n} depends on {bad}"
  logInfo m!"{names.size} declarations of the library {root}, standard axioms only"

/-- Needed to load the source positions of imported declarations. -/
unsafe def allowInitializersUnsafe : IO Unit := enableInitializersExecution

@[implemented_by allowInitializersUnsafe]
def allowInitializers : IO Unit := pure ()

/-- Runs `act` with all declarations of the three files and the library, including the private ones and all proofs. As a
module this file imports only their public parts, where a theorem has no proof. -/
def withProofs (act : CommandElabM Unit) : CommandElabM Unit := do
  let env ← getEnv
  let imports : Array Import := #[{ module := `Paper }, { module := `PaperGeometry }, { module := `Notes }]
  allowInitializers
  setEnv (← importModules imports (← getOptions) (loadExts := true) (level := .private))
  try act finally setEnv env

run_cmd withProofs do
  audit `Paper statements
  audit `PaperGeometry geometryStatements
  audit `Notes noteStatements
  auditLibrary `PhysicalMemory
