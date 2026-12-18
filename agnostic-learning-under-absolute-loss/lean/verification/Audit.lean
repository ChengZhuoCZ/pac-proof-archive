import AbsolutePaper
import Lean.Util.CollectAxioms

#print axioms AbsolutePAC.Risk.deterministic_absolute_learning
#print axioms AbsolutePAC.Risk.randomized_absolute_learning
#print axioms AbsolutePAC.Risk.deterministic_absolute_sample_size
#print axioms AbsolutePAC.Risk.randomized_absolute_sample_size
#print axioms AbsolutePAC.Lower.deterministic_label_sample_complexity_lower
#print axioms AbsolutePAC.Lower.familyShatters_iff_listFatShatters
#print axioms AbsolutePAC.endpoints_attain_width
#print axioms AbsolutePAC.bounded_minimax_value
#print axioms AbsolutePAC.randomized_worstcase_ge_width
#print axioms AbsolutePAC.abs_clipPrediction_le
#print axioms AbsolutePAC.clipPrediction_preserves_leaveOneOut
#print axioms AbsolutePAC.abs_decomposition_clipped_label
#print axioms AbsolutePAC.Risk.measurable_deterministicLearner
#print axioms AbsolutePAC.Risk.measurable_randomizedLearner
#print axioms AbsolutePAC.Risk.deterministicLearner_bounded
#print axioms AbsolutePAC.Risk.randomizedLearner_bounded
#print axioms AbsolutePAC.Risk.measurePreserving_actualTraining
#print axioms AbsolutePAC.Risk.measurable_randomizedRisk
#print axioms AbsolutePAC.Risk.measurable_randomized_training
#print axioms AbsolutePAC.Partial.partial_rademacher_logFree
#print axioms AbsolutePAC.Lower.hardFamily_exact
#print axioms AbsolutePAC.Lower.finite_seed_reduction

#print axioms AbsolutePAC.Threshold.rademacher_width_single_scale
#print axioms AbsolutePAC.Risk.randomized_population_mgf
#print axioms AbsolutePAC.Risk.deterministic_population_mgf

open Lean in
run_cmd do
  let env ← getEnv
  let modules := (include_str "Modules.txt").splitOn "\n" |>.filter (· != "")
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut theoremCount : Nat := 0
  let mut aux : Nat := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod.toName
      | throwError "Missing project module {mod}"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      -- Code generation adds unsafe auxiliary constants. Never use these as
      -- proof roots. All dependencies reached from safe constants are checked.
      if ci.isUnsafe then
        if let .axiomInfo _ := ci then
          unless (ci.name.toString.splitOn "_spec_").length > 1 ||
                 (ci.name.toString.splitOn "_elambda_").length > 1 do
            throwError "Unexpected unsafe auxiliary {ci.name}"
          aux := aux + 1
        continue
      if let .axiomInfo _ := ci then
        throwError "Local axiom {ci.name}"
      if let .thmInfo _ := ci then
        theoremCount := theoremCount + 1
      roots := roots.push ci.name
  if theoremCount == 0 then throwError "No theorems in the module list"
  let walk : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (walk.run env).run {}
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError "Unexpected transitive axiom {ax}"
  logInfo m!"Checked {modules.length} modules, {roots.size} safe declarations, {theoremCount} theorem declarations. Code generation produced {aux} unsafe axiom records. Transitive axioms {state.axioms}"

-- Verify named proof dependencies using the kernel environment.
open Lean in
run_cmd do
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (`AbsolutePAC.Risk.deterministic_absolute_sample_size, [`AbsolutePAC.Risk.deterministic_absolute_learning, `AbsolutePAC.Risk.deterministic_population_mgf]),
    (`AbsolutePAC.Risk.randomized_absolute_sample_size, [`AbsolutePAC.Risk.randomized_absolute_learning, `AbsolutePAC.Risk.randomized_population_mgf, `AbsolutePAC.Risk.measurePreserving_actualTraining, `AbsolutePAC.Threshold.rademacher_width_single_scale]),
    (`AbsolutePAC.Lower.deterministic_label_sample_complexity_lower, [`AbsolutePAC.Lower.hardFamily_exact, `AbsolutePAC.Lower.finite_seed_reduction, `AbsolutePAC.Lower.hardPAC_lower])]
  for (target, required) in checks do
    let (_, s) := ((CollectAxioms.collect target).run env).run {}
    for name in required do
      unless s.visited.contains name do
        throwError "{target} does not use {name}"
      logInfo m!"{target} uses {name}"
