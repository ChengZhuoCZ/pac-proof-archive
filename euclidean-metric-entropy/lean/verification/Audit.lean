import CriticalEntropyFull
import Lean.Util.CollectAxioms

#print axioms CriticalEntropy.gap_energy_bound
#print axioms CriticalEntropy.variance_stability_at_unit_gap
#print axioms CenterCount.center_counting
#print axioms CriticalEntropy.high_mass_at_critical_scale
#print axioms CriticalEntropy.integerCover_of_highMass
#print axioms CriticalEntropy.integer_cover_at_critical_scale
#print axioms CriticalEntropy.single_log_upper
#print axioms CriticalEntropy.critical_cover_numbers
#print axioms CriticalEntropy.Cstar_ge_two
#print axioms CriticalEntropy.fixed_scale_finite_matching_at_paper_constant
#print axioms CriticalEntropy.fixed_lower_of_block_embeddings
#print axioms CriticalEntropy.fixed_scale_finite_matching
#print axioms CriticalEntropy.fixed_scale_entropy_remainder
#print axioms CriticalEntropy.fixed_threshold_matching
#print axioms CriticalEntropy.leastChainCover_exact
#print axioms CriticalEntropy.binary_chain_constant_ge_two
#print axioms CriticalEntropy.threshold_blockL2_integrable
#print axioms CriticalEntropy.fatDim_chain
#print axioms CriticalEntropy.closedCovers_least_chain
#print axioms CriticalEntropy.covers_one_of_fatDim_zero
#print axioms CriticalEntropy.blockSwitch_closed_cover_lower
#print axioms CriticalEntropy.fixed_threshold_lower
#print axioms CriticalEntropy.geometric_kernel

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
    (`CriticalEntropy.critical_cover_numbers, [`CriticalEntropy.single_log_upper, `CriticalEntropy.integer_cover_at_critical_scale, `CenterCount.center_counting, `CriticalEntropy.gap_energy_bound]),
    (`CriticalEntropy.Cstar_ge_two, [`CriticalEntropy.single_log_upper]),
    (`CriticalEntropy.fixed_scale_finite_matching, [`CriticalEntropy.fixed_scale_finite_matching_at_paper_constant]),
    (`CriticalEntropy.fixed_scale_finite_matching_at_paper_constant, [`CriticalEntropy.geometric_kernel, `CriticalEntropy.blockSwitch_closed_cover_lower]),
    (`CriticalEntropy.fixed_threshold_matching, [`CriticalEntropy.fixed_threshold_lower, `CriticalEntropy.fixed_lower_of_block_embeddings, `CriticalEntropy.blockSwitch_closed_cover_lower, `CriticalEntropy.geometric_kernel])]
  for (target, required) in checks do
    let (_, s) := ((CollectAxioms.collect target).run env).run {}
    for name in required do
      unless s.visited.contains name do
        throwError "{target} does not use {name}"
      logInfo m!"{target} uses {name}"
