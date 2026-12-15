import HorizonFree
import Lean.Util.CollectAxioms

/-! Inspect every theorem and definition from this project, including private
helpers. Fail on a local axiom or any dependency beyond Lean's standard three. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut files : Nat := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`HorizonFree).isPrefixOf modName then
      files := files + 1
      for c in md.constants do
        if c.isAxiom then throwError "local axiom {c.name}"
        if c.isTheorem || c.isDefinition then
          checked := checked + 1
          let deps ← collectAxioms c.name
          for dep in deps do
            unless allowed.contains dep do throwError "{c.name} depends on {dep}"
  if checked == 0 then throwError "No project declarations encountered"
  logInfo m!"Checked {checked} theorem and definition declarations in {files} project modules."

#print axioms HorizonFree.Paper.theorem_1_2
#print axioms HorizonFree.Paper.corollary_1_4
#print axioms HorizonFree.Paper.mean_every_learner
#print axioms HorizonFree.Paper.cvar_every_learner
#print axioms HorizonFree.Observed.run_weight
#print axioms HorizonFree.Observed.compilePlan_surjective
#print axioms HorizonFree.Envelope.policy_guess
#print axioms HorizonFree.informed_dp
#print axioms HorizonFree.physical_base
#print axioms HorizonFree.physical_extra
#print axioms HorizonFree.adaptive
#print axioms HorizonFree.Paper.difficult
#print axioms HorizonFree.Run.conclude
#print axioms HorizonFree.Paper.mean_lower_bound
#print axioms HorizonFree.Paper.cvar_lower_bound
#print axioms HorizonFree.main_bound
#print axioms HorizonFree.cvar_bound
#print axioms HorizonFree.Kernel.cvar_kernel
#print axioms HorizonFree.Replay.bound
#print axioms HorizonFree.Comparator.bound
#print axioms HorizonFree.Clock.clock
#print axioms HorizonFree.Size.triple_log_powers
#print axioms HorizonFree.Separation.separation
