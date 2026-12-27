import ErdosHajnal
import Lean.Util.CollectAxioms

/-! Lists the axioms used by the main results and checks every theorem of the project.
Run with `lake env lean Audit.lean`. -/

#print axioms ErdosHajnal.theorem_1_2
#print axioms ErdosHajnal.conjecture_1_1_false
#print axioms ErdosHajnal.rotation_fails
#print axioms ErdosHajnal.rotation_fails_compl
#print axioms ErdosHajnal.corollary_1_3_cycles
#print axioms ErdosHajnal.corollary_1_3_trees
#print axioms ErdosHajnal.no_polynomial_bound
#print axioms ErdosHajnal.six_cycle_no_rotation
#print axioms ErdosHajnal.six_cycle_and_S222
#print axioms ErdosHajnal.six_cycle_fails
#print axioms ErdosHajnal.S222_fails

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut used : NameSet := {}
  for (n, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let source := env.header.moduleNames[i.toNat]!
    unless [`ErdosHajnal, `LongHoles, `Six].any (·.isPrefixOf source) do continue
    if let .axiomInfo _ := info then throwError m!"Local axiom {n}"
    if let .thmInfo _ := info then
      count := count + 1
      for ax in ← collectAxioms n do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError m!"Unexpected axiom {ax} in {n}"
        used := used.insert ax
  unless count > 0 do throwError "Missing project declarations"
  IO.println s!"Checked {count} theorems of the project."
  IO.println s!"Axioms used: {used.toList}"
