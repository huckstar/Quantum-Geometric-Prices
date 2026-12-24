import NL
import Lean.Util.CollectAxioms

open GP.Nonlinear
#check Publication.phase
#check Publication.pmf
#check Publication.price_tv
#check Publication.price_program
#check Publication.price_cover
#check Publication.price_rate
#check Publication.price_randomized
#check Publication.price_variable
#check packing_ten_bits
#check SquareRoot.Coverage
#check SquareRoot.price_tv
#print axioms SquareRoot.price_tv
#print axioms Publication.price_tv
#print axioms Publication.price_program
#print axioms Publication.price_net
#print axioms Publication.price_cover
#print axioms Publication.price_rate
#print axioms Publication.price_randomized
#print axioms Publication.price_variable
#print axioms Publication.pmf_normalized
#print axioms Publication.card_input
#print axioms packing_ten_bits
#print axioms nonlinear_price
#print axioms offsets_good
#print axioms drawCore_uniform
#print axioms tensor_list_bound
#print axioms cubic_moments

open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut files : NameSet := {}
  for (nm, info) in env.constants do
    let some idx := env.getModuleIdxFor? nm | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`NL).isPrefixOf mod do continue
    files := files.insert mod
    if info.isTheorem then
      seen := seen.push nm
  let (_, state) := ((seen.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do throwError "Unexpected dependency {a}"
  unless files.toList.length == 46 do throwError "Expected 46 contributing modules"
  logInfo m!"Checked {seen.size} theorem declarations (including compiler-generated ones) in {files.toList.length} contributing modules. Combined axioms {state.axioms}"
