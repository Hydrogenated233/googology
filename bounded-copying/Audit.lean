import BoundedCopying
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Report the main results and reject unexpected axioms anywhere in this library. -/
open Lean

#print axioms OrdinalAnalysis.Bounded.wellFounded
#print axioms OrdinalAnalysis.Bounded.local_wellFounded
#print axioms OrdinalAnalysis.Bounded.free_not_wellFounded
#print axioms OrdinalAnalysis.Father.wellFounded
#print axioms OrdinalAnalysis.Father.all_top
#print axioms OrdinalAnalysis.Father.MainDisplay.total
#print axioms OrdinalAnalysis.Father.start_byPositions
#print axioms OrdinalAnalysis.Father.fallback_rightmost
#print axioms OrdinalAnalysis.Father.MainDisplay.raw_shift
#print axioms OrdinalAnalysis.Father.mixed_wellFounded
#print axioms OrdinalAnalysis.Father.MainDisplay.mixed_total
#print axioms OrdinalAnalysis.Father.varying_not_wellFounded
#print axioms OrdinalAnalysis.Father.MainDisplay.varying_raw_not_wellFounded

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`BoundedCopying).isPrefixOf mod do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name} ({mod})"
    checked := checked + 1
  if checked == 0 then throwError "No BoundedCopying declarations found"
  logInfo m!"Checked {checked} imported declarations in BoundedCopying modules."
