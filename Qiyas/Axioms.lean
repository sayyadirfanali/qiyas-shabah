import Qiyas.Interface

/-! Fails the build if a listed theorem depends on `Classical.choice`. -/

open Lean Elab Command

/-- Fail if the theorem depends on `Classical.choice` -/
elab "#assert_no_choice " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms name
  if axioms.contains ``Classical.choice then
    throwError "{name} depends on Classical.choice"

#assert_no_choice Qiyas.naqd_dominance
#assert_no_choice Qiyas.exists_preferred
#assert_no_choice Qiyas.preferred_unique
#assert_no_choice Qiyas.preferred_transfer
#assert_no_choice Qiyas.arbitrary_of_zann
#assert_no_choice Qiyas.Slave.carrier_context_necessary
#assert_no_choice Qiyas.Slave.naqd_changes_zann
#assert_no_choice Qiyas.Slave.weighing_changes_zann
#assert_no_choice Qiyas.Witness.tie_both_zann
#assert_no_choice Qiyas.Colour.Green.green_not_white
#assert_no_choice Qiyas.Bile.Weighing.comparison_blocks_sweet
#assert_no_choice Qiyas.Slave.ownershipDialogue
