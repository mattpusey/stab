import Stab

/-!
Check that no declaration of the project depends on `sorry` or on any axiom other than Lean's
standard three. Run with `lake env lean scripts/AxiomAudit.lean` after `lake build`.
-/

open Lean Elab Command

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (fun acc c _ => if (`Stab).isPrefixOf c then acc.push c else acc) (#[] : Array Name)
  for c in names do
    n := n + 1
    let axs ← liftCoreM (collectAxioms c)
    let extra := axs.filter (fun a => !allowed.contains a)
    if !extra.isEmpty then bad := bad.push (c, extra)
  logInfo m!"audited {n} declarations in namespace Stab; {bad.size} use non-standard axioms"
  for (c, e) in bad do logInfo m!"{c}: {e}"

#audit_axioms
#print axioms Stab.QuasiModel.exists_gross
#print axioms Stab.QuasiModel.eq_gross_of_isNonneg
#print axioms Stab.QuasiModel.not_isNonneg_of_even
#print axioms Stab.RegisterModel.exists_gross
#print axioms Stab.RegisterModel.eq_gross_of_isNonneg
#print axioms Stab.RegisterModel.not_isNonneg_of_even
#print axioms Stab.QuasiModel.existsUnique_frameRep
#print axioms Stab.RegisterModel.existsUnique_frameRep
