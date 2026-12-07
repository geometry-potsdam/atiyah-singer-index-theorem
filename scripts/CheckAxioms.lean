/-
Check the axioms used by every declaration of the `IndexTheory` library.

Run from the repository root after `lake build`:

    lake env lean -DmaxSynthPendingDepth=3 scripts/CheckAxioms.lean

Prints the number of declarations checked and every declaration that depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound` (in particular `sorryAx`), and fails if there
is one.
-/
import IndexTheory
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`IndexTheory).isPrefixOf mod do continue
    checked := checked + 1
    let axs ← liftCoreM <| collectAxioms n
    let extra := axs.toList.filter (· ∉ standard)
    unless extra.isEmpty do
      bad := bad.push (n, extra)
  logInfo m!"{checked} declarations of IndexTheory checked; {bad.size} use further axioms"
  for (n, axs) in bad do
    logError m!"{n} uses {axs}"
