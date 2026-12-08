/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.Util.FoldConsts

public meta section

/-!
# Cross-paper proof value checks

The regressions inspect imported theorem values and check their transitive
axiom dependencies against the repository whitelist.
-/

set_option autoImplicit false

namespace QatlibTests.CrossPaper

open Lean Elab Command

/-- Check that a public theorem's proof value uses the cited theorem, and audit both
endpoints' transitive axiom dependencies. -/
def checkProofValue (consumer producer : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless (env.setExporting true).contains consumer do
    throwError "{consumer} is not public"
  let some (.thmInfo thm) := (env.setExporting false).find? consumer
    | throwError "{consumer} has no imported theorem value"
  unless thm.value.getUsedConstants.contains producer do
    throwError "the proof value of {consumer} does not use {producer}"
  logInfo m!"{consumer} → {producer}"
  for name in [consumer, producer] do
    let axioms ← collectAxioms name
    unless axioms.all (fun axiomName => [`propext, `Classical.choice, `Quot.sound].contains axiomName) do
      throwError "{name} has unexpected axioms {axioms}"
    logInfo m!"{name} axioms {axioms}"

end QatlibTests.CrossPaper
