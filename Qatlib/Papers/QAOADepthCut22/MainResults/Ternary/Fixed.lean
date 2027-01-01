/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Segments
public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Transcript

meta import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Segments
meta import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Transcript
import Lean.Elab.Term

@[expose] public section

/-!
# Verified coefficient array for the printed inputs

The elaborator proposes a closed list of natural numbers. The equality
to the interval formula is then checked by kernel reduction. The same
checked array is shared by all lengths of the later scans.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Printed

open Checkpoint

/-- All rotation, damping and directed interaction factors as natural numbers. -/
def cached : Coefficients := by_elab
  return Lean.toExpr (coefficients table 11)

/-- Every coefficient agrees with the proven dyadic evaluation formula. -/
theorem cached_eq : cached = coefficients table 11 := by
  apply eq_of_beq
  decide +kernel

/-- All 11 rows satisfy the elementary function guards. -/
theorem guards : ∀ i : Fin 11, table.Valid i := by decide +kernel

/-- Beginning of a scan with t sites left after folding the root. -/
def segment (t : ℕ) := beginAt cached t

/-- A compact form of the required check for row t+1. -/
def Checked (t : ℕ) := table.Valid t ∧ table.Replays t (table.root t)

/-- Convert a checked saved record to a complete row verification. -/
theorem check {t : ℕ} (ht : t < 11)
    (h : table.Replays t (restore ((segment t).run t))) : Checked t :=
  ⟨guards ⟨t,ht⟩,checked cached_eq ht h⟩

end Printed

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
