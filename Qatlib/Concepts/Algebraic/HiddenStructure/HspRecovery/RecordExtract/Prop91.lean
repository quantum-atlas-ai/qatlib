/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.RecordExtract.SummandExtractionDihe

@[expose] public section

/-!
# Regular summand extraction endpoint

The declaration `prop91_regular_summand_extraction` exports `SourceSummandExtraction` from the
regular difference-gate construction. This packages unitary transport of diagonal subgroup
invariance to invariance on the right factor. See [Kuperberg2005] for the mathematical
background.

## Main statements

* `prop91_regular_summand_extraction`: the regular summand extraction statement.

## References

* [Kuperberg, 2005][Kuperberg2005]
-/

set_option autoImplicit false

namespace Qatlib.Concepts.HspRecovery.RecordExtract.Prop91

open Qatlib.Concepts.HspRecovery.RecordExtract

/-- The regular difference gate satisfies `SourceSummandExtraction`, including unitarity and
transport of subgroup-invariant density matrices [Kuperberg2005]. -/
theorem prop91_regular_summand_extraction : SourceSummandExtraction :=
  sourceSummandExtraction

end Qatlib.Concepts.HspRecovery.RecordExtract.Prop91
