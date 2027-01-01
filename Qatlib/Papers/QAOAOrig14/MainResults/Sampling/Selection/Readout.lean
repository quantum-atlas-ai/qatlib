/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Executable
public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Empirical

@[expose] public section

/-!
# Returning the integer coordinates of the chosen angle pair

The measurement table is accompanied by the grid label used in each
row. The tag lookup and the selected observation use the same index.
Calculating the real multiples of π is not part of the decision rule.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

open Optimization
variable {V : Type} {m l r p N : ℕ}

/-- Select the two integer coordinate vectors and their observed string
from a table with specified row labels. -/
def readGrid (hl : 0 < l) (hr : 0 < r) (labels : Fin l → Grid p N)
    (C : Clauses V (Fin m)) (ω : Fin l → Fin r → V → Bool) : Grid p N × (V → Bool) :=
  let result := selectTable hl hr C ω
  (labels result.1,result.2.2)

/-- The selected string has been observed in a row bearing the returned tag. -/
theorem readGrid_entry (hl : 0 < l) (hr : 0 < r) (labels : Fin l → Grid p N)
    (C : Clauses V (Fin m)) (ω : Fin l → Fin r → V → Bool) :
    ∃ i j, readGrid hl hr labels C ω = (labels i,ω i j) :=
  ⟨(selectTable hl hr C ω).1,(selectTable hl hr C ω).2.1,rfl⟩

/-- Under the physical sweep's row enumeration the measured grid pair
decodes to the selected angles and the same returned string. -/
theorem readGrid_eq (hr : 0 < r) (C : Clauses V (Fin m)) (ω : Data V p N r) :
    let result := readGrid (row_pos p N) hr (Fintype.equivFin (Grid p N)).symm C ω
    angles result.1 = picked C ω ∧ result.2 = observed C hr ω := by
  simp only [readGrid,selectTable_eq,answer,picked,setting,and_self]

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
