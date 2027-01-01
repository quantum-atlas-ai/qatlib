/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Selector

@[expose] public section

/-!
# A list implementation of the classical decision rule

Concrete arrays use explicit natural dimensions. Every comparison and
accumulation is on natural numbers. No enumeration of angle functions or
exact expectation oracle is needed when processing an existing table.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

variable {V : Type} {m l r p N : ℕ}

/-- Compute a score by evaluating a list of Boolean clauses once each. -/
def tally (C : Clauses V (Fin m)) (x : V → Bool) :=
  (List.ofFn fun i : Fin m => if C.sat i x then 1 else 0).sum

/-- Sum independent shots for the given row, using the explicit number of columns. -/
def rowTotal (C : Clauses V (Fin m)) (ω : Fin l → Fin r → V → Bool) (i : Fin l) :=
  (List.ofFn fun j => tally C (ω i j)).sum

/-- Return a row, a column and the corresponding string in a table of positive size. -/
def selectTable (hl : 0 < l) (hr : 0 < r) (C : Clauses V (Fin m))
    (ω : Fin l → Fin r → V → Bool) : Fin l × Fin r × (V → Bool) :=
  let i := bestIndex hl (rowTotal C ω)
  let j := bestIndex hr (fun j => tally C (ω i j))
  (i,j,ω i j)

/-- The finite list computation counts the same satisfied predicates. -/
theorem tally_eq (C : Clauses V (Fin m)) (x : V → Bool) : tally C x = hits C x := by
  simp only [tally,hits,List.sum_ofFn]

/-- Array and finite-sum row totals agree on a measured grid. -/
theorem rowTotal_eq (C : Clauses V (Fin m)) (ω : Data V p N r) :
    rowTotal C ω = total C ω := by
  funext i
  simp only [rowTotal,total,List.sum_ofFn,tally_eq]

/-- The executable array algorithm returns exactly the row, column and string
used by the joint accuracy theorem, including in ties. -/
theorem selectTable_eq (hr : 0 < r) (C : Clauses V (Fin m)) (ω : Data V p N r) :
    selectTable (row_pos p N) hr C ω = answer C hr ω := by
  simp only [selectTable,rowTotal_eq,tally_eq,answer,observed,shot,row]

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
