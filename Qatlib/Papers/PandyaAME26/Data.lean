/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Exact coefficients and six bipartitions for Pandya's AME(4,6) state

The table is from `data/psi_terms.json` at real-ame46 commit
`963316e5200950781d00bffe7ec22a6cb67d1435`, SHA-256
`5b1bbd89ee05e9ee45e3180de18a177476f21b1e77c23ec3467b6a33fff8646f`.
The parties are ordered a, b, c, d, with local indices 0 through 5.

[PandyaAME26], Section II, Equation (1) and Table 1.
[Paper, revision 2](https://arxiv.org/abs/2610.16673v2).
-/

@[expose] public section

namespace Qatlib.Papers.PandyaAME26

abbrev Level := Fin 6
abbrev Pair := Level × Level
abbrev BasisIndex := Pair × Pair

/-- The numerator of the amplitude at `((a,b),(c,d))`, in the basis `1, √2`. -/
def numerator (x : BasisIndex) : Zsqrtd 2 :=
  match x.1.1.val, x.1.2.val, x.2.1.val, x.2.2.val with
  | 0, 0, 1, 2 => ⟨-1, 0⟩
  | 0, 0, 2, 1 => ⟨1, 0⟩
  | 0, 1, 0, 2 => ⟨-1, 0⟩
  | 0, 1, 2, 0 => ⟨1, 0⟩
  | 0, 2, 0, 1 => ⟨-1, 0⟩
  | 0, 2, 1, 0 => ⟨1, 0⟩
  | 0, 3, 4, 4 => ⟨0, 1⟩
  | 0, 4, 5, 5 => ⟨0, 1⟩
  | 0, 5, 3, 3 => ⟨0, 1⟩
  | 1, 0, 0, 1 => ⟨-1, 0⟩
  | 1, 0, 1, 0 => ⟨-1, 0⟩
  | 1, 1, 0, 0 => ⟨1, 0⟩
  | 1, 1, 5, 4 => ⟨1, 0⟩
  | 1, 2, 3, 5 => ⟨1, 0⟩
  | 1, 2, 4, 3 => ⟨1, 0⟩
  | 1, 3, 1, 5 => ⟨-1, 0⟩
  | 1, 3, 3, 2 => ⟨-1, 0⟩
  | 1, 4, 2, 3 => ⟨-1, 0⟩
  | 1, 4, 4, 1 => ⟨1, 0⟩
  | 1, 5, 2, 4 => ⟨-1, 0⟩
  | 1, 5, 5, 2 => ⟨1, 0⟩
  | 2, 0, 0, 2 => ⟨1, 0⟩
  | 2, 0, 2, 0 => ⟨1, 0⟩
  | 2, 1, 3, 5 => ⟨-1, 0⟩
  | 2, 1, 4, 3 => ⟨1, 0⟩
  | 2, 2, 0, 0 => ⟨1, 0⟩
  | 2, 2, 5, 4 => ⟨-1, 0⟩
  | 2, 3, 2, 5 => ⟨-1, 0⟩
  | 2, 3, 3, 1 => ⟨1, 0⟩
  | 2, 4, 1, 3 => ⟨-1, 0⟩
  | 2, 4, 4, 2 => ⟨1, 0⟩
  | 2, 5, 1, 4 => ⟨1, 0⟩
  | 2, 5, 5, 1 => ⟨1, 0⟩
  | 3, 0, 3, 4 => ⟨0, 1⟩
  | 3, 1, 2, 3 => ⟨-1, 0⟩
  | 3, 1, 4, 1 => ⟨-1, 0⟩
  | 3, 2, 1, 3 => ⟨1, 0⟩
  | 3, 2, 4, 2 => ⟨1, 0⟩
  | 3, 3, 5, 0 => ⟨0, 1⟩
  | 3, 4, 1, 1 => ⟨-1, 0⟩
  | 3, 4, 2, 2 => ⟨1, 0⟩
  | 3, 5, 0, 5 => ⟨0, 1⟩
  | 4, 0, 5, 3 => ⟨0, 1⟩
  | 4, 1, 1, 5 => ⟨1, 0⟩
  | 4, 1, 3, 2 => ⟨-1, 0⟩
  | 4, 2, 2, 5 => ⟨1, 0⟩
  | 4, 2, 3, 1 => ⟨1, 0⟩
  | 4, 3, 1, 1 => ⟨1, 0⟩
  | 4, 3, 2, 2 => ⟨1, 0⟩
  | 4, 4, 0, 4 => ⟨0, 1⟩
  | 4, 5, 4, 0 => ⟨0, 1⟩
  | 5, 0, 4, 5 => ⟨0, 1⟩
  | 5, 1, 1, 4 => ⟨-1, 0⟩
  | 5, 1, 5, 1 => ⟨1, 0⟩
  | 5, 2, 2, 4 => ⟨1, 0⟩
  | 5, 2, 5, 2 => ⟨1, 0⟩
  | 5, 3, 0, 3 => ⟨0, 1⟩
  | 5, 4, 3, 0 => ⟨0, 1⟩
  | 5, 5, 1, 2 => ⟨1, 0⟩
  | 5, 5, 2, 1 => ⟨1, 0⟩
  | _, _, _, _ => 0

/-- The retained pair of parties. Both pairs in a cut use increasing party order. -/
inductive Retained
  | ab | ac | ad | bc | bd | cd
  deriving DecidableEq

/-- The other two parties, in increasing order. -/
def Retained.complement : Retained → Retained
  | .ab => .cd
  | .ac => .bd
  | .ad => .bc
  | .bc => .ad
  | .bd => .ac
  | .cd => .ab

/-- Insert the retained and traced coordinates back into the original a,b,c,d order. -/
def assemble (p : Retained) (x y : Pair) : BasisIndex :=
  match p with
  | .ab => (x, y)
  | .ac => ((x.1, y.1), (x.2, y.2))
  | .ad => ((x.1, y.1), (y.2, x.2))
  | .bc => ((y.1, x.1), (x.2, y.2))
  | .bd => ((y.1, x.1), (y.2, x.2))
  | .cd => (y, x)

/-- Swapping the sides of a cut preserves the original basis order. -/
theorem assemble_complement (p : Retained) (x y : Pair) :
    assemble p.complement x y = assemble p y x := by
  cases p <;> rfl

end Qatlib.Papers.PandyaAME26
