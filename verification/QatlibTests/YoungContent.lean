/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SymGroupRep.YoungContent

open Qatlib.Foundations.SymGroupRep

example : (0, 2) ∈ rowDiagram 3 := by simp

example : (2, 0) ∈ (rowDiagram 3).transpose :=
  (first_col_mem_transpose_rowDiagram 2 3).2 (by decide)

example :
    characterVector (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ≠ 0 :=
  characterVector_ne_zero _

example :
    jucysMurphy (2 : Fin 3) * characterVector Equiv.Perm.sign =
      (-2 : ℤ) • characterVector Equiv.Perm.sign := by
  simpa [boxContent] using jucysMurphy_mul_sign (2 : Fin 3)
