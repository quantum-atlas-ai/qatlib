/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SymplecticMath.LieBasis

open Qatlib.Foundations.SymplecticMath
open scoped Matrix

example : IsInfinitesimalSymplectic
    (symplecticLieBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) := by
  apply (infinitesimalSymplectic_iff_exists_blocks _).mpr
  exact ⟨1, 0, 0, Matrix.transpose_zero, Matrix.transpose_zero, rfl⟩

example : Fintype.card (Fin (2 ^ 3) ⊕ Fin (2 ^ 3)) = 16 :=
  card_qubit_symplectic_indices 3
