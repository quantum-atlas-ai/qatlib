/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AltOperator.QuditMix

set_option warningAsError true

open Qatlib.Concepts.AltOperator
open scoped Classical Matrix.Norms.Operator

example : oneHotWord (0 : Fin 2) 0 = true ∧ oneHotWord (0 : Fin 2) 1 = false := by decide

example (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    let e := binaryEncoding 3 2 (by decide)
    NormedSpace.exp (codeBlock e A 0) (e i) (e j) = NormedSpace.exp A i j := by
  dsimp only
  rw [code_block_exp]
  exact code_block_codeword _ _ _ _ _

example (A : Matrix (Fin 2) (Fin 2) ℂ) (b : OffCode (oneHotEncoding 2)) (i : Fin 2) :
    NormedSpace.exp (codeBlock (oneHotEncoding 2) A 0) b (oneHotEncoding 2 i) = 0 := by
  rw [code_block_exp]
  exact code_block_off_codeword _ _ _ _ _
