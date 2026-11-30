/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSpectralSums20

set_option warningAsError true

open Qatlib.Papers.QSpectralSums20

example (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian) (m : ℕ) {β : ℝ}
    (hβ : 0 < β)
    (h : ∀ i, β ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1) :
    |traceTaylor m A - logDet A| ≤ (1 - β) ^ m * |logDet A| :=
  traceTaylor_relative m A hA hβ h

example (m : ℕ) : 0 ≤ taylorLog m 1 - Real.log 1 :=
  (taylorLog_tail m zero_lt_one le_rfl).1
