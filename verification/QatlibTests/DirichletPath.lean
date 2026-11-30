/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WaveEquation17.MainResults.DirichletPath
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix
open Qatlib.Papers.WaveEquation17.MainResults.DirichletPath

example : (incidence 1 1 * (incidence 1 1)ᴴ) 0 0 = 2 := by
  rw [incidence_gram]
  norm_num [laplacian]

example : Fintype.card (WaveIndex 3) = 7 := index_card 3
