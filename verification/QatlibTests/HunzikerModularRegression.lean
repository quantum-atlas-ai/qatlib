/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HunzikerMeyer02.ModularReadout

set_option warningAsError true

open Qatlib.Papers.HunzikerMeyer02

example (hidden candidate : Fin 3 → Fin 3) :
    structuredReadout hidden candidate = if candidate = hidden then 1 else 0 :=
  structured_readout_exact (Or.inr (Or.inl rfl)) hidden candidate

example (hidden : Fin 2 → Fin 4) : structuredReadout hidden hidden = 1 := by
  simpa using structured_readout_exact (Or.inr (Or.inr rfl)) hidden hidden
