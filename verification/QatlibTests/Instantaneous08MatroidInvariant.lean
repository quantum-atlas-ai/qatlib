/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Instantaneous08.MainResults.MatroidInvariant

/-! Strict ordinary-module consumer for binary matroid representation invariance. -/

open Qatlib.Papers.Instantaneous08

set_option warningAsError true in
example (P : Matrix (Fin 3) (Fin 2) (ZMod 2)) (Q : Matrix (Fin 3) (Fin 4) (ZMod 2))
    (h : sameMatroid P Q) (x y : ℤ) : codeWEP P x y = codeWEP Q x y :=
  codeWEP_matroid_invariant P Q h x y
