/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PathIntegral24.MemoryCutoff

set_option warningAsError true

open Qatlib.Papers.PathIntegral24
open scoped BigOperators

example (term : Fin 3 → Fin 3 → ℂ) :
    influence 2 term = influence 1 term * Complex.exp (tailExponent 1 term) :=
  influence_eq_mul_tail (steps := 2) 1 term

example (weight full truncated : Path Bool 1 → ℂ) (ε : ℝ)
    (h : ∀ p, ‖full p - truncated p‖ ≤ ε) :
    ‖endpointSum (false, true) weight full - endpointSum (false, true) weight truncated‖ ≤
      (∑ p, if p (Fin.last 1) = (false, true) then ‖weight p‖ else 0) * ε :=
  endpoint_error_le (false, true) weight full truncated ε h
