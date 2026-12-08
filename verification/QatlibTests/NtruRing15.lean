/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NtruRing15.CyclicRing.Monomials

open Qatlib.Papers.NtruRing15

example : cyclicX 8 3 ^ 2 * cyclicX 8 3 ^ 2 = cyclicX 8 3 := by
  simpa using cyclic_monomial_mul 8 3 2 2

example : cyclicX 8 3 ^ 2 * cyclicX 8 3 = 1 := by
  simpa using cyclic_monomial_mul 8 3 2 1
