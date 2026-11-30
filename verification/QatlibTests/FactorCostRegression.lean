/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PostQuantumRSA.FactorCost

set_option warningAsError true

open Qatlib.Papers.PostQuantumRSA

example (c : ℝ) (hc : 0 < c) : Real.sqrt 2 ≤ c + 1 / (2 * c) :=
  classical_exponent_minimum c hc

example (c : ℝ) (hc : 0 < c) : 1 ≤ c + 1 / (4 * c) :=
  quantum_exponent_minimum c hc

example (scale q b : ℝ) (hs : 1 ≤ scale) (hq : q ≤ b) (hb : 0 ≤ b) :
    q * scale ≤ b * scale ^ Real.sqrt 2 :=
  optimized_charged_work_le scale q b hs hq hb
