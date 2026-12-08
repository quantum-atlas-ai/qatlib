/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TopoTherm23.MainResults.FisherOptimum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.TopoTherm23.MainResults

example (m x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    deriv (spectralFactor m) x = 0 ↔
      2 < x ∧ Real.exp x * (x - 2) = m * (x + 2) :=
  stationary_equation m x hm hx

example (m x : ℝ) (hm : 0 < m) (hx : 0 < x)
    (hprinted : Real.exp x * (2 - x) = m * (2 + x)) :
    deriv (spectralFactor m) x ≠ 0 :=
  printed_not_stationary m x hm hx hprinted

#print axioms factor_derivative
#print axioms stationary_equation
#print axioms printed_not_stationary
