/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DivergChaos12.MainResults.PolynomialProxies

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix
open Qatlib.Papers.DivergChaos12.MainResults

namespace QatlibTests.DivergChaos12

/-- With the same pulse counts and frequency weights, the printed quadratic term
cannot introduce a nonzero Fourier bin at which the printed linear signal vanishes. -/
theorem no_new_frequency {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (index : κ → ℕ) (weight : κ → ℂ) (F K Kp P : Matrix ι ι ℂ)
    (hF : Fᴴ * F = 1) (hK : Kᴴ * K = 1) (hKp : Kpᴴ * Kp = 1) (hP : P * P = P) :
    Complex.normSq (∑ k, weight k *
      quadraticProxy (pulseOrbit (F * K) P (index k)) (pulseOrbit (F * Kp) P (index k))) = 0 ↔
    Complex.normSq (∑ k, weight k *
      linearProxy (pulseOrbit (F * K) P (index k)) (pulseOrbit (F * Kp) P (index k))) = 0 := by
  rw [common_pulse_window_power index weight F K Kp P hF hK hKp hP, mul_eq_zero]
  norm_num

/-- A normalized finite-dimensional realization of Eq. (15) never reaches
the ordinate two under the printed Eq. (18). -/
theorem source_quadratic_lt_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F K Kp P : Matrix ι ι ℂ) (hF : Fᴴ * F = 1) (hK : Kᴴ * K = 1) (hKp : Kpᴴ * Kp = 1)
    (hP : P.IsHermitian) (hPP : P * P = P) (htr : P.trace = 1) (n : ℕ) :
    (quadraticProxy (pulseOrbit (F * K) P n) (pulseOrbit (F * Kp) P n)).re < 2 :=
  lt_of_le_of_lt (common_pulse_orbit_range F K Kp P hF hK hKp hP hPP htr n).2 (by norm_num)

end QatlibTests.DivergChaos12
