/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QLinearODE17.EndToEnd.TerminalAmplification

set_option warningAsError true

namespace QatlibTests

open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QLinearODE17

example : terminalTrialCount 1 = 11 := by
  norm_num [terminalTrialCount]

example {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (seed : I)
    (marked : Finset I) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (hp : 1 / 121 ≤ MeasureProb (preparedAAState A seed) marked) :
    1 / 8 ≤ terminalReadoutSuccess A seed marked 11 := by
  simpa [terminalTrialCount] using
    (terminal_readout_success_ge A seed marked hA (g := 1) (by norm_num)
      (by simpa using hp))

example {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (seed : I)
    (marked : Finset I) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    preparedInputQueries (preparedAAWord seed 10) = 21 := by
  have h : 10 < terminalTrialCount 1 := by norm_num [terminalTrialCount]
  exact (terminal_readout_access A seed marked hA (by norm_num) h).2.2.1

end QatlibTests
