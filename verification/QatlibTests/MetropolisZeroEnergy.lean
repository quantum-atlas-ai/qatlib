/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMetropolis11.GibbsMixing.ZeroEnergyMixing

set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QMetropolis11.AcceptanceCoin.PhaseEstimationPOVM
open Qatlib.Papers.QMetropolis11.GibbsMixing

example : qpeAmplitude 0 3 (5 : Fin (2 ^ 3)) = 0 := by
  rw [zeroEnergy_qpeAmplitude, ite_eq_right (by decide)]

example (A : Matrix (Reg 2) (Reg 2) ℂ) (hA : A.trace = 1) :
    zeroEnergyUpdate 2 3 1 1 1 A = (1 / 4 : ℂ) • (1 : Matrix (Reg 2) (Reg 2) ℂ) := by
  rw [zeroEnergyUpdate_uniform 2 3 1 1 A hA]
  norm_num
