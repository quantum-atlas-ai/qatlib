/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.PrimeOrderTest.Screening

set_option warningAsError true

open Qatlib.Concepts.PrimeOrderTest

example : preliminaryVerdict 0 = some false ∧ preliminaryVerdict 2 = some true ∧
    preliminaryVerdict 10 = some false ∧ preliminaryVerdict 9 = none := by decide

example : fermatPass (2 : ZMod 341) = true ∧ strongPass (2 : ZMod 341) = false := by
  decide +kernel

example : halfPowerPass (2 : ZMod 15) = false ∧ jacobiPass 15 2 = false := by
  decide +kernel

example : strongPass (8 : ZMod 65) = true ∧ strongPass (18 : ZMod 65) = true ∧
    strongPass ((8 : ZMod 65) * 18) = false := by
  decide +kernel

example :
    ((Finset.univ : Finset (Fin 9)).filter (fun a => Nat.Coprime a.val 9)).card = 6 ∧
    ((Finset.univ : Finset (Fin 9)).filter (fun a =>
      Nat.Coprime a.val 9 ∧ strongPass (a.val : ZMod 9) = true)).card = 2 := by
  decide +kernel

example {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : strongPass a = true :=
  strong_pass_prime ha
