/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.ConvergentFacts
public import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.GramDimension
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.ProductSeedFibers
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Finite Order Recovery Fixtures

Concrete fixtures for continued-fraction order recovery: denominator lists are computed by the actual finite filter, a passing multiple that is the wrong order is rejected, and seed-fiber cardinalities of the product law are counted exactly.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.DouRecoveryRegression
open Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery
open scoped BigOperators
example : Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.cfDenoms 3 16 = [5,16] := by decide
example : Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.cfDenoms 5 16 = [3,16] := by decide
example : Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.cfDenoms 0 16 = [] := Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.cfDenoms_zero 16
-- A passing multiple can be the wrong order: all four fixtures run the actual finite filter.
example : (Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.d2bCandSet 6 [5,16] 35).min' (by decide) = 30 := by decide
example : (Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.d2bCandSet 6 [3,16] 35).min' (by decide) = 6 := by decide
example : (Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.d2bCandSet 6 [8] 35).min' (by decide) = 24 := by decide
example : Qatlib.Concepts.HspRecovery.CfOrder.FiniteOrderRecovery.d2bCandSet 6 [] 35 = ∅ := by decide
example : Fintype.card {y : Fin 2 → Finset (Fin 4) // ∀ i, (y i).card = 2} = 36 := by
  have h := Qatlib.Concepts.MonteCarloMean.FinDistBounds.ProductSeedFibers.cbd_secret_fiber_card 2 2 (fun _ => 2)
  norm_num at h
  exact h
example : Fintype.card {y : Fin 0 → Finset (Fin 4) // ∀ i, (y i).card = 2} = 1 := by
  simp
example : Nat.log2 3 = 1 ∧ ¬3 ≤ 2^1 := by decide
end QatlibTests.DouRecoveryRegression
