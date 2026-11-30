/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.IntegerFourthRootSelector
public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.TensorPhaseLowerBound
public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.InterleavedSuzukiFactorization
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Trotter and Root-Selector Helpers

Checks the integer fourth-root selector on concrete inputs with its success inequality, the exact sixty-terms-per-recursion length of the interleaved fourth-order Suzuki word, and the phase-smallness implication from a bounded chord.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths
namespace QatlibTests.TrotterRegression
open Matrix
example : Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector.fastSelect 0 1 = ⟨1,0⟩ := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector.fastSelect 16 1 = ⟨2,2⟩ := by decide
example : Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector.fastSelect 17 1 = ⟨4,3⟩ := by decide
example (num den : ℕ) (hden : 0 < den) :
    num ≤ den*(Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector.select num den).segments^4 :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector.select_success num den hden
example (A B : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ) :
    (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved 3 A B) 1 0 r).length = 60*r := by
  simpa using Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved_fourth_order_visits 3 A B 0 r
example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved 0 A B) 1 1 3).length = 0 := by
  simpa using Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved_fourth_order_visits 0 A B 1 3
example (theta : ℝ) (h0 : 0≤theta) (hpi : theta≤Real.pi)
    (hc : 2*Real.sin (theta/2) ≤ 1/16) : theta ≤ 1/8 :=
  Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound.principal_phase_small_of_chord theta h0 hpi hc
end QatlibTests.TrotterRegression
