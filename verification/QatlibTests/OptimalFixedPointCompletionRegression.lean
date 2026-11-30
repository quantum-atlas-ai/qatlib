/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPtSearch14.FixedPoint.YlcWordAuxiliary
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPointCore
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPointDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPointExtDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalWordConstruction
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalWordConstructionDefs
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.FinitePrecisionRefinedDefs
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPointExt
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPointRefined
public import Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPoint

@[expose] public section

open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.QueryComplexity.DegreeMethod.FixedPoint
open Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch
open Qatlib.Papers.FixedPtSearch14.FixedPoint.OrbitReflection

/-!
Strict regression consumer for the optimal-fixed-point construction.

This file is a strict regression consumer: it exercises the
*actual* interface built by
`Qatlib.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPointExt`:

* the Chebyshev response of the **actual** three-query word, on nontrivial
  and boundary good masses, together with its endpoints and the guarantee
  `P₃(λ) ≥ 1 − δ²` on the legal interval;
* the width relation `γ³ = δ·(4 − 3γ²)`;
* the paid-access word: the derived preparation / query / phase counts, the
  classical bit cost, and the fact that the accesses realise the public word;
* the effective finite-bit phase compiler and its angular error;
* the LCU PREPARE/SELECT consumer: the transported success probability, the
  conditional output direction, and the zero-good-mass failure.

Every consumer uses a concrete input; none of them is a `#check`, a `True`,
an empty type, or an externally supplied answer.  The axiom closure of the
consumed statements is recorded at the end of the file.

The final regression blocks also consume proofs of both general odd-length
bridges and the resulting uniform response for arbitrary preparations and
orthogonal marked projectors. The fixed definitions retain their original
conditional signatures; the unconditional proofs live in the development
layer.
-/
set_option autoImplicit false

open Matrix

namespace Tests.OptimalFixedPointCompletionRegression

/-! ## The response of the actual three-query word -/

/-- On a nontrivial input the squared failure probability of the actual
word is the squared Chebyshev response of Eq. (1). -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicFailureProb 1 (1 / 2) (1 / 4) =
    ((1 / 2) * Qatlib.Papers.FixedPtSearch14.FixedPoint.cheb 3 (Real.sqrt (1 - 1 / 4) / Qatlib.Papers.FixedPtSearch14.FixedPoint.ylcGamma 3 (1 / 2))) ^ 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_failure_prob (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The success probability of the actual word is the Chebyshev response. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 1 (1 / 2) (1 / 4) = Qatlib.Papers.FixedPtSearch14.FixedPoint.responseProb 3 (1 / 2) (1 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_success_prob (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The same statement at a second nontrivial good mass, on the other side
of the half-way point. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 1 (1 / 3) (3 / 4) = Qatlib.Papers.FixedPtSearch14.FixedPoint.responseProb 3 (1 / 3) (3 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_success_prob (1 / 3) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The endpoints: no good mass fails, and a fully good state succeeds. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 1 (1 / 2) 0 = 0 ∧ Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 1 (1 / 2) 1 = 1 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_endpoints (1 / 2) (by norm_num) (by norm_num)

/-- The width relation of the three-query word. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.l3WidthValue (1 / 2) = (1 / 2) * (4 - 3 * (Qatlib.Papers.FixedPtSearch14.FixedPoint.ylcGamma 3 (1 / 2)) ^ 2) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_width_identity (1 / 2) (by norm_num) (by norm_num)

/-- The guarantee of the three-query word on the legal interval: at the
lower end `λ = 1 − γ²` of the admissible interval. -/
example : 1 - (1 / 2) ^ 2 ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 1 (1 / 2)
    (1 - (Qatlib.Papers.FixedPtSearch14.FixedPoint.ylcGamma 3 (1 / 2)) ^ 2) := by
  have hw := Qatlib.Papers.FixedPtSearch14.FixedPoint.widthIdentity 3 (1 / 2) (by omega) (by norm_num)
  exact Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_guarantee (1 / 2) (1 - (Qatlib.Papers.FixedPtSearch14.FixedPoint.ylcGamma 3 (1 / 2)) ^ 2) (by norm_num) (by norm_num)
    (by norm_num) (by nlinarith [hw.1])

/-- The same guarantee at the upper end of the admissible interval. -/
example : 1 - (1 / 2) ^ 2 ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 1 (1 / 2) 1 := by
  have hw := Qatlib.Papers.FixedPtSearch14.FixedPoint.widthIdentity 3 (1 / 2) (by omega) (by norm_num)
  exact Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_guarantee (1 / 2) 1 (by norm_num) (by norm_num) (by nlinarith [hw.1])
    (by norm_num)

/-! ## The paid accesses are actual accesses -/

/-- Three generalized Grover iterates: six preparation accesses, six query
accesses, six public phase rotations, and `6·b` classical bits for them. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) = 6 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount_word]

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) = 6 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount_word]

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) = 6 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount_word]

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) = 6 * 20 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount_word]

/-- The derived counts agree with the frozen ledger. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPreparationCost 3 := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount_word]
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPreparationCost_eq]

example : Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicQueryCost 3 := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount_word]
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.publicQueryCost_eq]

/-- The degenerate empty word: no access at all. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 0 (1 / 2) 20) = 0 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 0 (1 / 2) 20) = 0 ∧
      Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 0 (1 / 2) 20) = 0 := by
  simp [Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount_word, Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount_word, Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount_word]

/-- The number of paid phase rotations is the number of public phases. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20) =
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.wordPhaseSequence 3 (1 / 2)).length := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount_word, Qatlib.Papers.FixedPtSearch14.FixedPoint.wordPhaseSequence_length]

/-- The accesses realise the public word: the matrix product of the access
word is the public word itself. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWordMatrix (1 / 4) (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 3 (1 / 2) 20)
    = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord 3 (1 / 2) (1 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWord_realizes_publicWord 3 (1 / 2) (1 / 4) 20

/-- The same at the empty word. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWordMatrix (1 / 4) (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 0 (1 / 2) 20)
    = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord 0 (1 / 2) (1 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWord_realizes_publicWord 0 (1 / 2) (1 / 4) 20

/-! ## The effective finite-bit phase compiler -/

/-- The compiler reads a real angle and returns a dyadic surrogate with the
stated angular error. -/
example : |Real.pi / 7 - Qatlib.Papers.FixedPtSearch14.FixedPoint.dyadicAngle 20 (Real.pi / 7)| ≤ Real.pi / (2:ℝ) ^ 20 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.dyadicAngle_error 20 (Real.pi / 7)

/-- The same at the degenerate one-bit precision. -/
example : |Real.pi / 7 - Qatlib.Papers.FixedPtSearch14.FixedPoint.dyadicAngle 1 (Real.pi / 7)| ≤ Real.pi / (2:ℝ) ^ 1 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.dyadicAngle_error 1 (Real.pi / 7)

/-! ## The LCU PREPARE/SELECT consumer -/

/-- The consumer sees exactly the success branch of the two-level word. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.lcuSuccessProb (0 : Fin 2) 3 (1 / 2) (1 / 4) = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 3 (1 / 2) (1 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_success_prob_eq_word (0 : Fin 2) 3 (1 / 2) (1 / 4)

/-- The conditional output of the success branch lies on the target ray. -/
example : ∃ c : ℂ, Qatlib.Papers.FixedPtSearch14.FixedPoint.lcuConditionalOutput (0 : Fin 2) 3 (1 / 2) (1 / 4)
    = c • Qatlib.Papers.FixedPtSearch14.FixedPoint.fiberTarget (0 : Fin 2) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_conditional_output_on_target_ray (0 : Fin 2) 3 (1 / 2) (1 / 4)

/-- With no good mass the consumer fails rather than succeeds. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.lcuSuccessProb (0 : Fin 2) 3 (1 / 2) 0 = 0 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_zero_good_mass_fails (0 : Fin 2) 3 (1 / 2)

/-! ## Axiom closure of the consumed statements -/

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_failure_prob
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_success_prob
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_endpoints
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_guarantee
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.l3_width_identity
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount_word
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount_word
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount_word
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount_word
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWord_realizes_publicWord
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.dyadicAngle_error
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_success_prob_eq_word
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_conditional_output_on_target_ray
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_zero_good_mass_fails

end Tests.OptimalFixedPointCompletionRegression

/-!
## Strict regression for the fixed-point continuation

The block below is a strict consumer of the fixed-point construction package.
It checks the uniform-word requirement on concrete data: one and the same
access word realises the public word for two different unknown amplitudes, and
the access ledger of that word is the same number for both.
-/
namespace QatlibTests.OptimalFixedPointCompletionRegression.Refined
open scoped BigOperators Classical

/-- **The same word serves two different unknown amplitudes.** -/
theorem toy_uniform_word :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWordMatrix (1 / 4 : ℝ) (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 2 (1 / 2) 4)
      = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord 2 (1 / 2) (1 / 4) ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWordMatrix (3 / 4 : ℝ) (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 2 (1 / 2) 4)
      = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord 2 (1 / 2) (3 / 4) := by
  exact ⟨Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWord_realizes_publicWord 2 (1 / 2) (1 / 4) 4,
    Qatlib.Papers.FixedPtSearch14.FixedPoint.accessWord_realizes_publicWord 2 (1 / 2) (3 / 4) 4⟩

/-- **The access ledger of the uniform word** is the same for every unknown
amplitude: `2l` preparations, `2l` queries, `2l` phase rotations and `2l · bits`
classical bits. -/
theorem toy_uniform_access_ledger :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 2 (1 / 2) 4) = 2 * 2 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 2 (1 / 2) 4) = 2 * 2 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 2 (1 / 2) 4) = 2 * 2 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount (Qatlib.Papers.FixedPtSearch14.FixedPoint.fixedPointAccessWord 2 (1 / 2) 4) = 2 * 2 * 4 := by
  exact ⟨Qatlib.Papers.FixedPtSearch14.FixedPoint.prepAccessCount_word 2 (1 / 2) 4, Qatlib.Papers.FixedPtSearch14.FixedPoint.queryAccessCount_word 2 (1 / 2) 4,
    Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseAccessCount_word 2 (1 / 2) 4, Qatlib.Papers.FixedPtSearch14.FixedPoint.phaseBitCount_word 2 (1 / 2) 4⟩

end QatlibTests.OptimalFixedPointCompletionRegression.Refined
namespace Tests.OptimalFixedPointPolynomialRegression


/-- The polynomial of one and the same public word is valid over the whole
interval of unknown good masses at once. -/
example (lam : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 4 (1 / 2) lam = lam *
      ‖(Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases 4 (1 / 2))).2.eval (lam : ℂ)‖ ^ 2 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb_polynomial 4 (1 / 2) lam hl hu

/-- The success event of the actual fiber consumer ties into the same
polynomial, with no success guarantee taken as a free assumption. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.lcuSuccessProb (0 : Fin 2) 2 (1 / 2) (1 / 4) = (1 / 4) *
    ‖(Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases 2 (1 / 2))).2.eval (1 / 4 : ℂ)‖ ^ 2 := by
  rw [Qatlib.Papers.FixedPtSearch14.FixedPoint.lcu_success_prob_eq_word]
  convert Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb_polynomial 2 (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    using 1
  norm_num

/-- The degree is bounded by the actual phase-table length, and δ is a real
number rather than a degenerate natural-number parameter. -/
example : (Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases 4 (1 / 2))).1.natDegree ≤ 4 ∧
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases 4 (1 / 2))).2.natDegree ≤ 4 := by
  simpa only [Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases_length] using Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials_degree (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases 4 (1 / 2))

/-- The success probability itself is a polynomial whose degree is at most the
actual word length 9. -/
example : (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessPolynomial 4 (1 / 2)).natDegree ≤ 9 :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessPolynomial_degree 4 (1 / 2)

example : (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessPolynomial 4 (1 / 2)).eval (1 / 4 : ℂ) =
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 4 (1 / 2) (1 / 4) : ℂ) := by
  convert Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessPolynomial_eval 4 (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    using 1
  norm_num

/-- Both endpoints allow arbitrary lengths and require no division by the
initial good/bad amplitude. -/
example (l : ℕ) : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb l (1 / 2) 0 = 0 ∧
    Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb l (1 / 2) 1 = 1 := Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_endpoints l (1 / 2)

/-- The empty word is still the actual prepared state. -/
example (lam : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 0 (1 / 2) lam = lam := by
  simpa [Qatlib.Papers.FixedPtSearch14.FixedPoint.publicPhases, Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials] using
    Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb_polynomial 0 (1 / 2) lam hl hu

/-- The three-term recurrence connects two actual SU(2) steps on a nonzero
mixed-amplitude instance. -/
example (zeta eta : ℝ) (a : QState (Fin 2)) :
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.su2A eta (4 / 5) (3 / 5) *ᵥ (Qatlib.Papers.FixedPtSearch14.FixedPoint.su2A zeta (4 / 5) (3 / 5) *ᵥ a)) 0 =
      (4 / 5 : ℂ) * (1 + Complex.exp (-(Complex.I * ((eta - zeta : ℝ) : ℂ)))) *
        (Qatlib.Papers.FixedPtSearch14.FixedPoint.su2A zeta (4 / 5) (3 / 5) *ᵥ a) 0 -
      Complex.exp (-(Complex.I * ((eta - zeta : ℝ) : ℂ))) * a 0 := by
  convert Qatlib.Papers.FixedPtSearch14.FixedPoint.su2A_continuant zeta eta (4 / 5) (3 / 5) (by norm_num) a using 1
  norm_num

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.fixed_point_word_run_eq_response_state
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials_degree
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.responsePolynomials_conservation
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.su2A_continuant
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessPolynomial_degree
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessPolynomial_eval

/-- The actual word of length five no longer needs the rearrangement or the
combinatorial identity as external assumptions. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 2 (1 / 2) (1 / 4) = Qatlib.Papers.FixedPtSearch14.FixedPoint.responseProb 5 (1 / 2) (1 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_success_response 2 (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The odd composite length nine consumes the same complete proof, without
assuming that every rotation orbit has size nine. -/
example : Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb 4 (1 / 3) (3 / 4) = Qatlib.Papers.FixedPtSearch14.FixedPoint.responseProb 9 (1 / 3) (3 / 4) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_success_response 4 (1 / 3) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A general interface for arbitrary lengths and continuous parameters, not
limited to low-degree examples. -/
example (l : ℕ) (delta lam : ℝ) (hd : 0 < delta) (hdu : delta < 1)
    (hl : 0 ≤ lam) (hu : lam ≤ 1) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb l delta lam = Qatlib.Papers.FixedPtSearch14.FixedPoint.responseProb (2 * l + 1) delta lam :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_success_response l delta lam hd hdu hl hu

/-- The word length is chosen from the public lower bound before the unknown
mass is seen, and a single choice serves the whole guarantee interval. -/
example (lam : ℝ) (hl : (1 / 8 : ℝ) ≤ lam) (hu : lam ≤ 1) :
    1 - (1 / 3 : ℝ) ^ 2 ≤ Qatlib.Papers.FixedPtSearch14.FixedPoint.publicSuccessProb (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicIterateCount (1 / 8) (1 / 3)) (1 / 3) lam :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_uniform_guarantee (1 / 8) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) lam hl hu

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.ylcBridgeRec_miracle_proved
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.ylcBridgeRec_rearrangement_proved
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_success_response
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.publicWord_uniform_guarantee

end Tests.OptimalFixedPointPolynomialRegression

namespace Tests.OptimalFixedPointMarkedSearchRegression


local notation "markedMass" => Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.goodMass

/-- One public choice holds simultaneously for all actual preparations and
projectors, and preserves the zero/full-mass endpoints. -/
example : ∃ l : ℕ, l = Qatlib.Papers.FixedPtSearch14.FixedPoint.publicIterateCount (1 / 8) (1 / 3) ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (A : Matrix J J ℂ) (seed : QState J)
      (P : Matrix J J ℂ), A ∈ Matrix.unitaryGroup J ℂ → Normalized seed →
        IsOrthogonalProjector P →
        let s := A *ᵥ seed
        let out := markedWordMatrix P s l (1 / 3) *ᵥ s
        ProjectiveBranchMass P true out =
            Qatlib.Papers.FixedPtSearch14.FixedPoint.responseProb (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicLength (1 / 8) (1 / 3)) (1 / 3) (markedMass P s) ∧
          ((1 / 8 : ℝ) ≤ markedMass P s → 1 - (1 / 3 : ℝ) ^ 2 ≤ ProjectiveBranchMass P true out) ∧
          (markedMass P s = 0 → ProjectiveBranchMass P true out = 0) ∧
          (markedMass P s = 1 → ProjectiveBranchMass P true out = 1) :=
  Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.complete_clause1 (1 / 8) (1 / 3) (by norm_num) (by norm_num) (by norm_num)

/-- A genuine Hadamard preparation with a single marked outcome, and an
initial Born mass of one half. -/
example (alpha : ℝ) :
    Qatlib.Papers.FixedPtSearch14.FixedPoint.fullStateReflection (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false) alpha =
      Hadamard * Qatlib.Papers.FixedPtSearch14.FixedPoint.fullStateReflection (Qatlib.Foundations.PureStateMath.Ket false) alpha * Hadamardᴴ :=
  prepared_reflection Hadamard (Qatlib.Foundations.PureStateMath.Ket false) hadamard_unitary alpha

private theorem hadamard_marked_mass :
    markedMass (Projector {true}) (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false) = (1 / 2 : ℝ) := by
  unfold Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.goodMass ProjectiveBranchMass
  change MeasureProb (ProjectiveBranch (Projector {true}) true (ApplyGate Hadamard (Qatlib.Foundations.PureStateMath.Ket false))) Finset.univ = (1 / 2 : ℝ)
  rw [applyGate_hadamard_ket_false, projectiveBranch_projector, measureProb_collapse]
  simp only [Finset.inter_univ, MeasureProb, Finset.sum_singleton, BornProb, Plus,
    hadamard_apply_false, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The non-degenerate full-space consumer derives the success lower bound
from the same execution; no success field is supplied from outside. -/
example : 1 - (1 / 3 : ℝ) ^ 2 ≤ ProjectiveBranchMass (Projector {true}) true
    (markedWordMatrix (Projector {true}) (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false)
      (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicIterateCount (1 / 2) (1 / 3)) (1 / 3) *ᵥ (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false)) := by
  have h := prepared_marked_search_complete Hadamard (Qatlib.Foundations.PureStateMath.Ket false) (Projector {true})
    hadamard_unitary (normalized_ket false) (projector_isOrthogonalProjector {true})
    (1 / 2) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hadamard_marked_mass])
  exact h.2.2

/-- The actual phase word of the same Hadamard consumer preserves
normalization. -/
example : Normalized (markedWordMatrix (Projector {true}) (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false)
    (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicIterateCount (1 / 2) (1 / 3)) (1 / 3) *ᵥ (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false)) := by
  have hs : Normalized (Hadamard *ᵥ Qatlib.Foundations.PureStateMath.Ket false) :=
    normalized_applyGate hadamard_unitary (normalized_ket false)
  exact normalized_applyGate
    (markedWord_unitary _ _ (projector_isOrthogonalProjector {true}) hs _ _) hs

/-- With a lower bound of one the empty word is used, and the fully marked
input still succeeds. -/
example : 1 - (1 / 3 : ℝ) ^ 2 ≤ ProjectiveBranchMass (Projector {true}) true
    (markedWordMatrix (Projector {true}) (Qatlib.Foundations.PureStateMath.Ket true)
      (Qatlib.Papers.FixedPtSearch14.FixedPoint.publicIterateCount 1 (1 / 3)) (1 / 3) *ᵥ Qatlib.Foundations.PureStateMath.Ket true) := by
  apply markedWord_uniform_guarantee _ _ (projector_isOrthogonalProjector {true})
    (normalized_ket true) 1 (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  change 1 ≤ MeasureProb (ProjectiveBranch (Projector {true}) true (Qatlib.Foundations.PureStateMath.Ket true)) Finset.univ
  rw [projectiveBranch_projector, measureProb_collapse, Finset.inter_univ]
  simp [MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket]

/-- At zero mass every length still fails; the endpoints need no division by
the initial good amplitude. -/
example (l : ℕ) : ProjectiveBranchMass (Projector {true}) true
    (markedWordMatrix (Projector {true}) (Qatlib.Foundations.PureStateMath.Ket false) l (1 / 3) *ᵥ Qatlib.Foundations.PureStateMath.Ket false) = 0 := by
  apply (markedWord_endpoints _ _ (projector_isOrthogonalProjector {true})
    (normalized_ket false) l (1 / 3)).1
  change MeasureProb (ProjectiveBranch (Projector {true}) true (Qatlib.Foundations.PureStateMath.Ket false)) Finset.univ = 0
  rw [projectiveBranch_projector, measureProb_collapse, Finset.inter_univ]
  simp [MeasureProb, BornProb, Qatlib.Foundations.PureStateMath.Ket]

#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.markedPhaseWord_frame
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.markedWord_unitary
#print axioms Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch.complete_clause1

end Tests.OptimalFixedPointMarkedSearchRegression
