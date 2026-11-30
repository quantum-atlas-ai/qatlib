/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Entanglement.Separability.EntanglementBoundaryConsumers
public import Qatlib.Papers.QShannonWilde11.MainResults.Entanglement
public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.EntanglementEntropy

@[expose] public section

open Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Concepts.Entanglement.Separability.EntanglementBoundaryConsumers
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QShannonWilde11.MainResults

/-! Strict-consumer regression for the entanglement boundary results: a check
that the constructed outputs are actually consumed.

This file verifies the actual construction outputs: instances of the one-sided
dimension-one boundary on two genuine normalized states, the Kronecker-delta
behavior and label injectivity of the four Bell inner products, the third
component of `dimension_one_product_states_and_bell_family` (Bell entanglement, maximally mixed marginal, and
entropy values), merged with the entropy bounds of the existing maximally
entangled consumer `Qatlib.OpenQuestions.Mub6Maximum.ThreeBasis`, confirming
that the Bell entropy attains the two-sided logarithmic upper bound `log 2`
(the maximally entangled value). Import wiring is not evidence: every item
below is genuinely derived from the constructed results or the existing
consumers. -/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace Tests.EntanglementBoundariesRegression

open Qatlib.Concepts.Entanglement.Separability.EntanglementBoundaryConsumers (dimension_one_product_states_and_bell_family
  boundary_dim_one bell_inner bell_injective normalized_right_factor_of_left_one
  normalized_left_factor_of_right_one)

/-- Instance one: a genuine normalized superposition state on `Fin 1 × Fin 4` (rational amplitudes 3-4-5). -/
private def psiLeft : QState (Fin 1 × Fin 4) := fun p =>
  if p.2 = 0 then ((3 / 5 : ℝ) : ℂ) else if p.2 = 2 then ((4 / 5 : ℝ) : ℂ) else 0

private theorem normalized_psiLeft : Normalized psiLeft := by
  show ∑ i, ‖psiLeft i‖ ^ 2 = 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four]
  simp [psiLeft]
  norm_num

/-- Instance two: a genuine normalized superposition state on `Fin 4 × Fin 1`. -/
private def psiRight : QState (Fin 4 × Fin 1) := fun p =>
  if p.1 = 0 then ((3 / 5 : ℝ) : ℂ) else if p.1 = 2 then ((4 / 5 : ℝ) : ℂ) else 0

private theorem normalized_psiRight : Normalized psiRight := by
  show ∑ i, ‖psiRight i‖ ^ 2 = 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [Fin.sum_univ_one]
  simp [psiRight]
  norm_num

/-- Consumer one: instances of the one-sided dimension-one boundary theorem on
the two genuine normalized states: both are product states with Schmidt rank
exactly `1`. -/
private theorem boundary_instances :
    IsProductState psiLeft ∧ schmidtRank psiLeft = 1 ∧
      IsProductState psiRight ∧ schmidtRank psiRight = 1 := by
  obtain ⟨h1, h2⟩ := boundary_dim_one 1 4 (Or.inl rfl) psiLeft normalized_psiLeft
  obtain ⟨h3, h4⟩ := boundary_dim_one 4 1 (Or.inr rfl) psiRight normalized_psiRight
  exact ⟨h1, h2, h3, h4⟩

/-- Consumer two: the nontrivial factors of the one-sided dimension-one normalized states are automatically normalized (genuine amplitude vectors). -/
private theorem boundary_factor_instances :
    Normalized (fun j => psiLeft (0, j)) ∧ Normalized (fun i => psiRight (i, 0)) :=
  ⟨normalized_right_factor_of_left_one 4 psiLeft normalized_psiLeft,
    normalized_left_factor_of_right_one 4 psiRight normalized_psiRight⟩

/-- Consumer three: spot checks of the Kronecker-delta behavior of the four Bell inner products (diagonal entries and four off-diagonal pairs). -/
theorem bell_inner_instances :
    Qatlib.Foundations.PureStateMath.Inner (bell (false, false)) (bell (false, false)) = 1 ∧
    Qatlib.Foundations.PureStateMath.Inner (bell (false, false)) (bell (false, true)) = 0 ∧
    Qatlib.Foundations.PureStateMath.Inner (bell (false, false)) (bell (true, false)) = 0 ∧
    Qatlib.Foundations.PureStateMath.Inner (bell (false, false)) (bell (true, true)) = 0 ∧
    Qatlib.Foundations.PureStateMath.Inner (bell (false, true)) (bell (true, true)) = 0 ∧
    Qatlib.Foundations.PureStateMath.Inner (bell (true, false)) (bell (true, true)) = 0 ∧
    Qatlib.Foundations.PureStateMath.Inner (bell (true, true)) (bell (true, true)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [bell_inner]
  all_goals simp

/-- Consumer four: label injectivity — distinct labels give distinct Bell states. -/
theorem bell_distinct_instance : bell (false, false) ≠ bell (true, false) := by
  intro h
  have h' := bell_injective h
  simp at h'

/-- Consumer five: the third component of `dimension_one_product_states_and_bell_family` instantiated at the
concrete label `(true, true)`: normalized, entangled, Schmidt rank ≥ 2,
maximally mixed qubit marginal, and entropy `log 2`. -/
theorem frontier_bell_consumer :
    Normalized (bell (true, true)) ∧ IsEntangled (bell (true, true)) ∧
      2 ≤ schmidtRank (bell (true, true)) ∧
      PartialTrace (outerProduct (bell (true, true))) = (1 / 2 : ℂ) • (1 : Operator 2) ∧
      Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy (bell (true, true)) (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized (true, true)) = Real.log 2 :=
  dimension_one_product_states_and_bell_family.2.2 (true, true)

/-- Consumer six: merged with the existing maximally entangled consumer — the
entropy value is given both by `dimension_one_product_states_and_bell_family` in this file and by the existing
consumer `Qatlib.Papers.QShannonWilde11.MainResults.clause17_entropy_values`:
the Bell entropy attains the two-sided logarithmic upper bound `log 2`, the
maximally entangled value. -/
theorem bell_maximally_entangled_merged (s : Bool × Bool) :
    Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy (bell s) (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized s) = Real.log 2 ∧
      Qatlib.Concepts.UnbiasedBases.ThreeBasis.entropy (bell s) (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized s) ≤ Real.log 2 := by
  obtain ⟨-, hleD, hleE⟩ := Qatlib.Papers.QShannonWilde11.MainResults.clause17_entropy_values 2 2 (bell s) (Qatlib.Concepts.UnbiasedBases.ThreeBasis.bell_normalized s)
  exact ⟨(dimension_one_product_states_and_bell_family.2.2 s).2.2.2.2, hleD⟩

end Tests.EntanglementBoundariesRegression

end
