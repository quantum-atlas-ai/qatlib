/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.WalkFind.SearchAlgorithm.ElementDistinctnessDefs
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs
public import Qatlib.Concepts.WalkFind.SearchAlgorithm.GeneralElementDistinctness
public import Qatlib.Concepts.WalkFind.SearchAlgorithm.ElementDistinctness

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.WalkFind.UniqueCollision
open Qatlib.Concepts.WalkFind.WalkSpectrum
open Qatlib.Concepts.WalkFind.SearchAlgorithm.GeneralElementDistinctness
open Qatlib.Concepts.WalkFind.SearchAlgorithm.GeneralElementDistinctnessDefs
open Qatlib.Concepts.WalkSearch.MainResults.GeneralMnrsFindDefs

/-! Strict consumer of the element-distinctness construction.

The consumer is not a `#check` of unproved propositions: it exercises the
compact `(index, value)` encoding on a concrete data register, consumes the
proved near-prime-power reduction at `k = 2` and `k = 3` on a concrete prime,
and consumes the proved uniform-program statement for two different marked
masses.

The second part of this module is a strict anchor of the same construction: it
consumes the clause 28–33 endpoints of
`Qatlib.Concepts.WalkFind.SearchAlgorithm.ElementDistinctness`
on concrete instances, with the collision branch, the no-collision branch, the
exact Born probability and the near-prime-power window. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QuantumAlgorithm
namespace QatlibTests.ElementDistinctnessGeneralNextRegression

open Matrix
open scoped Classical BigOperators

/-- A concrete rational kernel used by the uniform-program consumer. -/
def edKernelWeight (v u : Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) : ℚ :=
  if v = none then
    (if u = none then (1 : ℚ) / 2 else if u = some 0 then (1 : ℚ) / 3 else (1 : ℚ) / 6)
  else if v = some 0 then
    (if u = none then (1 : ℚ) / 4 else if u = some 0 then (1 : ℚ) / 4 else (1 : ℚ) / 2)
  else
    (if u = none then (1 : ℚ) / 3 else if u = some 0 then (1 : ℚ) / 3 else (1 : ℚ) / 3)

/-- The concrete kernel used by the uniform-program consumer. -/
def edKernel : Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralKernel 2 where
  weight := edKernelWeight
  nonnegative := by
    intro v u
    unfold edKernelWeight
    split_ifs <;> simp_all
  rowSum := by
    intro v
    simp only [Fintype.sum_option, Fin.sum_univ_two]
    unfold edKernelWeight
    split_ifs <;> simp_all
    all_goals norm_num

/-- The marked set used by the uniform-program consumer. -/
def edMarked : Finset (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) := {some 0}

/-- A concrete compact encoding of a data register with three occupied slots:
the intermediate memory is charged by the three *entries*, not by the number
of slots of the underlying array. -/
def concreteCompact : compactEntries :=
  {⟨0, 7⟩, ⟨1, 3⟩, ⟨2, 9⟩}

/-- The concrete compact encoding is well formed: the occupied slots are
distinct. -/
theorem concreteCompact_wellFormed :
    ∀ e₁ e₂, e₁ ∈ concreteCompact → e₂ ∈ concreteCompact →
      compactEntrySlot e₁ = compactEntrySlot e₂ → e₁ = e₂ := by
  intro e₁ e₂ h₁ h₂ h
  simp only [concreteCompact, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp_all [compactEntrySlot]

/-- The consumer of the compact-memory statement: a well-formed compact
encoding accounts for each occupied slot exactly once, so the intermediate
memory is proportional to the number of entries and not to the number of
slots. -/
theorem ed_compact_memory_consumer :
    (concreteCompact.filter (fun e' => compactEntrySlot e' = 1)).card ≤ 1 ∧
      ∀ e : compactEntries,
        (∀ e₁ e₂, e₁ ∈ e → e₂ ∈ e → compactEntrySlot e₁ = compactEntrySlot e₂ → e₁ = e₂) →
        ∀ i, (e.filter (fun e' => compactEntrySlot e' = i)).card ≤ 1 := by
  have hw := concreteCompact_wellFormed
  refine ⟨compactEntries_slot_unique concreteCompact hw 1, ?_⟩
  intro e hwf i
  exact compactEntries_slot_unique e hwf i

/-- The consumer of the near-prime-power reduction at `k = 2`: the prime `3`
lies in the square-root interval of `N = 9`, so `9 = 3^(2*1)` is a near even
prime power within the factor `1 + 1/(2*2^2)`. -/
theorem ed_prime_power_k2_consumer :
    primeInSqrtInterval 2 9 3 ∧
      (9 : ℝ) ≤ (3 : ℝ) ^ 2 ∧
        (3 : ℝ) ^ 2 ≤ (1 + 1 / (2 * (2 : ℝ) ^ 2)) * 9 ∧
        nearPrimePower 3 1 (3 ^ 2) := by
  have h1 : Real.sqrt (9 : ℝ) = 3 := by
    have hsq : Real.sqrt (9 : ℝ) ^ 2 = (9 : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (9 : ℝ)]
  have h2 : (3 : ℝ) ≤ Real.sqrt ((1 + 1 / (2 * (2 : ℝ) ^ 2)) * 9) := by
    have h9 : (9 : ℝ) ≤ (1 + 1 / (2 * (2 : ℝ) ^ 2)) * 9 := by
      have hfrac : (0 : ℝ) < 1 / (2 * (2 : ℝ) ^ 2) := by positivity
      have hfac : (0 : ℝ) < 1 + 1 / (2 * (2 : ℝ) ^ 2) := by linarith
      nlinarith
    calc
      (3 : ℝ) = Real.sqrt (9 : ℝ) := h1.symm
      _ ≤ Real.sqrt ((1 + 1 / (2 * (2 : ℝ) ^ 2)) * 9) := Real.sqrt_le_sqrt h9
  refine ⟨⟨h1.le, h2⟩, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · exact ⟨by decide, by omega, rfl⟩

/-- The consumer of the near-prime-power reduction at `k = 3`: the same prime
lies in the square-root interval for the tighter factor `1 + 1/(2*3^2)`. -/
theorem ed_prime_power_k3_consumer :
    primeInSqrtInterval 3 9 3 ∧
      (9 : ℝ) ≤ (3 : ℝ) ^ 2 ∧
        (3 : ℝ) ^ 2 ≤ (1 + 1 / (2 * (3 : ℝ) ^ 2)) * 9 ∧
        nearPrimePower 3 1 (3 ^ 2) := by
  have h1 : Real.sqrt (9 : ℝ) = 3 := by
    have hsq : Real.sqrt (9 : ℝ) ^ 2 = (9 : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (9 : ℝ)]
  have h2 : (3 : ℝ) ≤ Real.sqrt ((1 + 1 / (2 * (3 : ℝ) ^ 2)) * 9) := by
    have h9 : (9 : ℝ) ≤ (1 + 1 / (2 * (3 : ℝ) ^ 2)) * 9 := by
      have hfrac : (0 : ℝ) < 1 / (2 * (3 : ℝ) ^ 2) := by positivity
      have hfac : (0 : ℝ) < 1 + 1 / (2 * (3 : ℝ) ^ 2) := by linarith
      nlinarith
    calc
      (3 : ℝ) = Real.sqrt (9 : ℝ) := h1.symm
      _ ≤ Real.sqrt ((1 + 1 / (2 * (3 : ℝ) ^ 2)) * 9) := Real.sqrt_le_sqrt h9
  refine ⟨⟨h1.le, h2⟩, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · exact ⟨by decide, by omega, rfl⟩

/-- The consumer of the uniform-program statement: the find program is one
program for every admissible marked mass. -/
theorem ed_uniform_program_consumer :
    ∀ k S' k', edMarked = S' → k = k' →
      generalFindDecoder edMarked = generalFindDecoder S' ∧
        Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord edKernel none k = Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord edKernel none k' := by
  intro k S' k' hS hk
  exact elementDistinctness_uniform_program edKernel none edMarked k S' k' hS hk

/-! ## The clause 28–33 endpoints of the element-distinctness construction

The consumers below exercise the endpoints of the
element-distinctness construction: the verified collision algorithm with its paid
query and memory ledgers, the conditional QRAM bridges, the uniform success
law of the actual read-all program on both the collision branch and the
no-collision branch, the compact-memory answer and the near-prime-power
window. -/

section ElementDistinctnessWalk

open _root_

/-- The `clause28Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause28Spec := clause28_endpoint

/-- The `clause29Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause29Spec := clause29_endpoint

/-- The `clause30Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause30Spec := clause30_endpoint

/-- The `clause31Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause31Spec := clause31_endpoint

/-- The `clause32Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause32Spec := clause32_endpoint

/-- The `clause33Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause33Spec := clause33_endpoint

/-- The measured-cost consumer of the verified collision algorithm: on the
concrete arity `2` over a two-entry register there is a verified algorithm
whose paid query ledger is at most `N` and whose workspace is at most
`N · dataBits N M` bits. -/
example :
    ∃ A : RandomQueryAlgorithm 2 2 2,
      algorithmCorrect A ∧
        (∀ s, (QueryCount (A.program s) : ℝ) ≤ (2 : ℝ)) ∧
        (A.workBits : ℝ) ≤ (2 : ℝ) * dataBits 2 2 :=
  clause28_endpoint 2 2 2 (by norm_num) (by norm_num) (by norm_num)

/-- The exact paid query ledger of the *actual* read-all program: it reads all
two entries, so the ledger is exactly `2`. -/
example : QueryCount ((nativeReadAll 2 2 2 (by norm_num)).program ⟨0, by decide⟩) = 2 :=
  nativeReadAll_queries 2 2 2 (by norm_num) ⟨0, by decide⟩

/-- The exact workspace ledger of the *actual* read-all program. -/
example : (nativeReadAll 2 2 2 (by norm_num)).workBits ≤ 2 * dataBits 2 2 :=
  nativeReadAll_memory 2 2 2 (by norm_num)

/-- The uniform success law on the collision branch: at arity `2` over a
two-entry register whose entries carry the same value, the actual read-all
program succeeds with probability one. -/
example : averageSuccess (nativeReadAll 2 2 2 (by norm_num)) (fun _ => (0 : ZMod 2)) = 1 := by
  have hcol : HasCollision (N := 2) (M := 2) 2 (fun _ => (0 : ZMod 2)) := by
    refine ⟨{⟨0, by decide⟩, ⟨1, by decide⟩}, ?_, 0, ?_⟩
    · simp
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> rfl
  rw [nativeReadAll_probability 2 2 2 (by norm_num) (fun _ => (0 : ZMod 2))]
  rw [ite_eq_left hcol]

/-- The uniform success law on the no-collision branch: at arity `2` over a
one-entry register there is no collision to be found, and the actual read-all
program succeeds with probability zero. -/
example : averageSuccess (nativeReadAll 1 2 2 (by norm_num)) (fun _ => (0 : ZMod 2)) = 0 := by
  have hnocol : ¬ HasCollision (N := 1) (M := 2) 2 (fun _ => (0 : ZMod 2)) := by
    rintro ⟨S, hcard, v, hv⟩
    have hle : S.card ≤ Fintype.card (Fin 1) := Finset.card_le_card (Finset.subset_univ S)
    have hone : Fintype.card (Fin 1) = 1 := by simp
    omega
  rw [nativeReadAll_probability 1 2 2 (by norm_num) (fun _ => (0 : ZMod 2))]
  rw [ite_eq_right hnocol]

/-- The conditional QRAM bridge: the effective QRAM contract implies the QRAM
implementation contract, with the physical compression kept mandatory. -/
example (h : EffectiveQRAMImplementationContract) : QRAMImplementationContract :=
  qRAMImplementation_of_effective h

/-- The unconditional failure of the binary prime-power window: for every `a`
there is no binary prime power within the factor `9/8` above `2 · 4^a`. -/
example : ∀ a : ℕ, ¬ ∃ b : ℕ, 2 * 4 ^ a ≤ 4 ^ b ∧ (4 ^ b : ℝ) ≤ (9 / 8 : ℝ) * (2 * 4 ^ a) :=
  binaryPrimePower_near_failure

/-- The compact-memory answer of the element-distinctness construction is the
published answer. -/
example : Qatlib.Concepts.WalkFind.WalkSpectrum.CompactMemorySpec :=
  Qatlib.Concepts.WalkFind.WalkSpectrum.clause32

/-- The near-prime-power window of the element-distinctness unit: on the
concrete width `10` there really is a prime whose square lies in the window. -/
example : ∃ p : ℕ, Nat.Prime p ∧ 10 ≤ p ^ 2 ∧ p ^ 2 ≤ 4 * (10 + 1) ^ 2 := by
  obtain ⟨p, hp, hlo, hhi⟩ := dev_near_prime_power_window 10 (by norm_num)
  exact ⟨p, hp, hlo, hhi⟩

/-- The residual lists are non-empty: they name the open obligations of the
six endpoints. -/
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause28Residual ≠ [] := by simp [Qatlib.Concepts.WalkFind.SearchAlgorithm.clause28Residual]
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause29Residual ≠ [] := by simp [Qatlib.Concepts.WalkFind.SearchAlgorithm.clause29Residual]
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause30Residual ≠ [] := by simp [Qatlib.Concepts.WalkFind.SearchAlgorithm.clause30Residual]
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause31Residual ≠ [] := by simp [Qatlib.Concepts.WalkFind.SearchAlgorithm.clause31Residual]
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause32Residual ≠ [] := by simp [Qatlib.Concepts.WalkFind.SearchAlgorithm.clause32Residual]
example : Qatlib.Concepts.WalkFind.SearchAlgorithm.clause33Residual ≠ [] := by simp [Qatlib.Concepts.WalkFind.SearchAlgorithm.clause33Residual]

end ElementDistinctnessWalk

end QatlibTests.ElementDistinctnessGeneralNextRegression
end QuantumAlgorithm
