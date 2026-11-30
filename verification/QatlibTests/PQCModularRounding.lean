/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.FinitePrecision.ComputableInput.ModularRounding
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation

@[expose] public section


/-! Strict full-type consumers and deterministic boundary fixtures for the
actual modular scalar center-and-round program. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.FinitePrecision.ComputableInput.ModularRounding
open scoped BigOperators

namespace QatlibTests.PQCModularRounding

/-- The actual integer program satisfies `contract_1` under the complete displayed premises. -/
theorem contract_1
    {q : ℕ} [NeZero q] (y : ZMod q) :
    ((pqcSyndromeCenter y : ℤ) : ZMod q) = y ∧
      -(q : ℤ) < 2 * pqcSyndromeCenter y ∧
      2 * pqcSyndromeCenter y ≤ (q : ℤ) :=
  pqc_syndrome_center_spec y

/-- The actual integer program satisfies `contract_2` under the complete displayed premises. -/
theorem contract_2
    {q : ℕ} [NeZero q] (y : ZMod q) (t : ℤ)
    (hobs : (t : ZMod q) = y)
    (hrange : -(q : ℤ) < 2 * t ∧ 2 * t ≤ (q : ℤ)) :
    pqcSyndromeCenter y = t :=
  pqc_syndrome_center_unique_lift y t hobs hrange

/-- The actual integer program satisfies `contract_3` under the complete displayed premises. -/
theorem contract_3
    {q : ℕ} [NeZero q] (y : ZMod q) (t : ℤ)
    (hobs : (t : ZMod q) = y) (hwrap : 2 * |t| < (q : ℤ)) :
    pqcSyndromeCenter y = t :=
  pqc_syndrome_center_of_no_wrap y t hobs hwrap

/-- The actual integer program satisfies `contract_4` under the complete displayed premises. -/
theorem contract_4
    (k z η : ℤ) (hk : 0 < k) :
    pqcSyndromeRound k (k * z + η) = z + pqcSyndromeRound k η :=
  pqc_syndrome_round_translate k z η hk

/-- The actual integer program satisfies `contract_5` under the complete displayed premises. -/
theorem contract_5
    (k η : ℤ) (hk : 0 < k) :
    -k ≤ 2 * (η - k * pqcSyndromeRound k η) ∧
      2 * (η - k * pqcSyndromeRound k η) < k :=
  pqc_syndrome_round_residual_bounds k η hk

/-- The actual integer program satisfies `contract_6` under the complete displayed premises. -/
theorem contract_6
    (k η : ℤ) (hnoise : 2 * |η| < k) :
    pqcSyndromeRound k η = 0 :=
  pqc_syndrome_round_zero_of_small k η hnoise

/-- The actual integer program satisfies `contract_7` under the complete displayed premises. -/
theorem contract_7
    (k η : ℤ) (hk : 0 < k) :
    |k * pqcSyndromeRound k η| ≤ 2 * |η| :=
  pqc_syndrome_round_displacement_abs k η hk

/-- The actual integer program satisfies `contract_8` under the complete displayed premises. -/
theorem contract_8
    (k η : ℤ) (hk : 0 < k) :
    k ^ 2 * (pqcSyndromeRound k η) ^ 2 ≤ 4 * η ^ 2 :=
  pqc_syndrome_round_displacement_energy k η hk

/-- The actual integer program satisfies `contract_9` under the complete displayed premises. -/
theorem contract_9
    {q : ℕ} [NeZero q] (k z η : ℤ) (hk : 0 < k) (y : ZMod q)
    (hobs : ((k * z + η : ℤ) : ZMod q) = y)
    (hwrap : 2 * |k * z + η| < (q : ℤ)) :
    pqcSyndromePublicRound k y - z = pqcSyndromeRound k η :=
  pqc_syndrome_public_round_error k z η hk y hobs hwrap

/-- The actual integer program satisfies `contract_10` under the complete displayed premises. -/
theorem contract_10
    {q : ℕ} [NeZero q] (k z η : ℤ) (hk : 0 < k) (y : ZMod q)
    (hobs : ((k * z + η : ℤ) : ZMod q) = y)
    (hwrap : 2 * |k * z + η| < (q : ℤ))
    (hnoise : 2 * |η| < k) :
    pqcSyndromePublicRound k y = z :=
  pqc_syndrome_public_round_correct k z η hk y hobs hwrap hnoise

/-- The actual integer program satisfies `contract_11` under the complete displayed premises. -/
theorem contract_11
    {q : ℕ} [NeZero q] (k z η : ℤ) (hk : 0 < k) (y : ZMod q)
    (hobs : ((k * z + η : ℤ) : ZMod q) = y)
    (hwrap : 2 * |k * z + η| < (q : ℤ)) :
    |k * (pqcSyndromePublicRound k y - z)| ≤ 2 * |η| :=
  pqc_syndrome_public_round_error_abs k z η hk y hobs hwrap

/-- The actual integer program satisfies `contract_12` under the complete displayed premises. -/
theorem contract_12
    {q : ℕ} [NeZero q] (k z η : ℤ) (hk : 0 < k) (y : ZMod q)
    (hobs : ((k * z + η : ℤ) : ZMod q) = y)
    (hwrap : 2 * |k * z + η| < (q : ℤ)) :
    k ^ 2 * (pqcSyndromePublicRound k y - z) ^ 2 ≤ 4 * η ^ 2 :=
  pqc_syndrome_public_round_error_energy k z η hk y hobs hwrap

/-- The actual integer program satisfies `contract_13` under the complete displayed premises. -/
theorem contract_13
    {q : ℕ} [NeZero q] {J : Type} [Fintype J]
    (k : ℤ) (hk : 0 < k) (z η : J → ℤ) (y : J → ZMod q) (L : ℕ)
    (hobs : ∀ i, ((k * z i + η i : ℤ) : ZMod q) = y i)
    (hwrap : ∀ i, 2 * |k * z i + η i| < (q : ℤ))
    (hbudget : 4 * (∑ i : J, (η i) ^ 2) ≤ k ^ 2 * (L : ℤ)) :
    (∑ i : J, |pqcSyndromePublicRound k (y i) - z i|) ≤ (L : ℤ) :=
  pqc_syndrome_public_round_vector_l1 k hk z η y L hobs hwrap hbudget

/-- Both positive and negative half-grid ties round toward positive infinity. -/
theorem contract_14 : pqcSyndromeRound 4 (-2) = 0 ∧
    pqcSyndromeRound 4 2 = 1 ∧ pqcSyndromeRound 4 (-6) = -1 := by decide

/-- The canonical half-modulus tie is positive, so strict no-wrap is essential. -/
theorem contract_15 : pqcSyndromeCenter (5 : ZMod 10) = 5 ∧
    pqcSyndromeCenter ((-5 : ℤ) : ZMod 10) = 5 ∧
    pqcSyndromeCenter ((-5 : ℤ) : ZMod 10) ≠ -5 := by decide

/-- The public observation has canonical value 10, but its actual lift is -7. -/
theorem contract_16 : pqcSyndromeCenter (10 : ZMod 17) = -7 ∧
    (((4 * (-2) + 1 : ℤ) : ZMod 17) = 10) := by decide

/-- The actual integer program satisfies `contract_17` under the complete displayed premises. -/
theorem contract_17 : pqcSyndromePublicRound 4 (10 : ZMod 17) = -2 :=
  pqc_syndrome_public_round_correct 4 (-2) 1 (by decide) 10
    (by decide) (by decide) (by decide)

/-- Noise above half a grid can cause an incorrect output even without wrap. -/
theorem contract_18 :
    2 * |(3 : ℤ)| ≥ 4 ∧
    2 * |(4 * 0 + 3 : ℤ)| < 17 ∧
    (((4 * 0 + 3 : ℤ) : ZMod 17) = 3) ∧
    pqcSyndromePublicRound 4 (3 : ZMod 17) = 1 ∧
    pqcSyndromePublicRound 4 (3 : ZMod 17) ≠ 0 := by decide

/-- Zero noise cannot repair modular wrap: the actual integer is 12, not -5. -/
theorem contract_19 :
    2 * |(4 * 3 + 0 : ℤ)| ≥ 17 ∧
    2 * |(0 : ℤ)| < 4 ∧
    pqcSyndromeCenter (12 : ZMod 17) = -5 ∧
    pqcSyndromePublicRound 4 (12 : ZMod 17) = -1 ∧
    pqcSyndromePublicRound 4 (12 : ZMod 17) ≠ 3 := by decide

/-- The squared bound covers both nonzero and zero rounding displacement. -/
theorem contract_20 :
    (4 : ℤ)^2 * (pqcSyndromeRound 4 3)^2 ≤ 4 * (3 : ℤ)^2 ∧
    (4 : ℤ)^2 * (pqcSyndromeRound 4 (-3))^2 ≤ 4 * (-3 : ℤ)^2 ∧
    pqcSyndromeRound 4 0 = 0 := by decide

private def mixedW : Matrix (Fin 2) (Fin 2) ℤ := ![![-1, 0], ![-1, -1]]
private def mixedV : Matrix (Fin 2) (Fin 2) ℤ := ![![-1, 0], ![1, -1]]
private def mixedSecret : Fin 2 → ℤ := ![1, -1]
private def mixedZ : Fin 2 → ℤ := mixedW.transpose.mulVec mixedSecret
private def mixedNoise : Fin 2 → ℤ := ![1, -1]
private def mixedObservation : Fin 2 → ZMod 17 :=
  fun i => ((4 * mixedZ i + mixedNoise i : ℤ) : ZMod 17)

/-- A small actual mixed-coordinate observation, with all scalar hypotheses checked. -/
private theorem contract_21 : mixedW * mixedV = 1 ∧ mixedZ = ![0, 1] ∧
    mixedObservation = ![1, 3] ∧
    ∀ i : Fin 2, 2 * |4 * mixedZ i + mixedNoise i| < 17 ∧
      2 * |mixedNoise i| < 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide
  · decide

/-- The actual integer program satisfies `mixed_round_correct` under the complete displayed premises. -/
private theorem mixed_round_correct :
    (fun i => pqcSyndromePublicRound 4 (mixedObservation i)) = mixedZ := by
  funext i
  apply pqc_syndrome_public_round_correct 4 (mixedZ i) (mixedNoise i)
    (by decide) (mixedObservation i) rfl
  · have h : ∀ j : Fin 2, 2 * |4 * mixedZ j + mixedNoise j| < (17 : ℤ) := by
      decide
    exact h i
  · have h : ∀ j : Fin 2, 2 * |mixedNoise j| < (4 : ℤ) := by decide
    exact h i

/-- This fixed toy fixture rounds and then uses the supplied inverse matrix.
It makes no claim about the construction, distribution, or cost of the matrix. -/
private theorem contract_22 : mixedV.transpose.mulVec
    (fun i => pqcSyndromePublicRound 4 (mixedObservation i)) = mixedSecret := by
  rw [mixed_round_correct]
  decide

private def radiusZ : Fin 2 → ℤ := ![0, 1]
private def radiusNoise : Fin 2 → ℤ := ![2, 0]
private def radiusObservation : Fin 2 → ZMod 17 := ![2, 4]

/-- One coordinate rounds incorrectly at a half-grid tie, and the actual
integer error vector still has certified L1 radius one. -/
private theorem contract_23 : (∑ i : Fin 2,
    |pqcSyndromePublicRound 4 (radiusObservation i) - radiusZ i|) ≤ (1 : ℤ) := by
  apply pqc_syndrome_public_round_vector_l1 4 (by decide) radiusZ radiusNoise
    radiusObservation 1
  · decide
  · decide
  · decide

/-- The actual integer program satisfies `contract_24` under the complete displayed premises. -/
private theorem contract_24 :
    (fun i => pqcSyndromePublicRound 4 (radiusObservation i)) = ![1, 1] ∧
    (fun i => pqcSyndromePublicRound 4 (radiusObservation i) - radiusZ i) = ![1, 0] ∧
    (∑ i : Fin 2,
      |pqcSyndromePublicRound 4 (radiusObservation i) - radiusZ i|) = 1 := by
  decide

end QatlibTests.PQCModularRounding
