/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAScaling23.LABSDefs
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.CubeQueryInterfaces
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LABS symmetries and exact uniform success mass

The aperiodic energy is invariant under global sign flip, alternating sign flip
and reversal. The random-guess baseline of [ShaydulinEtAl2024], Figure 3A, uses
the uniform mass of the optimal set. Counting the actual optimal set matters
because the symmetries do not determine its cardinality. For length three the
exact count is four and the success mass is one half.

[Versioned source](https://arxiv.org/html/2308.02342v2)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAScaling23.LABSModel

open scoped BigOperators Classical
open Qatlib.Papers.QAOAScaling23.LABSDefs
open Qatlib.Foundations.SequenceEnergy.Aperiodic
open Qatlib.Concepts.ProbabilityCore.Concentration (biasedCubeLaw uniformCubeLaw_prob)

/-- Complement all bits in a LABS word. -/
def globalFlip {N : ℕ} (s : Fin N → Bool) : Fin N → Bool := fun i => !(s i)

/-- Complement the bits at odd positions in a LABS word. -/
def alternatingFlip {N : ℕ} (s : Fin N → Bool) : Fin N → Bool :=
  fun i => s i ^^ decide (i.val % 2 = 1)

/-- Reverse the order of all sites of a LABS word. -/
def reverseWord {N : ℕ} (s : Fin N → Bool) : Fin N → Bool := fun i => s i.rev

/-- Flipping a bit negates its spin. -/
private theorem spin_complement (b : Bool) : spin (!b) = -spin b := by
  cases b <;> norm_num [spin]

/-- Complementing all bits leaves every lag correlation unchanged. -/
theorem lag_correlation_global_flip {N : ℕ} (s : Fin N → Bool) (k : Fin N) :
    lagCorrelation (globalFlip s) k = lagCorrelation s k := by
  unfold lagCorrelation correlation
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val + k.val < N
  · simp [h, globalFlip, spin_complement]
  · simp [h]

/-- An alternating flip multiplies a spin at index `i` by `(-1)^i`. -/
private theorem spin_alternating_flip {N : ℕ} (s : Fin N → Bool) (i : Fin N) :
    spin (alternatingFlip s i) = (-1 : ℝ) ^ i.val * spin (s i) := by
  by_cases h : i.val % 2 = 1
  · have ho : Odd i.val := ⟨i.val / 2, by omega⟩
    cases hs : s i <;> simp [alternatingFlip, h, hs, spin, ho.neg_one_pow]
  · have he : Even i.val := ⟨i.val / 2, by omega⟩
    cases hs : s i <;> simp [alternatingFlip, h, hs, spin, he.neg_one_pow]

/-- Every integer power of negative one has square one. -/
private theorem sign_power_squared (m : ℕ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- Alternating sign flip multiplies each lag correlation by the lag's parity sign. -/
theorem lag_correlation_alternating_flip {N : ℕ} (s : Fin N → Bool) (k : Fin N) :
    lagCorrelation (alternatingFlip s) k = (-1 : ℝ) ^ k.val * lagCorrelation s k := by
  unfold lagCorrelation correlation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val + k.val < N
  · simp only [dite_eq_left h, spin_alternating_flip, pow_add]
    calc
      _ = ((-1 : ℝ) ^ i.val) ^ 2 *
          ((-1 : ℝ) ^ k.val * (spin (s i) * spin (s ⟨i.val + k.val, h⟩))) := by ring
      _ = _ := by rw [sign_power_squared, one_mul]
  · simp [h]

/-- Reflect the valid starting positions at one lag and fix the remaining sites. -/
private def lagReflection {N : ℕ} (k i : Fin N) : Fin N :=
  if h : i.val + k.val < N then ⟨N - 1 - k.val - i.val, by omega⟩ else i

/-- Reflecting a valid starting position subtracts it from the last valid position. -/
private theorem lag_reflection_val {N : ℕ} (k i : Fin N) (h : i.val + k.val < N) :
    (lagReflection k i).val = N - 1 - k.val - i.val := by
  simp [lagReflection, h]

/-- Reflection permutes the valid starting positions and fixes all other positions. -/
private theorem lag_reflection_involutive {N : ℕ} (k : Fin N) :
    Function.Involutive (lagReflection k) := by
  intro i
  by_cases hi : i.val + k.val < N
  · have hj : (lagReflection k i).val + k.val < N := by
      rw [lag_reflection_val k i hi]
      omega
    apply Fin.ext
    rw [lag_reflection_val _ _ hj, lag_reflection_val _ _ hi]
    omega
  · simp [lagReflection, hi]

/-- Reversing a LABS word leaves every aperiodic correlation unchanged. -/
theorem lag_correlation_reverse {N : ℕ} (s : Fin N → Bool) (k : Fin N) :
    lagCorrelation (reverseWord s) k = lagCorrelation s k := by
  let e : Fin N ≃ Fin N :=
    ⟨lagReflection k, lagReflection k, lag_reflection_involutive k, lag_reflection_involutive k⟩
  let f (i : Fin N) : ℝ :=
    if h : i.val + k.val < N then spin (s i) * spin (s ⟨i.val + k.val, h⟩) else 0
  change (∑ i : Fin N, if h : i.val + k.val < N then
    spin (reverseWord s i) * spin (reverseWord s ⟨i.val + k.val, h⟩) else 0) = ∑ i, f i
  rw [← Equiv.sum_comp e f]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = f (lagReflection k i)
  by_cases hi : i.val + k.val < N
  · have hj : (lagReflection k i).val + k.val < N := by
      rw [lag_reflection_val k i hi]
      omega
    have h₁ : i.rev = ⟨(lagReflection k i).val + k.val, hj⟩ := by
      apply Fin.ext
      change N - (i.val + 1) = (lagReflection k i).val + k.val
      rw [lag_reflection_val k i hi]
      omega
    have h₂ : (⟨i.val + k.val, hi⟩ : Fin N).rev = lagReflection k i := by
      apply Fin.ext
      change N - (i.val + k.val + 1) = (lagReflection k i).val
      rw [lag_reflection_val k i hi]
      omega
    simp only [f, reverseWord, dite_eq_left hi, dite_eq_left hj, h₁, h₂, mul_comm]
  · simp [f, lagReflection, hi]

/-- The global sign flip, alternating sign flip, and reversal all preserve LABS energy. -/
theorem energy_symmetries {N : ℕ} (s : Fin N → Bool) :
    energy (globalFlip s) = energy s ∧ energy (alternatingFlip s) = energy s ∧
      energy (reverseWord s) = energy s := by
  change (∑ k : Fin N, if 0 < k.val then lagCorrelation (globalFlip s) k ^ 2 else 0) = _ ∧
    (∑ k : Fin N, if 0 < k.val then lagCorrelation (alternatingFlip s) k ^ 2 else 0) = _ ∧
    (∑ k : Fin N, if 0 < k.val then lagCorrelation (reverseWord s) k ^ 2 else 0) = _
  simp only [lag_correlation_global_flip, lag_correlation_alternating_flip,
    lag_correlation_reverse, mul_pow, sign_power_squared, one_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- The finite set of binary words attaining the minimum LABS energy at length `N`. -/
def optimalWords (N : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun s => ∀ t : Fin N → Bool, energy s ≤ energy t

/-- The success probability of a uniform random guess for minimum LABS energy. -/
def uniformOptimalMass (N : ℕ) : ℝ :=
  ∑ s ∈ optimalWords N, (biasedCubeLaw N (1 / 2) (by constructor <;> norm_num)).prob s

/-- The uniform random-guess mass uses the actual number of distinct optimizers. -/
theorem uniform_optimal_mass_eq (N : ℕ) :
    uniformOptimalMass N = ((optimalWords N).card : ℝ) / 2 ^ N := by
  simp only [uniformOptimalMass, uniformCubeLaw_prob]
  rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

/-- At length three, equal endpoint spins have energy five and opposite endpoints have energy one. -/
private theorem energy_three_cases (s : Fin 3 → Bool) :
    energy s = if s 0 = s 2 then 5 else 1 := by
  rw [energy_three]
  cases h₀ : s 0 <;> cases h₂ : s 2 <;> norm_num [printed_core, spin, h₀, h₂]

/-- Encode the two free bits of a length-three optimizer. -/
private def threeWord (b : Bool × Bool) : Fin 3 → Bool :=
  ![b.1, b.2, !b.1]

/-- At length three the optimizers are precisely the words with opposite endpoints. -/
theorem mem_optimal_words_three (s : Fin 3 → Bool) :
    s ∈ optimalWords 3 ↔ s 0 ≠ s 2 := by
  simp only [optimalWords, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hs
    have hEq : s 0 = s 2 := by simpa using hs
    have hle := h (threeWord (false, false))
    rw [energy_three_cases, energy_three_cases, ite_eq_left hEq] at hle
    norm_num [threeWord] at hle
  · intro hs t
    rw [energy_three_cases, ite_eq_right hs]
    exact one_le_energy (by decide) t

/-- There are exactly four length-three LABS optimizers, one for each choice of the
first and middle bits. -/
theorem optimal_words_three_card : (optimalWords 3).card = 4 := by
  have hinj : Function.Injective threeWord := by
    intro a b h
    apply Prod.ext
    · exact congrFun h 0
    · exact congrFun h 1
  have hset : optimalWords 3 = (Finset.univ : Finset (Bool × Bool)).image threeWord := by
    ext s
    simp only [mem_optimal_words_three, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h₂ : (!(s 0)) = s 2 := by
        cases h₀ : s 0 <;> cases h₃ : s 2 <;> simp_all
      refine ⟨(s 0, s 1), ?_⟩
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact h₂
    · rintro ⟨b, rfl⟩
      cases h : b.1 <;> simp [threeWord, h]
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  decide

/-- A length-three uniform guess succeeds with probability one half. -/
theorem uniform_optimal_mass_three : uniformOptimalMass 3 = 1 / 2 := by
  rw [uniform_optimal_mass_eq, optimal_words_three_card]
  norm_num

end Qatlib.Papers.QAOAScaling23.LABSModel
