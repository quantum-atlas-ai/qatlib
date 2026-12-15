/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.LcuQsvtApprox.WordSynthesis.PhaseConventionTransport
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.QsVtMain.LengthQSVT

/-!
# Counted synthesis of rotation and reflection words

The coefficient-stripping algorithm for a completed pair in [GilyenSuLowWiebe2019],
Theorem 3, supplies both the phase factors of Equation (3) and a real angle
table for the reflection word of Equation (14). We sum the coefficient
arithmetic budget over the shrinking degree bounds. The count uses exact
algebraic operations on an already completed pair. Polynomial completion,
evaluation of complex arguments, and numerical precision are outside this count.
-/

public section

namespace Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.CountedPhaseSynthesis

open Matrix Polynomial
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.PhaseConventionTransport

/-- The sum of the per-step arithmetic budget `12 + 8 * (k + 1)` for
orders `k = 1, …, n`. -/
@[expose] def strippingBudget (n : ℕ) : ℕ := n * (4 * n + 24)

/-- At each stripping step the residual pair satisfies the degree conditions
one order lower, so the total coefficient arithmetic count is at most
`4 * n ^ 2 + 24 * n`. -/
theorem stripping_count_le {n : ℕ} {P Q : Polynomial ℂ} (h : Th3Pair n P Q) :
    lqSynthCount n P Q ≤ strippingBudget n := by
  change CompletedPair n P Q at h
  induction n generalizing P Q with
  | zero => simp [lqSynthCount, strippingBudget]
  | succ n ih =>
    let z := alignPhase (P.coeff (n + 1)) (Q.coeff n)
    have hnext : CompletedPair n (inverseResponseP z P Q) (inverseResponseQ z P Q) :=
      h.inverse_step.2
    have hP : P.natDegree ≤ n + 1 := natDegree_le_of_degree_le h.degreeP
    have hQ : Q.natDegree ≤ n := by
      by_cases hz : Q = 0
      · simp [hz]
      · have hlt := (natDegree_lt_iff_degree_lt hz).mpr h.degreeQ
        omega
    have hmax : max P.natDegree Q.natDegree + 1 ≤ n + 2 := by omega
    calc
      lqSynthCount (n + 1) P Q =
          12 + 8 * (max P.natDegree Q.natDegree + 1) +
            lqSynthCount n (inverseResponseP z P Q) (inverseResponseQ z P Q) := by
              rw [lqSynthCount]
      _ ≤ 12 + 8 * (n + 2) + strippingBudget n := by
        exact add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hmax) 12) (ih hnext)
      _ = strippingBudget (n + 1) := by unfold strippingBudget; ring

/-- A list of unit phases is recovered exactly from its real argument table. -/
theorem phase_table_round_trip {zs : List ℂ} (hzs : ∀ z ∈ zs, IsPhase z) :
    (zs.map Complex.arg).map anglePhase = zs := by
  rw [List.map_map]
  calc
    zs.map (anglePhase ∘ Complex.arg) = zs.map id := by
      apply List.map_congr_left
      intro z hz
      exact anglePhase_arg_of_isPhase (hzs z hz)
    _ = zs := List.map_id _

/-- The coefficient-stripping output supplies algebraically related phase lists
for the two conventions, with one signal call per step and a uniform
coefficient-stripping budget. Multiplying the reflection readout by the initial phase
recovers the original completed pair pointwise. -/
theorem counted_words_of_th3_pair {n : ℕ} {P Q : Polynomial ℂ} (h : Th3Pair n P Q) :
    let s := lqSynthWithCount n P Q
    let base := s.1.1
    let zs := s.1.2
    let Φ := zs.map Complex.arg
    IsPhase base ∧ (∀ z ∈ zs, IsPhase z) ∧ zs.length = n ∧
      Φ.length = n ∧ Φ.map anglePhase = zs ∧
      responseP base zs = P ∧ responseQ base zs = Q ∧
      eq3Pair base (rotationPhases zs) =
        (C (Complex.I ^ n) * P, -(C (Complex.I ^ n) * Q)) ∧
      s.2 ≤ strippingBudget n ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        base * reflectionWord x Φ 0 0 = P.eval (x : ℂ) ∧
        base * reflectionWord x Φ 1 0 = Real.sqrt (1 - x ^ 2) * Q.eval (x : ℂ) := by
  obtain ⟨hb, hzs, hp, hq⟩ := synthesizePair_correct (show CompletedPair n P Q from h)
  have hl := synthesizePair_length n P Q
  have ht := phase_table_round_trip hzs
  dsimp only [lqSynthWithCount]
  refine ⟨hb, hzs, hl, by simpa only [List.length_map] using hl, ht, hp, hq,
    ?_, stripping_count_le h, ?_⟩
  · rw [eq3_pair_of_response, hl, hp, hq]
  · intro x hx
    simpa only [ht, hp, hq] using
      reflection_column_of_response (synthesizePair n P Q).1
        ((synthesizePair n P Q).2.map Complex.arg) hx

/-- A real polynomial of the prescribed parity, degree at most `d > 0`
and magnitude at most one on the signal interval is the real part of a
length-`d` reflection word. The same angles give a rotation word with the
identical readout after undoing its known factor `I ^ d`. -/
theorem real_polynomial_words (p : Polynomial ℝ) {d : ℕ} (hd : 0 < d)
    (hdeg : p.degree ≤ (d : WithBot ℕ)) (hpar : HasRealParity d p)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    ∃ Φ : List ℝ, Φ.length = d ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (reflectionWord x Φ 0 0).re = p.eval x ∧
          ((star (Complex.I ^ d)) *
            signalWord x 1 (rotationPhases (Φ.map anglePhase)) 0 0).re = p.eval x := by
  obtain ⟨Φ, hlen, hre⟩ := source_length_real_phase_existence p d hd hdeg hpar hb
  refine ⟨Φ, hlen, fun x hx => ?_⟩
  have hr := (reflection_column_of_response 1 Φ hx).1
  have hw := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
    (rotation_word_of_response 1 (Φ.map anglePhase) hx)
  simp only [one_mul] at hr
  change signalWord x 1 (rotationPhases (Φ.map anglePhase)) 0 0 =
    Complex.I ^ (Φ.map anglePhase).length * (responseP 1 (Φ.map anglePhase)).eval (x : ℂ) at hw
  rw [List.length_map, hlen] at hw
  have hI : star Complex.I * Complex.I = 1 := by simp [Complex.conj_I, Complex.I_mul_I]
  have hunit : star (Complex.I ^ d) * Complex.I ^ d = 1 := by
    rw [star_pow, ← mul_pow, hI, one_pow]
  have hp := hre x
  change ((responseP 1 (Φ.map anglePhase)).eval (x : ℂ)).re = p.eval x at hp
  exact ⟨by rw [hr, hp], by rw [hw, ← mul_assoc, hunit, one_mul, hp]⟩

end Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.CountedPhaseSynthesis
