/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.LcuQsvtApprox.PhaseRecovery.LcuQsvtDefs
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.SignalWordTransportGily
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.PhaseExistence.SingleQubitWordTransportGily

/-!
# Conversion between signal rotations and reflection responses

For the single-qubit conventions of [GilyenSuLowWiebe2019], Equation (3) uses a
left fold of signal rotations, whereas Equation (14) uses a right fold of
reflections. Reversing the order and multiplying each phase by `I` transports
the two polynomial recurrences with a known scalar and a sign on the second
component. The matrix interpretations apply on the full closed signal interval.
-/

public section

namespace Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.PhaseConventionTransport

open Matrix Polynomial
open Qatlib.Concepts.LcuQsvtApprox.PhaseRecovery
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

/-- The rotation-word step phases corresponding to a reflection-word list.
The initial phase in the rotation word is supplied separately. -/
@[expose] noncomputable def rotationPhases (zs : List ℂ) : List ℂ :=
  zs.reverse.map (Complex.I * ·)

/-- The convention conversion preserves the number of signal calls. -/
@[simp] theorem rotation_phases_length (zs : List ℂ) :
    (rotationPhases zs).length = zs.length := by
  simp [rotationPhases]

/-- The convention conversion preserves unit modulus of every step phase. -/
theorem rotation_phases_isPhase {zs : List ℂ} (hzs : ∀ z ∈ zs, IsPhase z) :
    ∀ w ∈ rotationPhases zs, IsPhase w := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
  have hI : Complex.normSq Complex.I = 1 := by simp [Complex.normSq]
  rw [isPhase_iff_normSq, Complex.normSq_mul, hI,
    (isPhase_iff_normSq.mp (hzs z (List.mem_reverse.mp hz))), one_mul]

/-- The two polynomials of the reversed, quarter-turn shifted rotation word
are the reflection responses scaled by `I ^ zs.length`, with the second
component negated. The identity holds even for arbitrary complex weights. -/
theorem eq3_pair_of_response (base : ℂ) (zs : List ℂ) :
    eq3Pair base (rotationPhases zs) =
      (C (Complex.I ^ zs.length) * responseP base zs,
        -(C (Complex.I ^ zs.length) * responseQ base zs)) := by
  induction zs with
  | nil => simp [rotationPhases]
  | cons z zs ih =>
    have hcons : rotationPhases (z :: zs) = rotationPhases zs ++ [Complex.I * z] := by
      simp [rotationPhases]
    rw [hcons, eq3Pair_snoc, ih, responseP_cons, responseQ_cons, List.length_cons, pow_succ]
    apply Prod.ext
    · simp only [eq3PairStep, map_mul]
      ring
    · have hI : star Complex.I = -Complex.I := Complex.conj_I
      simp only [eq3PairStep, star_mul, hI, map_neg, map_mul]
      ring

/-- The degree, parity and normalization conditions of Theorem 3 characterize
exactly the length-indexed algebraic responses with unit-modulus phases. -/
theorem th3_pair_iff_response {n : ℕ} {P Q : Polynomial ℂ} :
    Th3Pair n P Q ↔
      ∃ base zs, IsPhase base ∧ (∀ z ∈ zs, IsPhase z) ∧ zs.length = n ∧
        responseP base zs = P ∧ responseQ base zs = Q :=
  completedPair_iff_response

/-- On the closed signal interval, the rotation word of the converted list is
the two-by-two matrix of the scaled reflection responses and their conjugates. -/
theorem rotation_word_of_response (base : ℂ) (zs : List ℂ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let p := (Complex.I ^ zs.length) * (responseP base zs).eval (x : ℂ)
    let q := -(Complex.I ^ zs.length * (responseQ base zs).eval (x : ℂ))
    signalWord x base (rotationPhases zs) =
      !![p, Complex.I * Real.sqrt (1 - x ^ 2) * q;
         Complex.I * Real.sqrt (1 - x ^ 2) * star q, star p] := by
  have ht : SignalWordTransport := signalWordTransport
  have hw := ht base (rotationPhases zs) x hx
  rw [eq3_pair_of_response] at hw
  simpa using hw

/-- The first column of the reflection word, after multiplying by the initial
phase, gives the two responses. The second entry carries the geometric
factor `sqrt (1 - x^2)`, including at either endpoint. -/
theorem reflection_column_of_response (base : ℂ) (Φ : List ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    base * reflectionWord x Φ 0 0 = (responseP base (Φ.map anglePhase)).eval (x : ℂ) ∧
      base * reflectionWord x Φ 1 0 =
        Real.sqrt (1 - x ^ 2) * (responseQ base (Φ.map anglePhase)).eval (x : ℂ) := by
  have h : ∀ zs : List ℂ, responseP base zs = C base * responseP 1 zs ∧
      responseQ base zs = C base * responseQ 1 zs := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [responseP_cons, responseQ_cons, ih.1, ih.2]
      constructor <;> ring
  obtain ⟨hp, hq⟩ := h (Φ.map anglePhase)
  have ht : SingleQubitWordTransport := singleQubitWordTransport
  obtain ⟨h₀, h₁⟩ := ht Φ x hx
  change reflectionWord x Φ 0 0 = (responseP 1 (Φ.map anglePhase)).eval (x : ℂ) at h₀
  rw [hp, hq, h₀, h₁]
  simp only [eval_mul, eval_C]
  exact ⟨True.intro, by ring⟩

end Qatlib.Concepts.LcuQsvtApprox.WordSynthesis.PhaseConventionTransport
