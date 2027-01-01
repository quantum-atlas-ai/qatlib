/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalPulse
public import Qatlib.Papers.RepeatedLind23.MainResults.SignalIsometry

@[expose] public section

/-!
# Removing all preparation and signal registers

The discarded registers comprise the label and the three auxiliary bits.
Discard is trace-norm contractive and preserves the complete clean frame.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath (Ket)

variable {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

omit [DecidableEq J] in
theorem peel (a : J → ℂ) (ha : ∑ j, star (a j) * a j = 1) (X : Matrix I I ℂ) :
    (prepareLift (I := I) a * X * (prepareLift (I := I) a)ᴴ).traceLeft = X := by
  ext i k
  change (∑ j, (prepareLift (I := I) a * X * (prepareLift (I := I) a)ᴴ) (j,i) (j,k)) = _
  have h (j : J) : (prepareLift (I := I) a * X * (prepareLift (I := I) a)ᴴ) (j,i) (j,k) =
      star (a j) * a j * X i k := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, prepareLift, ite_mul, apply_ite (starRingEnd ℂ), mul_ite]
    ring
  simp only [h, ← Finset.sum_mul, ha, one_mul]

omit [DecidableEq I] in
private theorem attach (F : Matrix H I ℂ) :
    scaleEightFrame F = prepareLift (I := H) (Ket false) * F := by
  ext ⟨b,i⟩ j
  simp [scaleEightFrame, Matrix.mul_apply, prepareLift,
    Qatlib.Foundations.PureStateMath.Ket, ite_mul]

omit [DecidableEq J] [DecidableEq I] in
private theorem peel_product (F : Matrix H I ℂ) (a : J → ℂ)
    (ha : ∑ j, star (a j) * a j = 1) (X : Matrix I I ℂ) :
    (prepareLift (I := H) a * F * X * (prepareLift (I := H) a * F)ᴴ).traceLeft = F * X * Fᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc _ F X, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (F * X) Fᴴ, peel a ha]

/-- Discard all signal processing registers. -/
def discard (X : Matrix (Host (J × I)) (Host (J × I)) ℂ) :=
  X.traceLeft.traceLeft.traceLeft.traceLeft

theorem discard_le (X : Matrix (Host (J × I)) (Host (J × I)) ℂ) :
    (discard X).traceNorm ≤ X.traceNorm :=
  (trace_left _).trans ((trace_left _).trans ((trace_left _).trans (trace_left _)))

omit [DecidableEq J] [DecidableEq I] [Fintype I] in
theorem discard_sub (X Y : Matrix (Host (J × I)) (Host (J × I)) ℂ) :
    discard X - discard Y = discard (X-Y) := by
  simp only [discard, Matrix.traceLeft_sub]

theorem discard_clean (z : J) (X : Matrix I I ℂ) :
    discard (initial (I := I) z * X * (initial (I := I) z)ᴴ) = X := by
  unfold discard initial frame
  rw [attach, peel_product _ _ (by simp [Qatlib.Foundations.PureStateMath.Ket])]
  unfold hamiltonianFrame averageFrame
  rw [peel_product _ _ realPartAmplitude_normalized, peel_product _ _ realPartAmplitude_normalized,
    peel _ (by simp [Qatlib.Foundations.PureStateMath.Ket])]

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
