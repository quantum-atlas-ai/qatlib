/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.UnambigMeas25.MainResults.OptimalFourierScore
import Qatlib.Papers.UnambigMeas25.MainResults.StateSpan

/-!
# One-bit unambiguous Fourier optimization

The two computational basis states form a normalized symmetric family with
full Fourier support. Exercise the optimizer with the nonconstant parity
payoff and the dimension theorem on the two distinct input labels.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.UnambigMeas25.MainResults
open Qatlib.Papers.UnambigMeas25.MainResults
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The computational basis states indexed by one-bit inputs. -/
private def basisStates (x : F2Vec 1) : F2Vec 1 → ℂ := Pi.single x 1

/-- Translation of the zero basis ket gives the corresponding input ket. -/
private theorem basisStates_sym : IsSymmetricSet basisStates := by
  intro x
  funext j
  rw [shiftX_mulVec_apply]
  simp [basisStates, Pi.single_apply, add_eq_zero_iff_eq]

/-- Each Fourier coefficient of the zero basis ket is the nonzero inverse
square root of two. -/
private theorem basisStates_full : HasFullDualSupport basisStates := by
  intro i
  rw [← hat_inner_coeff, innerVec, basisStates]
  classical
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [hatKet_apply]
  simp [dotF2, phase, Complex.ofReal_eq_zero]

/-- A symmetrized optimum exists for distinguishing the two one-bit inputs. -/
example : ∃ F, FullRankFGUM F basisStates ∧ IsSymmetrized F ∧
    rhoOf (fun k => k.val) F basisStates = rho2Of (fun k => k.val) F basisStates ∧
    ∀ G, FullRankFGUM G basisStates →
      rhoOf (fun k => k.val) G basisStates ≤ rho2Of (fun k => k.val) F basisStates :=
  exists_symmetrized_maximizer (fun k => k.val) basisStates_sym

/-- The Fourier objective attains the original optimum for the one-bit parity payoff. -/
example : ∃ F, FullRankFGUM F basisStates ∧ IsSymmetrized F ∧
    rhoOf (fun k => k.val) F basisStates = fourierScore (fun k => k.val) F basisStates ∧
    (∀ G, FullRankFGUM G basisStates →
      rhoOf (fun k => k.val) G basisStates ≤ fourierScore (fun k => k.val) F basisStates) ∧
    ∀ G, FullRankFGUM G basisStates → IsSymmetrized G →
      fourierScore (fun k => k.val) G basisStates ≤ fourierScore (fun k => k.val) F basisStates :=
  exists_fourier_score_maximizer (fun k => k.val) basisStates_sym

/-- The two distinct computational basis states span a two-dimensional space. -/
example : Module.finrank ℂ (Submodule.span ℂ
    (basisStates '' ↑({0, 1} : Finset (F2Vec 1)))) = 2 := by
  rw [finrank_span_translates basisStates_sym basisStates_full]
  apply Finset.card_pair
  intro h
  have hz := congrFun h (0 : Fin 1)
  exact zero_ne_one hz

/-- The one-bit family spans its ambient state space. -/
example : Submodule.span ℂ (Set.range basisStates) = ⊤ :=
  span_translates_eq_top basisStates_sym basisStates_full

/-- The admissible one-bit measurements form a compact set. -/
example : IsCompact {F | FullRankFGUM F basisStates} :=
  isCompact_fullRankFGUM basisStates

/-- In an optimal measurement, the effect for the nonzero parity matrix
and zero outcome is a spectral contraction. -/
example : ∃ F, FullRankFGUM F basisStates ∧ ‖F ⟨1, fun _ _ => 1, 0⟩‖ ≤ 1 := by
  obtain ⟨F, hF, _, _, _⟩ := exists_symmetrized_maximizer (fun k => k.val) basisStates_sym
  exact ⟨F, hF, effect_opNorm_le_one hF.1.1 ⟨1, fun _ _ => 1, 0⟩⟩

#print axioms effect_opNorm_le_one
#print axioms isCompact_fullRankFGUM
#print axioms exists_symmetrized_maximizer
#print axioms exists_fourier_score_maximizer
#print axioms finrank_span_translates
#print axioms span_translates_eq_top
