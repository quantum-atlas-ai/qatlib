module

import Qatlib.Papers.HadamardAnn19.MainResults.FixedColumnCompletion
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.BooleanEnergy.HadamardGram
open Qatlib.Foundations.BooleanEnergy.PenaltyExact
open Qatlib.Foundations.BooleanEnergy.QuboForms
open Qatlib.Papers.HadamardAnn19.MainResults.FixedColumnCompletion

example : Fintype.card (Variable 2 1) = 2 := by
  exact (completion_variable_count 2 1).trans (by decide)

example : Fintype.card (Variable 4 2) = 12 := by
  exact (completion_variable_count 4 2).trans (by decide)

example (known : Fin 2 → Fin 1 → Bool) (x : Configuration 2 1)
    (hx : Valid x) (hg : IsGround (completionEnergy known) (main x))
    (ψ : Configuration 2 1 → ℂ) (hψ : Normalized ψ) :
    expectation (hamiltonian (completionQuadratic 16 known)) (basisState x) ≤
      expectation (hamiltonian (completionQuadratic 16 known)) ψ :=
  (completion_quantum_ground_iff known 16 (by norm_num) x).2 ⟨hx, hg⟩ ψ hψ
