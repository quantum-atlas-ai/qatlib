/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Mix
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cost state before the final mixer

Express its two-point kernel by cost differences, keeping the exact
uniform weight. This connects the local phase computation to the
Born distribution of the complete alternating circuit.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Definitions

/-- A constant vector of the one physical angle. -/
def single (x : ℝ) : Fin 1 → ℝ := fun _ => x

/-- State after the cost gate on the initial product superposition. -/
def prepared (c : (V → Bool) → ℝ) (γ : ℝ) :=
  evolve γ (driver c) *ᵥ plus V

/-- The relative phase between two basis configurations. -/
def phase (c : (V → Bool) → ℝ) (γ : ℝ) (x y : V → Bool) :=
  Complex.exp (Complex.I * γ * ((c x - c y : ℝ) : ℂ))

/-- The exact two-point density of the cost state. -/
theorem density (c : (V → Bool) → ℝ) (γ : ℝ) (x y : V → Bool) :
    star (prepared c γ x) * prepared c γ y =
      star (plus V x) * plus V x * phase c γ x y := by
  have he : plus V y = plus V x := rfl
  rw [prepared,evolve_driver,Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,he,star_mul,
    Complex.star_def,← Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  rw [mul_comm (Complex.exp _) (plus V x),mul_mul_mul_comm,← Complex.exp_add,phase]
  push_cast
  congr 2
  ring

/-- The parity from the full Born readout equals the expectation of
the pulled-back operator in the intermediate state. -/
theorem read_prepared (c : (V → Bool) → ℝ) (β γ : ℝ) (u v : V) :
    ((∑ x, probability (single β) (single γ) c x * parity x s(u,v) : ℝ) : ℂ) =
      star (prepared c γ) ⬝ᵥ
      (pull (evolve β (mixer V)) (driver (fun z => parity z s(u,v))) *ᵥ prepared c γ) := by
  have ht : circuit 1 (single β) (single γ) c =
      evolve β (mixer V) * evolve γ (driver c) := by
    rw [circuit,circuit,Matrix.one_mul]; rfl
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [← expectation_born,heisenberg,ht]
  change star (plus V) ⬝ᵥ (pull _ (driver _) *ᵥ plus V) = _
  rw [pull_mul]
  conv_lhs =>
    arg 2
    rw [pull,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  rfl

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
