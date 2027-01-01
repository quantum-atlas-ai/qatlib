/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalJumps
public import Qatlib.Concepts.Dynamics.Thermal.QuantumGibbs.SamplingCost.TwoLevelGibbsInstance

@[expose] public section

/-!
# Qubit Gibbs weights and the ladder normalization

The spin convention of Eq. (36) gives the unit-gap Gibbs weights in
Eq. (33). Dropping the factor one half would multiply the energy gap by
four, an observable change at nonzero inverse temperature.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.QuantumGibbs.SamplingCost

/-- Ground-state weight in the unit-gap Gibbs state. -/
def ground (β : ℝ) := 1 / (1 + Real.exp (-β))

theorem ground_range (β : ℝ) : 0 < ground β ∧ ground β < 1 := by
  unfold ground
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (by linarith [Real.exp_pos (-β)])

theorem excited (β : ℝ) :
    1 - ground β = Real.exp (-β) / (1 + Real.exp (-β)) := by
  unfold ground
  have hp : 0 < 1 + Real.exp (-β) := by positivity
  field_simp
  ring

theorem ladder_half :
    lower = (1 / 2 : ℂ) • (pauliX + Complex.I • pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lower, pauliX, pauliY, Complex.I_mul_I]

theorem number_operator :
    lowerᴴ * lower = twoLevelHamiltonian 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lower, twoLevelHamiltonian, Matrix.mul_apply, Fin.sum_univ_two]

theorem gibbs_weights (β : ℝ) :
    state (ground β) = gibbsTwoLevel β := by
  have he : (1 : ℂ) - ground β = ((Real.exp (-β) / (1 + Real.exp (-β)) : ℝ) : ℂ) := by
    rw [← excited]
    push_cast
    rfl
  unfold state gibbsTwoLevel
  congr 1
  funext i
  fin_cases i
  · simp [ground, Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, he]

/-- The actual normalized exponential rather than a supplied vector of probabilities. -/
theorem gibbs_number (β : ℝ) :
    gibbsDensity (lowerᴴ * lower) β = state (ground β) := by
  have he : NormedSpace.exp (-(β : ℂ) • (lowerᴴ * lower)) =
      Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ℂ) else Real.exp (-β)) := by
    rw [number_operator, twoLevelHamiltonian, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [Pi.smul_apply, ← Complex.exp_eq_exp_ℂ]
  rw [gibbsDensity, he, gibbs_weights]
  unfold gibbsTwoLevel
  rw [← Matrix.diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> simp [Matrix.trace, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

/-- Under the unhalved convention written just before Eq. (33), the weights
instead correspond to inverse temperature `4β`. -/
theorem unhalved (β : ℝ) :
    let a := pauliX + Complex.I • pauliY
    gibbsDensity (aᴴ * a) β = state (ground (4 * β)) := by
  have ha : pauliX + Complex.I • pauliY = (2 : ℂ) • lower := by
    rw [ladder_half]
    module
  dsimp only
  rw [ha, ← gibbs_number, gibbsDensity, gibbsDensity]
  have he : (-(β : ℂ)) • (((2 : ℂ) • lower)ᴴ * ((2 : ℂ) • lower)) =
      (-((4 * β : ℝ) : ℂ)) • (lowerᴴ * lower) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [star_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
    module
  rw [he]

theorem unhalved_ne {β : ℝ} (hβ : β ≠ 0) :
    let a := pauliX + Complex.I • pauliY
    gibbsDensity (aᴴ * a) β ≠ state (ground β) := by
  dsimp only
  rw [unhalved]
  intro h
  have he := congrArg (fun M : Operator 2 => (M 0 0).re) h
  simp [state] at he
  simp [ground] at he
  exact hβ (by linarith)

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
