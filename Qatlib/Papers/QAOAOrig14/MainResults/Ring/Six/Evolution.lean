/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Rows
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six.Phase
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Exact phase and mixer actions on the five classes

All exponential identities act on the six-qubit matrix register.
The five coordinates describe amplitudes shared by a whole class
of strings. A common complex scalar is retained at each step.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

/-- The signed objective on the six-site example. -/
abbrev objective : Bits → ℝ := Signed.cost (Fin.last 5)

/-- Apply a separate scalar to each of the three mixer eigenspaces. -/
def mix (a b c : ℂ) (v : Row) : Row :=
  fun i => a * uniform v i + b * positive v i + c * negative v i

/-- Apply separate phases on the score-one, score-three and score-five classes. -/
def drive (a b c : ℂ) (v : Row) : Row :=
  fun i => (if i = 0 then a else if i = 3 then c else b) * v i

private theorem evolve_eigen (β r : ℝ) (v : Bits → ℂ)
    (h : mixer (Fin 6) *ᵥ v = (r:ℂ) • v) :
    evolve β (mixer (Fin 6)) *ᵥ v = phase (r*β) • v := by
  unfold evolve phase
  apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec,h,smul_smul]
  funext x
  simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_neg,smul_eq_mul,Complex.ofReal_mul]
  ring

/-- Evaluate the actual mixer with any factorization of its three phases. -/
theorem mixer_action (β : ℝ) (z a b c : ℂ) (ha : phase (6*β) = z*a)
    (hb : phase (2*β) = z*b) (hc : phase (-2*β) = z*c) (v : Row) :
    evolve β (mixer (Fin 6)) *ᵥ expand v = z • expand (mix a b c v) := by
  have h₁ := evolve_eigen β 6 (expand (uniform v)) (by simpa using uniform_eigen v)
  have h₂ := evolve_eigen β 2 (expand (positive v)) (by simpa using positive_eigen v)
  have h₃ := evolve_eigen β (-2) (expand (negative v)) (by simpa using negative_eigen v)
  rw [split_expand v,Matrix.mulVec_add,Matrix.mulVec_add,h₁,h₂,h₃,ha,hb,hc]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,expand,mix]
  ring

/-- Evaluate the actual cost gate with any factorization of the phases
associated to the three possible classical scores. -/
theorem driver_action (γ : ℝ) (z a b c : ℂ) (ha : phase γ = z*a)
    (hb : phase (3*γ) = z*b) (hc : phase (5*γ) = z*c) (v : Row) :
    evolve γ (driver objective) *ᵥ expand v = z • expand (drive a b c v) := by
  have he (i : Fin 5) :
      phase (value i * γ) = z * (if i = 0 then a else if i = 3 then c else b) := by
    fin_cases i <;> norm_num [value,ha,hb,hc]
  funext x
  rw [evolve_driver,Matrix.mulVec_diagonal,objective,cost_cell]
  have hp : Complex.exp (-Complex.I * (γ:ℂ) * ↑(↑(value (cell x)):ℝ)) =
      phase (value (cell x) * γ) := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [hp,he,Pi.smul_apply,smul_eq_mul]
  simp only [expand,drive,mul_assoc]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Six
