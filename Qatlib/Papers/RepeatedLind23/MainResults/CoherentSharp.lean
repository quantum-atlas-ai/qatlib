/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CentredBudget
public import Qatlib.Papers.RepeatedLind23.MainResults.CoherentBudget

@[expose] public section

/-!
# Sharpness on the same fixed bath

The lower and upper estimates concern the identical actual and truncated
maps, with the same generator and total time.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath.QubitPauli

theorem matched : Centred.Matches generator (fun _ : Fin 1 => coupling) (fun _ => bath) := by
  intro X
  rw [equation15, Fin.sum_univ_one, Thermal.drift, Centred.noise]
  unfold RIBudgets.commutator
  module

theorem hamiltonians (n : ℕ) :
    Centred.baths generator.ham (fun _ => pauliZ) (fun _ : Fin 1 => coupling) (1 / 16) n =
    fun _ => model (1 / 16 / n) := by
  funext i
  simp [Centred.baths, Centred.limiting, Centred.joint, Centred.free, Thermal.share,
    generator, model, free]

/-- Both errors are of order `1/√n` on a single fixed admissible model. -/
theorem sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      1 / (256 * Real.sqrt n) ≤ min (error n) (truncatedError n) ∧
      max (error n) (truncatedError n) ≤ C / Real.sqrt n := by
  let a := Centred.rate (m := 1) (by decide) generator.ham (fun _ => coupling)
  let b := Centred.residualRate (m := 1) (by decide) generator.ham (fun _ => pauliZ)
    (fun _ => coupling)
  let C := Thermal.coefficient generator 1 a b
  have ha : 0 ≤ a := Centred.rate_nonneg _ _ _
  have hb : 0 ≤ b := Centred.residual_nonneg _ _ _ _
  have hc : 0 ≤ C := Thermal.coefficient_nonneg _ _ ha hb
  let t : ℝ := 1 / 16
  have ht : 0 < t := by unfold t; norm_num
  refine ⟨Real.exp (t*b) * (t * Real.sqrt t * C) + 1, by positivity, ?_⟩
  intro n hn
  have hs : t / n ≤ 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    exact le_trans (by unfold t; norm_num) hn'
  have hu := Centred.comparison (by decide : 0 < 1)
    (E := fun _ => pauliZ) (J := fun _ => coupling) (B := fun _ => bath)
    (fun _ => QubitPauli.pauliZ_conjTranspose) (fun _ => coupling_hermitian)
    (fun _ => bath_density) (fun _ => centred) matched ht hn hs
  dsimp only [t] at hu
  rw [hamiltonians n] at hu
  refine ⟨le_min (error_lower n hn) (truncated_lower n hn),hu.trans ?_⟩
  change Real.exp (t * Real.sqrt (t/n) * ((1 : ℕ) * b)) * (t * Real.sqrt (t/n) * C) ≤ _
  rw [Nat.cast_one, one_mul]
  have he : Real.exp (t * Real.sqrt (t/n) * b) ≤ Real.exp (t*b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ht.le (Real.sqrt_le_one.mpr hs)) hb)
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [Real.sqrt_div ht.le]
  field_simp
  linarith

end Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath
