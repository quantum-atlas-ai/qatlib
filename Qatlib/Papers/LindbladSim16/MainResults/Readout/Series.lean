/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Readout.Step
public import Qatlib.Papers.LindbladSim16.MainResults.Envelope.Product

@[expose] public section

/-!
# Measured success at the corrected tuning for a complete segment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Readout

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {D m q r : ℕ} {t : ℝ} {ρ : Operator D}

/-- Successive Euler steps can only increase the trace on positive inputs. -/
theorem increasing (S : Spec D m) (ht : 0 ≤ t) (hρ : ρ.PosSemidef) :
    ρ.trace.re ≤ (S.step t ρ).trace.re := by
  rw [Spec.step,← trace_gain,cyclic,columns_gram,S.step_gram ht,Matrix.add_mul,
    Matrix.one_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    ← cyclic,Complex.add_re,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same S.drift).trace_nonneg).1)

theorem trace_lower (S : Spec D m) (ht : 0 ≤ t) (hρ : IsDensityOperator ρ) (r : ℕ) :
    1 ≤ ((S.step t ^ r) ρ).trace.re := by
  induction r with
  | zero => simp [hρ.2]
  | succ r ih =>
    rw [pow_succ',Module.End.mul_apply]
    refine ih.trans (increasing S ht ?_)
    rw [S.step_power]
    simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
    exact Matrix.posSemidef_sum _ (fun j _ =>
      hρ.1.mul_mul_conjTranspose_same (word (S.kraus t) j))

variable (L : Lists D m q)

/-- Every attainable success probability dominates the circuit parameter
to the appropriate power. No independence assumption is made. -/
theorem lower (ht : 0 ≤ t) (r : ℕ) (hρ : IsDensityOperator ρ) :
    (1/(L.rows t).weight)^r ≤ observed L t r ρ := by
  have hp := L.weight_pos ht
  rw [observed_eq]
  exact le_mul_of_one_le_right (by positivity) (trace_lower L.spec ht hρ r)

/-- For the undiluted circuit with exactly tuned parameter one quarter,
the measured excess is at most one quarter of the corrected envelope. -/
theorem tuned (hS : 0 < L.scale) (hr : 0 < r) (hρ : IsDensityOperator ρ) :
    0 ≤ observed L (L.duration r) r ρ - 1/4 ∧
    observed L (L.duration r) r ρ - 1/4 ≤ Envelope.ceiling r / 4 := by
  have ht := (L.duration_pos hS hr).le
  have h₀ := lower L ht r hρ
  have h₁ := error L ht r hρ
  rw [L.quarter hS hr] at h₀ h₁
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at h₁
  refine ⟨sub_nonneg.mpr h₀,h₁.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (Envelope.product L hS hr).1
    (show (0:ℝ) ≤ 1/4 by norm_num)).trans_eq (by ring)

end Qatlib.Papers.LindbladSim16.MainResults.Readout
