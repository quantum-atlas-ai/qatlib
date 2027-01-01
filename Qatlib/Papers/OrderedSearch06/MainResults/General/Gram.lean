/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Spectrum

@[expose] public section

/-!
# Averaging the workspace rows gives a normalized Gram matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open scoped ComplexOrder
variable [Fintype ι]

/-- The sum ranges over the whole workspace, with one row per basis label.
Its normalization counts thresholds, independently of workspace size. -/
def aggregate (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (n:ℂ)⁻¹ • ∑ i, gramOuter (row a F t i)

/-- This representation is nonnegative on the whole circle, including
frequencies that are absent from the transition grids. -/
theorem gram_psd (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) :
    (aggregate a F t).PosSemidef := by
  unfold aggregate
  exact (Matrix.posSemidef_sum _ (fun i _ => gramOuter_posSemidef (row a F t i))).smul
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Each comparison sign has unit norm. -/
theorem sign_norm (x j : Fin n) : ‖sign x j‖ = 1 := by
  unfold sign
  split <;> simp

variable [NeZero n]

omit [Fintype ι] in
/-- Each individual row contains every threshold exactly once. -/
theorem row_trace (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) (i : ι) :
    (gramOuter (row a F t i)).trace = ∑ j, ((‖F j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [gramOuter_trace, Complex.ofReal_sum]
  refine Fintype.sum_equiv (relative (a i)) _ _ fun r => ?_
  simp [Complex.normSq_eq_norm_sq,row,sign_norm,relative]

/-- The mean square norm of a normalized input family is exactly one. -/
theorem gram_trace (a : ι → Fin n) {F : Fin n → QState ι}
    (h : ∀ j, Normalized (F j)) (t : ℕ) : (aggregate a F t).trace = 1 := by
  rw [aggregate, Matrix.trace_smul, Matrix.trace_sum]
  simp only [row_trace,smul_eq_mul]
  rw [sum_comm]
  have he (j : Fin n) := (normalized_iff_inner_self _).mp (h j)
  simp_rw [← inner_self,he]
  simp [NeZero.ne n]

/-- Before the first query, a common input state forces the whole
matrix, including all off-diagonal entries. -/
theorem gram_start (a : ι → Fin n) {F : Fin n → QState ι}
    (h : ∀ j, Normalized (F j)) (hc : ∀ j, F j = F 0) :
    aggregate a F 0 = (n:ℂ)⁻¹ • Matrix.of (fun _ _ : Fin n => (1:ℂ)) := by
  unfold aggregate
  congr 1
  ext r s
  simp only [Matrix.sum_apply,gramOuter,Matrix.of_apply,row,pow_zero,one_mul,hc]
  exact (normalized_iff_inner_self _).mp (h 0)

end Qatlib.Papers.OrderedSearch06.MainResults.General
