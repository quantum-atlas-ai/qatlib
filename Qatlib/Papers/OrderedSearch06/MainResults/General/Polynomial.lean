/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Gram
public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Matching
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A single nonnegative polynomial for the two sides of each query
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

open Qatlib.Papers.OrderedInsert99.MainResults.Circle
open Qatlib.Papers.OrderedSearch06.LaurentDefs
open scoped ComplexOrder

/-- The Laurent series of a finite Gram sum is the sum of the corresponding series. -/
theorem sum_eval (M : ι → Matrix (Fin n) (Fin n) ℂ) (s : Finset ι) (c z : ℂ) :
    matrixLaurent (c • ∑ i ∈ s, M i) z = c * ∑ i ∈ s, matrixLaurent (M i) z := by
  classical
  have hs (d : ℤ) : genTrace (∑ i ∈ s, M i) d = ∑ i ∈ s, genTrace (M i) d := by
    induction s using Finset.induction_on with
    | empty => simp [genTrace]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,LaurentDefs.genTrace_add,ih]
  unfold matrixLaurent
  simp only [genTrace_smul, hs, mul_assoc, sum_mul]
  rw [← mul_sum,sum_comm]

variable [Fintype ι]

/-- Symmetric real coefficients obtained by taking the real parts of
the diagonal sums of the aggregated Gram matrix. -/
def poly (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) (j : Fin n) : ℝ :=
  (genTrace (aggregate a F t) (j.val:ℤ)).re

/-- Neither normalization nor a grid restriction is needed for positivity. -/
theorem poly_positive (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ) :
    Positive (poly a F t) :=
  fun _ hz => laurentEval_real_genTrace_nonneg _ (gram_psd a F t) hz

variable [NeZero n]

/-- The zeroth coefficient is the mean over input norms. -/
theorem poly_mean (a : ι → Fin n) {F : Fin n → QState ι}
    (h : ∀ j, Normalized (F j)) (t : ℕ) : poly a F t 0 = 1 := by
  simp [poly,genTrace_zero,gram_trace a h t]

/-- The initial coefficients agree at every index with the prescribed Fejér input. -/
theorem poly_start (a : ι → Fin n) {F : Fin n → QState ι}
    (h : ∀ j, Normalized (F j)) (hc : ∀ j, F j = F 0) :
    poly a F 0 = fejerCoeffs n := by
  funext j
  rw [poly,gram_start a h hc,genTrace_onesDiv,abs_of_nonneg (by positivity),
    ite_eq_left (by exact_mod_cast j.isLt)]
  simp [fejerCoeffs]

/-- At a transition frequency the local twists from all addresses disappear. -/
theorem gram_grid (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ)
    {z : ℂ} (hz : z^n = (-1:ℂ)^t) :
    matrixLaurent (aggregate a F t) z = power F z := by
  have h := norm_eq_one_of_twisted_root (NeZero.pos n) t hz
  rw [aggregate,sum_eval,power,inner_self]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [matrixLaurent_outer_eq_abs_sq _ h]
  change ((‖tiPolyEval (row a F t i) z‖ ^ 2 : ℝ) : ℂ) = _
  simp [row_eval a F t i hz,h]

/-- The twisted-grid values depend only on the input states and do
not require a translation-invariant working register. -/
theorem poly_grid (a : ι → Fin n) (F : Fin n → QState ι) (t : ℕ)
    {z : ℂ} (hz : z^n = (-1:ℂ)^t) :
    laurentEval (poly a F t) z = profile F z := by
  have hc : (star z)^n = (-1:ℂ)^t := by rw [← star_pow,hz];simp
  unfold poly
  rw [laurentEval_real_genTrace _ (gram_psd a F t).isHermitian
    (norm_eq_one_of_twisted_root (NeZero.pos n) t hz),gram_grid a F t hz,gram_grid a F t hc]
  rfl

end Qatlib.Papers.OrderedSearch06.MainResults.General
