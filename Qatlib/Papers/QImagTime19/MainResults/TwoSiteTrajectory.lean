/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TwoSiteTerm
public import Qatlib.Papers.QImagTime19.MainResults.ProductClustering
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# A product input and product output with a nonzero change at both sites

For a single genuine two-site term and a single Trotter step, take
β = log(4/3). The unnormalized output is (16,12,12,9)/24 and the
normalization factor is 25/24. The resulting product vector has
one-qubit amplitudes 4/5 and 3/5 at both sites. There are no other
intermediate Trotter states to check in Equation (24).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TwoSiteTrajectory

open Matrix
open Qatlib.Papers.QImagTime19.MainResults.TwoSiteTerm
open Qatlib.Papers.QImagTime19.MainResults.ProductClustering
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

/-- One time step with `n = m = 1`. -/
def beta : ℝ := Real.log (4 / 3)

/-- The step obeys the size restriction on p. 8. -/
theorem beta_small : 0 < beta ∧ 2 * beta ≤ 1 := by
  exact ⟨Real.log_pos (by norm_num),
    by unfold beta; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]⟩

/-- The uniform two-qubit state. -/
def initial : State Register := (EuclideanSpace.equiv _ ℂ).symm (fun _ => 1/2)

/-- Single-site factor of the normalized output. -/
def digit (b : Bool) : ℂ := if b then 3/5 else 4/5

/-- The two-site product of the indicated single-site factors. -/
def finalState : State Register :=
  (EuclideanSpace.equiv _ ℂ).symm fun x => digit (x 0) * digit (x 1)

/-- The actual ideal Trotter sequence, with just one Hamiltonian term. -/
def path : ℕ → State Register :=
  trotterSeq (m := 1) (fun _ => term) beta initial

/-- Both endpoint states are products across the individual physical sites. -/
theorem endpoints : Product initial ∧ Product finalState := by
  constructor
  · refine ⟨fun i _ => if i = 0 then 1 / 2 else 1, fun x => ?_⟩
    simp [initial, amp]
  · refine ⟨fun _ => digit, fun x => ?_⟩
    simp [finalState, amp, Fin.prod_univ_two]

/-- Unit norm of the input. -/
theorem initial_norm : ‖initial‖ = 1 := by
  have h : ‖initial‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, TwoSiteTerm.sum]
    norm_num [initial]
  nlinarith [norm_nonneg initial]

private def low (x : Register) : ℂ := if x 0 || x 1 then 0 else 1/2
private def mid (x : Register) : ℂ := if x 0 = x 1 then 0 else 1/2
private def high (x : Register) : ℂ := if x 0 && x 1 then 1/2 else 0

private theorem components : (EuclideanSpace.equiv _ ℂ) initial = low + mid + high := by
  funext x
  obtain ⟨a,b,rfl⟩ := TwoSiteTerm.cases x
  cases a <;> cases b <;> simp [point, initial, low, mid, high]

private theorem modes :
    term *ᵥ low = (-1 : ℂ) • low ∧ term *ᵥ mid = (0 : ℂ) • mid ∧
      term *ᵥ high = (1 : ℂ) • high := by
  refine ⟨?_,?_,?_⟩ <;> funext x <;> obtain ⟨a,b,rfl⟩ := TwoSiteTerm.cases x <;>
    rw [Matrix.mulVec, dotProduct, TwoSiteTerm.sum] <;>
    cases a <;> cases b <;> norm_num [low, mid, high, term, point]

private theorem eigen {u : Register → ℂ} {z : ℂ} (h : term *ᵥ u = z • u) :
    filterOp term beta *ᵥ u = Complex.exp (-(beta : ℂ) * z) • u := by
  apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
  rw [Matrix.smul_mulVec, h, ← smul_assoc, Complex.real_smul, Complex.ofReal_neg]

/-- Exact action of the unnormalized exponential on the supplied input. -/
theorem filtered :
    act (filterOp term beta) initial = (25 / 24 : ℂ) • finalState := by
  have hb : Complex.exp (beta : ℂ) = 4/3 := by
    rw [beta, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  apply (EuclideanSpace.equiv _ ℂ).injective
  rw [act, ContinuousLinearEquiv.apply_symm_apply, components, Matrix.mulVec_add,
    Matrix.mulVec_add, eigen modes.1, eigen modes.2.1, eigen modes.2.2,
    neg_mul_neg, mul_zero, mul_one, mul_one, Complex.exp_neg, hb, Complex.exp_zero]
  funext x
  obtain ⟨a,b,rfl⟩ := TwoSiteTerm.cases x
  cases a <;> cases b <;> norm_num [finalState, digit, low, mid, high, point]

/-- Unit norm of the output product. -/
theorem final_norm : ‖finalState‖ = 1 := by
  have h : ‖finalState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, TwoSiteTerm.sum]
    norm_num [finalState, digit, point, norm_mul]
  nlinarith [norm_nonneg finalState]

/-- Actual normalization and endpoint of the one-step evolution. -/
theorem evolved : path 1 = finalState := by
  change normalize (act (filterOp term beta) initial) = _
  rw [filtered, normalize, norm_smul, final_norm, mul_one, smul_smul]
  norm_num

/-- Equation (24) holds for both endpoints at every positive length,
including arbitrarily small upper bounds. -/
theorem all_steps (C : ℝ) (s : ℕ) (hs : s ≤ 1) : Clustering line C (path s) := by
  interval_cases s
  · exact all_lengths initial_norm endpoints.1 line C
  · rw [evolved]
    exact all_lengths final_norm endpoints.2 line C

end Qatlib.Papers.QImagTime19.MainResults.TwoSiteTrajectory
