/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Coherence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial and terminal bounds for a common decoder

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}

/-- A wrong terminal answer costs one branch mass. -/
def missed (x y : Fin n) (A : Operator d) := if y=x then (0:ℝ) else mass A

/-- Full terminal bound with the same decoder at every candidate.
The positive slack t will tend to zero for exact stopping machines. -/
theorem terminal (S : Finset (Fin n)) (A : Fin n → Operator d)
    (y : Fin n) {t : ℝ} (ht : 0<t) :
    coherence S A ≤ ∑ x ∈ S, ((1+t)*mass (A x) + ((1+t)/t)*S.card*missed x y (A x)) := by
  let f := fun (i j : Fin d) (x : Fin n) =>
    (1+t)*‖A x i j‖^2 + ((1+t)/t)*S.card*(if y=x then (0:ℝ) else ‖A x i j‖^2)
  have he (x) : ∑ i, ∑ j, f i j x =
      (1+t)*mass (A x)+((1+t)/t)*S.card*missed x y (A x) := by
    by_cases h : y=x <;>
      simp [f,h,missed,entries,sum_add_distrib,← Finset.mul_sum]
  simp_rw [← he]
  rw [coherence,entries,sum_comm (s := S)]
  simp only [Matrix.sum_apply]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro j _
  simpa only [f,sum_add_distrib,← Finset.mul_sum] using
    report S (fun x => A x i j) y ht

/-- Starting all programs at one density factor gives quadratic coherence. -/
theorem common (S : Finset (Fin n)) (A : Operator d) (h : mass A = 1) :
    coherence S (fun _ => A) = (S.card:ℝ)^2 := by
  rw [coherence,entries]
  simp only [Matrix.sum_apply]
  simp only [sum_const,nsmul_eq_mul,norm_mul,
    Complex.norm_natCast,mul_pow,← Finset.mul_sum]
  rw [← entries,h,mul_one]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
