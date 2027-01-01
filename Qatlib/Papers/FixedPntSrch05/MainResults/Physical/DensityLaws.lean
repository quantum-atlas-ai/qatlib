/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ReducedState
public import Qatlib.Foundations.Information.States.PureStateMath.MixedState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positivity, normalization and the density in register coordinates

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

open PolymorphicPartialTrace
open scoped ComplexOrder

omit [DecidableEq I] in
/-- Every unnormalized pure branch is positive semidefinite. -/
theorem positive (v : QState I) : (outerProduct v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

omit [DecidableEq I] in
/-- Trace gives exactly the unnormalized Born mass. -/
theorem branch_trace (v : QState I) : Matrix.trace (outerProduct v) = (total v:ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,total,outerProduct,Matrix.of_apply,
    Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The measured mixture defines a physical state for each budget. -/
theorem mixed (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    (density M ψ q).PosSemidef ∧ (density M ψ q).trace = 1 := by
  constructor
  · exact (Matrix.posSemidef_sum _ (fun j _ => positive (halt M ψ j))).add (positive _)
  · rw [density,trace_add,trace_sum]
    simp only [branch_trace,← Complex.ofReal_sum,← Complex.ofReal_add]
    exact_mod_cast exhaustive M h q

omit [DecidableEq I] [Fintype I] in
/-- Positivity survives discarding the ancilla on arbitrary finite data labels. -/
theorem forget {A : Matrix (Bool × I) (Bool × I) ℂ} (h : A.PosSemidef) :
    (partialTraceLeft A).PosSemidef := by
  have he : partialTraceLeft A =
      ∑ b : Bool, A.submatrix (Prod.mk b) (Prod.mk b) := by
    ext i j
    simp [Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun b _ => h.submatrix _

/-- The returned data density has unit trace and no negative directions.
This applies to arbitrary input phases and includes a zero budget. -/
theorem physical (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    (reported M ψ q).PosSemidef ∧ (reported M ψ q).trace = 1 := by
  obtain ⟨hp,ht⟩ := mixed (select M) (normalized half_coin.1 h) q
  exact ⟨forget hp,(trace_partialTraceLeft _).trans ht⟩

/-- Interface with the library's dimension-indexed density predicate. -/
theorem library (M : Fin n → Bool) {v : QState (Fin n)} (h : Normalized v) (q : ℕ) :
    IsDensityOperator (reported M v q) :=
  physical _ h q

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
