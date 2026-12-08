/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SignedWitness
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The signed comparison witness at two items

[ChildsLee2008], §6, p. 12, describes the comparison witness as nonoptimal.
At two items its positive and negative parts have traces 3/2 and 1/2, and a
feasible primal already achieves their sum. The witness is optimal at this size.
-/

public section
set_option autoImplicit false
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- At size two, the actual comparison matrix has orthogonal PSD parts of total trace two.
Every feasible signed dual pair has trace sum at least two. -/
theorem comparison_two_optimal :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = signedComparison 2 ∧ P * Q = 0 ∧
      (∀ i < 2, diagSum (P - Q) i = 1) ∧ (P + Q).trace = 2 ∧
      ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef → B.PosSemidef →
        (∀ i < 2, diagSum (A - B) i = 1) → 2 ≤ (A+B).trace := by
  let P := (3/4 : ℝ) • outerVec (fun _ : Fin 2 => (1 : ℝ))
  let Q := (1/4 : ℝ) • outerVec (![1,-1] : Fin 2 → ℝ)
  have hp : P.PosSemidef := (posSemidef_outerVec _).smul (by norm_num : (0 : ℝ) ≤ 3/4)
  have hq : Q.PosSemidef := (posSemidef_outerVec _).smul (by norm_num : (0 : ℝ) ≤ 1/4)
  have hxi : xi 1 = 1/2 := by have h := xi_succ_ratio 0; norm_num [xi_zero] at h; exact h
  have hr : P - Q = signedComparison 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, outerVec, signedComparison, lemmaSixMatrix, reversedXi, Matrix.smul_apply,
        Matrix.vecMulVec, hxi, xi_zero]
  refine ⟨P,Q,hp,hq,hr,?_,fun i hi => hr ▸ signed_comparison_diagonal_sum hi,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P,Q,outerVec,Matrix.mul_apply,Matrix.vecMulVec,Matrix.smul_apply,Fin.sum_univ_two]
  · norm_num [P,Q,outerVec,Matrix.trace,Matrix.diag,Matrix.vecMulVec,Matrix.smul_apply,
      Fin.sum_univ_two]
  · intro A B hA hB hd
    obtain ⟨γ, hg, he⟩ := (optimal_value_even 1 (by decide)).1.1
    have hval : objective 2 γ = 2 := by simpa [xi_zero] using he
    exact hval ▸ signed_weak_duality (by decide : 0 < 2) hg.2 hA hB hd

end Qatlib.Papers.AdversarySrch07.AdversarySdp
