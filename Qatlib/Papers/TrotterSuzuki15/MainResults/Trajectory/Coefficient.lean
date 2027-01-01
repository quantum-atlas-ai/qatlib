/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized coefficient inequality for arbitrary commutator measurements
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq I] in
/-- For any real-linear readout, the norm of the order-n coefficient
is bounded by the worst seeded commutator action times m^n/n!, with
m the length of the conjugating word. -/
theorem coefficient (xs : List (Matrix I I ℂ)) (B : Matrix I I ℂ)
    (n : ℕ) (L : Matrix I I ℂ →ₗ[ℝ] E) {c : ℝ}
    (h : ∀ w : List (Matrix I I ℂ), w.length = n → (∀ Y ∈ w, Y ∈ xs) →
      ‖L (pfNestedCommList (B::w))‖ ≤ c) :
    ‖L (pfConjCoeff xs B n)‖ ≤ weight xs.length n * c := by
  induction xs generalizing n L with
  | nil =>
    cases n with
    | zero => simpa [weight,pfConjCoeff,pfNestedCommList] using h [] rfl (by simp)
    | succ n => simp [pfConjCoeff,weight]
  | cons X xs ih =>
    rw [pfConjCoeff,map_sum,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_comm (xs.length : ℝ) 1,← convolution,Finset.sum_mul]
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => ?_
    have ht : ‖L (pfAdPower X (pfConjCoeff xs B (n-j.val)) j.val)‖ ≤
        weight xs.length (n-j.val) * c := by
      refine ih (n-j.val) (L.comp (pfAdPowerLinear X j.val)) ?_
      intro w hw hm
      change ‖L (pfAdPower X (pfNestedCommList (B::w)) j.val)‖ ≤ _
      rw [← pfNestedCommList_append_replicate]
      apply h
      · rw [List.length_append,List.length_replicate,hw]
        omega
      intro Y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact List.mem_cons_of_mem X (hm Y hy)
      exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp hy).2)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
    simpa only [weight,one_pow,one_div] using
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (j.val.factorial:ℝ)⁻¹)

/-- Norm of a single matrix commutator with an operator of norm at
most M. This estimate is used only for absolute convergence. -/
theorem comm_bound {X : Matrix I I ℂ} (B : Matrix I I ℂ) {M : ℝ} (h : ‖X‖ ≤ M) :
    ‖pfComm X B‖ ≤ 2*M*‖B‖ := by
  refine (norm_sub_le _ _).trans ?_
  have hm := mul_le_mul_of_nonneg_right h (norm_nonneg B)
  linarith only [hm,norm_mul_le X B,norm_mul_le B X]

/-- Repeated application of a single commutator admits a geometric
operator majorant. -/
theorem ad_bound {X : Matrix I I ℂ} (B : Matrix I I ℂ) (n : ℕ) {M : ℝ}
    (h : ‖X‖ ≤ M) : ‖pfAdPower X B n‖ ≤ (2*M)^n * ‖B‖ := by
  have hm := (norm_nonneg X).trans h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pfAdPower_succ,pow_succ',mul_assoc]
    exact (comm_bound _ h).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
