/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.TimeProducts.ProductErrors
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.StationaryExample
import Mathlib.Tactic.Linarith

/-!
# A persistent error in the printed right endpoint of Eq. (67)

For the three terms A, B and −B, the middle three exponentials
cancel. The right endpoint printed on p. 15 of arXiv:1901.07653v3
leaves a factor of three halves in the effective total time. This
fails even for Hermitian single-qubit terms of norm at most one.
The paired half-step word has no error on the same instance.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Endpoint

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder

variable {I : Type} [Fintype I] [DecidableEq I]
open Filter Topology Asymptotics
open Palindrome ProductErrors FilterScale
open QLanczosBound.Trajectory QLanczosBound.StationaryExample

omit [Fintype I] [DecidableEq I] in
private theorem half_time (A : Matrix I I ℂ) (τ : ℝ) :
    (-τ) • half A = (-(τ/2)) • A := by
  rw [half,smul_smul]
  congr 1
  ring

private theorem central (B : Matrix I I ℂ) (τ : ℝ) :
    suzukiExponentialWord (Palindrome.symmetric [B] (-B)) (-τ) = 1 := by
  have hb : (-τ) • (-B) = (-(-τ)) • B := by simp [neg_smul]
  simp only [suzukiExponentialWord,Palindrome.symmetric,List.map_cons,List.map_nil,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.prod_cons,List.prod_nil,Matrix.mul_one,half_time,hb]
  change filterOp B (τ/2) * (filterOp B (-τ) * filterOp B (τ/2)) = 1
  rw [← filter_add,← filter_add,show τ/2+(-τ+τ/2)=0 by ring]
  simp [filterOp,NormedSpace.exp_zero]

/-- Five printed factors, with the middle three canceling identically.
There is no commutativity assumption on A and B. -/
theorem printed_step (A B : Matrix I I ℂ) (τ : ℝ) :
    suzukiExponentialWord (printed A [B] (-B)) (-τ) = filterOp A (3*τ/2) := by
  have he := central B τ
  unfold suzukiExponentialWord at he
  rw [printed,suzukiExponentialWord,List.map_cons,List.map_append,List.prod_cons,List.prod_append,
    he,Matrix.one_mul,List.map_singleton,List.prod_singleton,half_time]
  change filterOp A (τ/2) * filterOp A τ = _
  rw [← filter_add,show τ/2+τ=3*τ/2 by ring]

/-- Correcting the right endpoint restores the exact evolution here. -/
theorem corrected_step (A B : Matrix I I ℂ) (τ : ℝ) :
    suzukiExponentialWord (Palindrome.symmetric [A,B] (-B)) (-τ) = filterOp A τ := by
  have he := central B τ
  unfold suzukiExponentialWord at he
  rw [outer,suzukiExponentialWord,List.map_cons,List.map_append,List.prod_cons,List.prod_append,
    he,Matrix.one_mul,List.map_singleton,List.prod_singleton,half_time]
  change filterOp A (τ/2) * filterOp A (τ/2) = _
  rw [← filter_add,add_halves]

/-- The printed and corrected total products at the same β and step count. -/
theorem products (A B : Matrix I I ℂ) (β : ℝ) {n : ℕ} (hn : 0 < n) :
    product (printed A [B] (-B)) β n = filterOp A (3*β/2) ∧
    product (Palindrome.symmetric [A,B] (-B)) β n = filterOp A β := by
  rw [product,product,printed_step,corrected_step,show 3*(β/n)/2 = (3*β/2)/n by ring]
  simp only [filterOp,← neg_div,pf_segment_ideal_pow _ _ n hn,and_self]

/-- With the one-qubit projector of the stationary QLanczos example,
all three terms satisfy the Hermitian and norm conditions. -/
theorem admissible :
    [levels,levels,-levels].sum = levels ∧
      ∀ A ∈ [levels,levels,-levels], A.IsHermitian ∧ ‖A‖ ≤ 1 := by
  have h : ‖levels‖ ≤ 1 := by
    rw [levels,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro i
    cases i <;> simp
  refine ⟨by simp,?_⟩
  intro A hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨hermitian_levels,h⟩
  · exact ⟨hermitian_levels,h⟩
  · exact ⟨hermitian_levels.neg,(norm_neg _).trans_le h⟩

/-- The error matrix is nonzero at every positive fixed total time. -/
theorem distinct {β : ℝ} (hβ : 0 < β) : filterOp levels (3*β/2) ≠ filterOp levels β := by
  intro h
  have he := congrArg (fun U => act U (EuclideanSpace.single true 1) true) h
  simp only [action,↓reduceIte,PiLp.single_eq_same,mul_one,Complex.ofReal_inj] at he
  have := Real.exp_injective he
  linarith

/-- The left-to-right word as printed has a nonzero constant defect at
fixed β. In particular, the asserted second-order error cannot hold. -/
theorem printed_not_second_order {β : ℝ} (hβ : 0 < β) :
    ¬ defect (printed levels [levels] (-levels)) levels β =O[atTop]
      (fun n : ℕ => (β/n)^2) := by
  intro h
  have hu : Tendsto (fun n : ℕ => (β/n)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat β).pow 2
  have hc : Tendsto (fun _ : ℕ => filterOp levels (3*β/2) - filterOp levels β)
      atTop (𝓝 0) := by
    refine (h.trans_tendsto hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [defect,(products levels levels β hn).1]
    rfl
  exact distinct hβ (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc))

/-- The decay exponential in the same paragraph cannot in general
be a real-time unitary. The occupied second basis amplitude contracts. -/
theorem not_real_time {β : ℝ} (hβ : 0 < β) :
    filterOp levels β ∉ Matrix.unitaryGroup Bool ℂ := by
  intro hu
  let x : State Bool := EuclideanSpace.single true 1
  have hv : act (filterOp levels β) x = (Real.exp (-β) : ℂ) • x := by
    ext i
    rw [action]
    cases i <;> simp [x]
  have hn := norm_act_unitary hu x
  rw [hv,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    show ‖x‖ = 1 by simp [x],mul_one] at hn
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ)).ne hn

end Qatlib.Papers.QImagTime19.MainResults.TimeProducts.Endpoint
