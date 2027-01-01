/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Schedule
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# Extract word weights directly from elementary generating polynomials
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

open Polynomial
open Matrix
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {A I J : Type} {D r h k l m q : ℕ}

/-- A unit bypass and one aggregate nontrivial coefficient mass. -/
def binomial (x : ℝ) : Polynomial ℝ := C x * X + 1

theorem binomial_coeff (x : ℝ) (r k : ℕ) :
    (binomial x ^ r).coeff k = (r.choose k:ℝ) * x^k := by
  rw [binomial,add_pow,finsetSum_coeff]
  simp only [one_pow,mul_one,mul_pow,← C_pow,← C_eq_natCast,coeff_mul_C,coeff_C_mul]
  rw [Finset.sum_eq_single k]
  · rw [coeff_X_pow_self,mul_one,mul_comm]
  · intro i _ hi
    simp [coeff_X_pow,Ne.symm hi]
  · intro hk
    simp only [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

variable [Fintype I]

/-- A coefficient counts weighted words of exactly the designated cost. -/
theorem word_coeff (f : Fin r → I → ℝ) (d : Fin r → I → ℕ) (l : ℕ) :
    (∏ i, ∑ x, C (f i x) * (X : Polynomial ℝ)^(d i x)).coeff l =
      ∑ a : Fin r → I, if (∑ i, d i (a i)) = l then ∏ i, f i (a i) else 0 := by
  rw [Fintype.prod_sum (κ:=fun _ => I),finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum,coeff_C_mul,
    coeff_X_pow]
  simp only [eq_comm (a:=l),mul_ite,mul_one,mul_zero]

variable [DecidableEq I]

/-- All labels other than the distinguished one contribute to the
coefficient of X. -/
theorem one_site (z : I) (f : I → ℝ) (hz : f z = 1) :
    ∑ x, C (f x) * (X : Polynomial ℝ)^(bit z x) = binomial ((∑ x, f x) - 1) := by
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ z),
    ←Finset.sum_erase_add _ f (Finset.mem_univ z),hz,add_sub_cancel_right,binomial,
    map_sum,Finset.sum_mul]
  simp only [bit,ite_true,pow_zero,map_one,mul_one]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun x hx => ?_)
  rw [ite_eq_right (Finset.mem_erase.mp hx).1,pow_one]

theorem count_law (z : I) (f : I → ℝ) (hz : f z = 1) (r k : ℕ) :
    ∑ a : Fin r → I, (if count z a = k then ∏ i, f (a i) else 0) =
      (r.choose k:ℝ) * ((∑ x, f x) - 1)^k := by
  change (∑ a : Fin r → I, if (∑ i, bit z (a i)) = k then ∏ i, f (a i) else 0) = _
  rw [←word_coeff (fun _ => f) (fun _ => bit z),one_site z f hz,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,binomial_coeff]

end Qatlib.Papers.LindbladSim16.MainResults.Mass
