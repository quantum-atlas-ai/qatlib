/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.AppendixIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two second-order series differ but both obey the stated majorant

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Appendix

open PhaseCircuit Filter Set
variable {C : ℝ}


/-- The printed denominator is larger term by term. -/
theorem term_le (hx : 0 ≤ x) (n : ℕ) : printedTerm x n ≤ integrated x n := by
  unfold printedTerm integrated
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- The exact discrepancy is at least one quarter of the square of the argument. -/
theorem discrepancy (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    x^2/4 ≤ area x - ∑' n, printedTerm x n := by
  have h := integrated_sum hx hu
  have hf := Summable.of_nonneg_of_le (fun n => by unfold printedTerm;positivity)
    (term_le hx) h.summable
  have hh := (h.sub hf.hasSum)
  have ht := hh.summable.sum_le_tsum {0} (fun n _ => sub_nonneg.mpr (term_le hx n))
  rw [hh.tsum_eq,Finset.sum_singleton] at ht
  refine le_trans (le_of_eq ?_) ht
  norm_num [printedTerm,integrated]
  ring

/-- At positive arguments the equality in the display is false. -/
theorem unequal (hx : 0 < x) (hu : x ≤ 1/2) : (∑' n, printedTerm x n) < area x :=
  sub_pos.mp (lt_of_lt_of_le (by positivity) (discrepancy hx.le hu))

/-- The omitted tail begins at the cubic order and has coefficients at most one sixth. -/
theorem tail_term (hx : 0 ≤ x) (n : ℕ) : integrated x (n+1) ≤ x^3/6*x^n := by
  unfold integrated
  rw [show n+1+2=n+3 by omega,pow_add,show x^3/6*x^n = x^n*x^3/6 by ring]
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- The error in identifying the two functions leaves the advertised upper bound intact. -/
theorem second_upper (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    area x ≤ x^2/2*(1+x) ∧ (∑' n, printedTerm x n) ≤ x^2/2*(1+x) := by
  have ha := integrated_sum hx hu
  have h₀ : integrated x 0 = x^2/2 := by norm_num [integrated]
  have hh := (summable_nat_add_iff 1).mpr ha.summable
  have hm := (hasSum_geometric_of_lt_one hx (by linarith)).mul_left (x^3/6)
  have hb := hh.tsum_le_tsum (tail_term hx) hm.summable
  rw [hm.tsum_eq] at hb
  have ht : (1-x)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have he := ha.summable.tsum_eq_zero_add
  rw [ha.tsum_eq,h₀] at he
  have hi : area x ≤ x^2/2*(1+x) := by
    linarith only [he,hb,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ x^3/6),
      show 0 ≤ x^3 by positivity]
  exact ⟨hi,by linarith only [hi,discrepancy hx hu,sq_nonneg x]⟩

end Appendix

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
