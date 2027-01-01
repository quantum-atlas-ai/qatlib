/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Model
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collective and relative quadratic sectors of the printed Hamiltonian
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


/-- The diagonal sum with its common skew coefficient outside. -/
theorem diagonal_formula (x : Fin M → Operator D) :
    diagonalPart x = (-Complex.I/2) • (∑ i, x i*x i) := by
  simp only [diagonalPart,square,Finset.smul_sum]

/-- Squaring the unnormalized collective coordinate gives the
diagonal squares and all ordered off-diagonal products. -/
theorem collective_square (x : Fin M → Operator D) :
    (∑ i, x i)*(∑ i, x i) = (∑ i, x i*x i) + interaction x := by
  rw [Finset.sum_mul,interaction,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin M) : x i*x j =
      (if i = j then x i*x i else 0) + pairTerm x i j := by
    by_cases he : i = j <;> simp [pairTerm,he]
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun j _ => h j),Finset.sum_add_distrib]
  simp

/-- The collective position shear uses only the diagonal
position squares and the original position interactions. -/
theorem collective_formula (x : Fin M → Operator D) :
    collective x = (M:ℝ)⁻¹ • (diagonalPart x +
      (-1/2:ℝ) • (Complex.I • interaction x)) := by
  rw [collective,square,collective_square,smul_add,diagonal_formula,
    ← Complex.coe_smul (-1/2:ℝ),← mul_smul]
  rw [show ((-1/2:ℝ):ℂ)*Complex.I = -Complex.I/2 by push_cast;ring]

/-- Recovering the interaction from the collective projection.
Here M must be positive for the inverse normalization. -/
theorem recover_interaction (x : Fin M → Operator D) (hm : 0 < M) :
    Complex.I • interaction x =
      (2:ℝ) • diagonalPart x - (2*M:ℝ) • collective x := by
  have hc : (M:ℝ) • collective x = diagonalPart x + (-1/2:ℝ) • (Complex.I • interaction x) := by
    rw [collective_formula,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  rw [mul_smul,hc]
  generalize Complex.I • interaction x = Z
  module

/-- The signed generator has the three physical pieces with
the relative signs printed on page 4. -/
theorem generator_formula (x p : Fin M → Operator D) (κ : ℝ) :
    target x p κ = diagonalPart p + diagonalPart x + κ • (Complex.I • interaction x) := by
  rw [target,hamiltonian,smul_sub,← mul_smul,Finset.sum_add_distrib,smul_add,
    diagonal_formula,diagonal_formula,smul_comm (-Complex.I) κ,neg_smul,smul_neg,
    sub_neg_eq_add,show -Complex.I*(1/2) = -Complex.I/2 by ring]

/-- Squared frequency of the collective coordinate. It is
negative for the printed coupling whenever M ≥ 2. -/
def centerRate (M : ℕ) (κ : ℝ) := 1+2*κ-2*κ*M

/-- Squared frequency on the relative-coordinate subspace. -/
def relativeRate (κ : ℝ) := 1+2*κ

/-- The exact decomposition into collective and relative parts.
This identity uses the full operator on the common domain. -/
theorem split_target (x p : Fin M → Operator D) (hm : 0 < M) (κ : ℝ) :
    target x p κ = collective p + centerRate M κ • collective x +
      (relative p + relativeRate κ • relative x) := by
  rw [generator_formula,recover_interaction x hm,relative,relative,centerRate,relativeRate]
  module

/-- A uniform upper bound on both frequency parameters for the
ordered and unordered readings and all intermediate couplings. -/
theorem rate_bounds (M : ℕ) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1) :
    centerRate M κ ≤ 3 ∧ relativeRate κ ≤ 3 := by
  unfold centerRate relativeRate
  constructor <;> linarith [show (0:ℝ) ≤ 2*κ*M by positivity]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
