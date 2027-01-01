/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Transfer
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coefficients of the two sign models in Corollary 5

The mean and the squared highest coefficient are deterministic
even though every instance uses independent random signs. Lower
coefficients of a single SAT predicate need not be independent.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Walsh

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.CSPFamily

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}

/-- The exact signed coefficient of the full XOR scope. -/
theorem xor_top (hs : S.Nonempty) (a : ℝ) :
    coeff (xorPredicate S a).val S = a/2 := by
  have he : (xorPredicate S a).val = fun x => 1/2 - (-a/2)*charFun S x := by
    funext x
    simp only [xorPredicate]
    ring
  rw [he,sub,constant _ hs,smul,orthogonal,ite_eq_left rfl]
  ring

/-- The square does not depend on the XOR sign. -/
theorem xor_square (hs : S.Nonempty) (p : Bool) :
    coeff (xorPredicate S (sgn p)).val S ^ 2 = 1/4 := by
  rw [xor_top hs]
  cases p <;> norm_num

omit [Fintype V] [DecidableEq V] in
/-- The falsifying pattern contributes one character per subset,
all with the same absolute coefficient. -/
theorem sat_expansion (S : Finset V) (σ x : V → Bool) :
    ksatVal S σ x =
    1 - (1/(2:ℝ)^S.card) * ∑ T ∈ S.powerset, charFun T σ * charFun T x := by
  rw [ksatVal,Finset.prod_div_distrib,Finset.prod_const,kernel,div_eq_mul_inv,
    one_div,mul_comm]

/-- Every SAT projection, including the constant and outside
coefficients. -/
theorem sat_coeff (S : Finset V) (σ : V → Bool) (T : Finset V) :
    coeff (ksatPredicate S σ).val T =
      (if T = ∅ then 1 else 0) -
      (1/(2:ℝ)^S.card) * (if T ⊆ S then charFun T σ else 0) := by
  have he : (ksatPredicate S σ).val = fun x => 1 - (1/(2:ℝ)^S.card) *
      ∑ R ∈ S.powerset, charFun R σ * charFun R x := funext (sat_expansion S σ)
  rw [he,sub,smul,project S.powerset (fun R => charFun R σ)]
  have h₀ : (fun _ : V → Bool => (1:ℝ)) = charFun (∅ : Finset V) := by
    funext x
    simp [charFun]
  rw [h₀,orthogonal]
  simp only [Finset.mem_powerset,eq_comm]

/-- The baseline of every SAT clause equals one minus 2⁻ᵏ. -/
theorem sat_mean (S : Finset V) (σ : V → Bool) :
    constraintMean (ksatPredicate S σ) = 1 - 1/(2:ℝ)^S.card := by
  rw [constraintMean,← empty,sat_coeff]
  simp [charFun]

/-- The full-scope SAT coefficient has squared magnitude 4⁻ᵏ. -/
theorem sat_square (hs : S.Nonempty) (σ : V → Bool) :
    coeff (ksatPredicate S σ).val S ^ 2 = 1/(4:ℝ)^S.card := by
  rw [sat_coeff,ite_eq_right hs.ne_empty,ite_eq_left (Finset.Subset.refl _),zero_sub,neg_sq,
    mul_pow,show charFun S σ ^ 2 = 1 by rw [sq,mul_self],mul_one,div_pow,one_pow,
    pow_right_comm]
  norm_num

end Qatlib.Papers.QAOACSP16.MainResults.Walsh
