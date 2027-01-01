/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Growth

@[expose] public section

/-!
# Explicit products of the original Kraus operators

A word is read in chronological order. Its first letter acts on the
input, so its matrix factor is on the right of the product.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m r : ℕ}

variable {J : Type} [Fintype J]

/-- Matrix of a Kraus word, starting with the label at index zero. -/
def word (K : J → Operator D) : {n : ℕ} → (Fin n → J) → Operator D
  | 0, _ => 1
  | n+1, a => word K (fun i : Fin n => a i.succ) * K (a 0)

omit [Fintype J] in
theorem word_cons (K : J → Operator D) {n : ℕ} (a : Fin n → J) (j : J) :
    word K (Fin.cons j a) = word K a * K j := by
  simp only [word,Fin.cons_zero,Fin.cons_succ]

theorem sum_word {M : Type} [AddCommMonoid M] {n : ℕ} (f : (Fin (n+1) → J) → M) :
    ∑ a, f a = ∑ j, ∑ b : Fin n → J, f (Fin.cons j b) := by
  let e : (J × (Fin n → J)) ≃ (Fin (n+1) → J) := Fin.consEquiv (fun _ => J)
  rw [← e.sum_comp f,Fintype.sum_prod_type]
  rfl

/-- Matrix expansion of the nth power of a CP map, with no trace assumption. -/
theorem kraus_power (K : J → Operator D) (n : ℕ) :
    (MatrixMap.of_kraus K K : Module.End ℂ (Operator D)) ^ n =
      MatrixMap.of_kraus (word K (n := n)) (word K (n := n)) := by
  have he {L : Type} [Fintype L] (B : L → Operator D) (X : Operator D) :
      MatrixMap.of_kraus B B X = ∑ i, B i * X * (B i)ᴴ := by
    simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk]
  induction n with
  | zero =>
    ext X : 1
    rw [he,Fintype.sum_unique,word,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rfl
  | succ n ih =>
    apply LinearMap.ext
    intro X
    rw [pow_succ,Module.End.mul_apply,ih,he K X,map_sum,he,sum_word]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [he]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [word_cons,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Recurrence for the product Gram matrix in Eq. (78). -/
theorem word_gram (K : J → Operator D) (n : ℕ) :
    ∑ a : Fin (n+1) → J, (word K a)ᴴ * word K a =
      ∑ j, (K j)ᴴ * (∑ b : Fin n → J, (word K b)ᴴ * word K b) * K j := by
  rw [sum_word]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [word_cons,Matrix.conjTranspose_mul,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

end Qatlib.Papers.LindbladSim16.MainResults.Euler
