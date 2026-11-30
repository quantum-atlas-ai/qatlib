/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Forrelation14.MainResults.ForrelationModel
import Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Interference readout for two-function Forrelation

[AaronsonAmbainis2014Forrelation], Proposition 6
([arXiv:1411.5729v1](https://arxiv.org/html/1411.5729v1)).
After preparing the two signed uniform branches, one branch receives the
normalized Walsh transform. The plus control amplitude is half the sum of
the branch amplitudes. The two branch norms and their overlap determine its
Born probability.
-/

@[expose] public section

open Qatlib.Papers.Forrelation14.MainResults.Model
open scoped Matrix BigOperators

namespace Qatlib.Papers.Forrelation14.MainResults

/-- The sign character on residues modulo two. -/
private def paritySign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The parity character maps addition to multiplication. -/
private theorem parity_add (a b : ZMod 2) :
    paritySign (a + b) = paritySign a * paritySign b := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
    norm_num [paritySign, show (1 : ZMod 2) + 1 = 0 by decide,
      show (1 : ZMod 2) ≠ 0 by decide]
  decide

/-- The parity sign of a finite sum is the product of its signs. -/
private theorem parity_sum {I : Type*} (s : Finset I) (g : I → ZMod 2) :
    paritySign (∑ i ∈ s, g i) = ∏ i ∈ s, paritySign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paritySign]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, parity_add, ih]

/-- The mod-two inner-product character equals the coordinate product kernel. -/
private theorem walsh_eq_kernel {n : ℕ} (x y : Cube n) :
    walsh x y = Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT.walshKernel x y := by
  change paritySign (∑ i, bitVal (x i) * bitVal (y i)) =
    ∏ i, if x i && y i then (-1 : ℝ) else 1
  rw [parity_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> norm_num [hx, hy, bitVal, paritySign]

/-- Walsh characters are symmetric in their two register inputs. -/
private theorem walsh_comm {n : ℕ} (x y : Cube n) : walsh x y = walsh y x := by
  unfold walsh dot
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm (bitVal (x i)) (bitVal (y i))

/-- The unnormalized Walsh transform in the computational basis. -/
private noncomputable def walshMatrix (n : ℕ) : Matrix (Cube n) (Cube n) ℝ :=
  Matrix.of walsh

/-- The unnormalized Walsh matrix has Gram matrix `2^n I`. -/
private theorem walsh_gram (n : ℕ) :
    (walshMatrix n)ᵀ * walshMatrix n =
      ((2 : ℝ) ^ n) • (1 : Matrix (Cube n) (Cube n) ℝ) := by
  classical
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, walshMatrix, Matrix.of_apply]
  have h (x : Cube n) : walsh x i * walsh x j =
      Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT.walshKernel i x *
        Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT.walshKernel j x := by
    rw [walsh_comm x i, walsh_comm x j, walsh_eq_kernel, walsh_eq_kernel]
  simp_rw [h]
  rw [Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT.walsh_orthogonality]
  split_ifs <;> simp

/-- The Walsh transform multiplies the squared coefficient mass by `2^n`. -/
private theorem walsh_mass {n : ℕ} (v : Cube n → ℝ) :
    (∑ x, ((walshMatrix n *ᵥ v) x) ^ 2) =
      (2 : ℝ) ^ n * ∑ x, (v x) ^ 2 := by
  classical
  let W := walshMatrix n
  simp only [pow_two]
  change (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = (2 : ℝ) ^ n * (v ⬝ᵥ v)
  calc
    (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = (v ᵥ* Wᵀ) ⬝ᵥ (W *ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Wᵀ *ᵥ (W *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = _ := by
      rw [Matrix.mulVec_mulVec, show Wᵀ * W = _ from walsh_gram n,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- The branch with the additional Hadamard uses the normalized Walsh image. -/
noncomputable def walshBranch {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℝ :=
  (∑ y, walsh x y * sign (f y)) / (2 : ℝ) ^ n

/-- The branch with only the sign oracle is a signed uniform register. -/
noncomputable def signedUniformBranch {n : ℕ} (g : Cube n → Bool) (x : Cube n) : ℝ :=
  sign (g x) / Real.sqrt ((2 : ℝ) ^ n)

/-- A sign function has squared coefficient mass equal to the size of its cube. -/
private theorem sign_mass {n : ℕ} (g : Cube n → Bool) :
    (∑ x, (sign (g x)) ^ 2) = (2 : ℝ) ^ n := by
  have hs (x : Cube n) : sign (g x) ^ 2 = 1 := by
    cases hg : g x <;> norm_num [sign, hg]
  simp [hs, Cube]

/-- The transformed branch has unit squared norm. -/
theorem walsh_branch_mass {n : ℕ} (f : Cube n → Bool) :
    (∑ x, walshBranch f x ^ 2) = 1 := by
  simp only [walshBranch, div_pow, ← Finset.sum_div]
  change (∑ x, ((walshMatrix n *ᵥ (fun y => sign (f y))) x) ^ 2) /
    ((2 : ℝ) ^ n) ^ 2 = 1
  rw [walsh_mass, sign_mass, ← pow_two, div_self (by positivity)]

/-- The signed uniform branch has unit squared norm. -/
theorem signed_uniform_branch_mass {n : ℕ} (g : Cube n → Bool) :
    (∑ x, signedUniformBranch g x ^ 2) = 1 := by
  simp only [signedUniformBranch, div_pow, ← Finset.sum_div]
  rw [sign_mass, Real.sq_sqrt (by positivity), div_self (by positivity)]

/-- The overlap of the two branches is the two-function Forrelation functional. -/
theorem branch_overlap_eq_forrelation {n : ℕ} (f g : Cube n → Bool) :
    (∑ x, walshBranch f x * signedUniformBranch g x) = forrelation f g := by
  simp only [walshBranch, signedUniformBranch, div_mul_div_comm, Finset.sum_mul, ← Finset.sum_div,
    forrelation, forrelationNorm]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [walsh_comm x y]
  ring

/-- The two-function case of the plus-control probability in Proposition 6. -/
theorem two_function_plus_probability {n : ℕ} (f g : Cube n → Bool) :
    (∑ x, ((walshBranch f x + signedUniformBranch g x) / 2) ^ 2) =
      (1 + forrelation f g) / 2 := by
  have h (x : Cube n) : ((walshBranch f x + signedUniformBranch g x) / 2) ^ 2 =
      (walshBranch f x ^ 2 + signedUniformBranch g x ^ 2 +
        2 * (walshBranch f x * signedUniformBranch g x)) / 4 := by ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    walsh_branch_mass, signed_uniform_branch_mass, branch_overlap_eq_forrelation]
  ring

end Qatlib.Papers.Forrelation14.MainResults
