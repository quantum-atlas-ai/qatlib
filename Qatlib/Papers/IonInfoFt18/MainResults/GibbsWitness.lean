/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # A finite Gibbs witness for the trajectory comparison

[XiongIonInfo2018], Eqs. (2) and (4), compare the pointwise information with work.
See the [fixed arXiv edition, p. 2](https://arxiv.org/pdf/1803.10423v1#page=2). The source uses work done by the system. At equal
initial and final Hamiltonian, its exponential work factor is exp(Eₙ − Eₘ) at β = 1.
The model below has two energy projectors, Gibbs preparation and a real unitary
drive. Its two exponential averages are both one even though the factors differ.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.IonInfoFt18.MainResults.GibbsWitness

set_option autoImplicit false
set_option warningAsError true

/-- Common initial and final spectrum with inverse temperature one. -/
noncomputable def energy (n : Fin 2) : ℝ :=
  if n = 0 then 0 else Real.log 2

/-- Gibbs weights normalized by the common partition function. -/
noncomputable def gibbs (n : Fin 2) : ℝ :=
  Real.exp (-energy n) / ∑ k, Real.exp (-energy k)

/-- Real amplitudes of a rotation, with initial outcome in the first argument. -/
noncomputable def amplitude (n m : Fin 2) : ℝ :=
  if n = m then Real.sqrt 3 / 2 else if n = 0 then 1 / 2 else -1 / 2

/-- The conditional projective measurement probability, given the initial outcome. -/
noncomputable def transition (n m : Fin 2) : ℝ :=
  amplitude n m ^ 2

/-- The joint distribution of the initial and final observations. -/
noncomputable def joint (n m : Fin 2) : ℝ :=
  gibbs n * transition n m

/-- The final probability obtained by marginalizing the initial Gibbs outcome. -/
noncomputable def marginal (m : Fin 2) : ℝ :=
  ∑ n, joint n m

/-- The trajectory information of the fixed paper's Eq. (2). -/
noncomputable def pointInfo (n m : Fin 2) : ℝ :=
  -Real.log (marginal m) + Real.log (transition n m)

/-- The source work exponent at β = 1 and ΔF = 0, with work done by the system. -/
noncomputable def workExponent (n m : Fin 2) : ℝ :=
  energy n - energy m

/-- The signed amplitudes are orthonormal, so this is a physical unitary transition. -/
theorem amp_orthogonal (n k : Fin 2) :
    ∑ m, amplitude n m * amplitude k m = if n = k then 1 else 0 := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases n <;> fin_cases k <;>
    norm_num [Fin.sum_univ_two, amplitude] <;> nlinarith

/-- The two normalized thermal masses for the common spectrum. -/
theorem gibbs_values : gibbs 0 = 2 / 3 ∧ gibbs 1 = 1 / 3 := by
  norm_num [gibbs, energy, Fin.sum_univ_two, Real.exp_neg, Real.exp_log]

/-- The Born transition has strictly positive entries given by the signed rotation. -/
theorem trans_values (n m : Fin 2) :
    transition n m = if n = m then 3 / 4 else 1 / 4 := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases n <;> fin_cases m <;>
    norm_num [transition, amplitude] <;> nlinarith

/-- The two final marginals are the actual Gibbs preparation pushed through the rotation. -/
theorem final_marginals : marginal 0 = 7 / 12 ∧ marginal 1 = 5 / 12 := by
  norm_num [marginal, Fin.sum_univ_two, joint, trans_values, gibbs_values.1, gibbs_values.2]

/-- Exponentiating Eq. (2) yields the ratio on every positive-probability trajectory. -/
theorem info_factor (n m : Fin 2) :
    Real.exp (-pointInfo n m) = marginal m / transition n m := by
  have hm : 0 < marginal m := by
    fin_cases m <;> norm_num [final_marginals.1, final_marginals.2]
  have ht : 0 < transition n m := by
    rw [trans_values]
    split <;> norm_num
  rw [pointInfo, neg_add_rev, neg_neg, Real.exp_add, Real.exp_neg, Real.exp_log ht,
    Real.exp_log hm, div_eq_mul_inv, mul_comm]

/-- Values of the work factor, using the work sign in the fixed source. -/
theorem work_factor (n m : Fin 2) :
    Real.exp (workExponent n m) = gibbs m / gibbs n := by
  fin_cases n <;> fin_cases m <;>
    norm_num [workExponent, energy, gibbs_values.1, gibbs_values.2, Real.exp_neg, Real.exp_log]

/-- On a zero-work event of positive probability, the two exponential factors differ. -/
theorem mismatch :
    joint 0 0 = 1 / 2 ∧ Real.exp (-pointInfo 0 0) = 7 / 9 ∧
      Real.exp (workExponent 0 0) = 1 := by
  norm_num [joint, info_factor, work_factor, final_marginals.1, trans_values, gibbs_values.1]

/-- Eq. (4) fails at the ground-to-ground trajectory of the physical Gibbs model. -/
theorem info_ne_work : pointInfo 0 0 ≠ -workExponent 0 0 := by
  intro h
  have hfactor : Real.exp (-pointInfo 0 0) = Real.exp (workExponent 0 0) := by
    rw [h, neg_neg]
  rw [mismatch.2.1, mismatch.2.2] at hfactor
  norm_num at hfactor

/-- Eq. (3) and the work average in Eq. (6) each equal one in this same model. -/
theorem both_means :
    (∑ n : Fin 2, ∑ m : Fin 2, joint n m * Real.exp (-pointInfo n m)) = 1 ∧
    (∑ n : Fin 2, ∑ m : Fin 2, joint n m * Real.exp (workExponent n m)) = 1 := by
  norm_num [Fin.sum_univ_two, joint, info_factor, work_factor, final_marginals.1,
    final_marginals.2, trans_values, gibbs_values.1, gibbs_values.2]

/-- On full support the information average factorizes into two normalized masses. -/
theorem info_mean {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (t : A → B → ℝ)
    (hp : ∑ n, p n = 1) (hq : ∑ m, q m = 1) (ht : ∀ n m, t n m ≠ 0) :
    (∑ n, ∑ m, (p n * t n m) * (q m / t n m)) = 1 := by
  calc
    _ = ∑ n, ∑ m, p n * q m := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro m _
      rw [mul_assoc, mul_div_cancel₀ _ (ht n m)]
    _ = 1 := by simp only [← Finset.mul_sum, hq, mul_one, hp]

/-- The initial Z and final X eigenvectors have these real overlap amplitudes. -/
noncomputable def zxOverlap (n m : Fin 2) : ℝ :=
  if n = 1 ∧ m = 1 then -(Real.sqrt 2 / 2) else Real.sqrt 2 / 2

/-- Their two energy bases are unbiased, so an identity drive gives uniform final outcomes. -/
theorem zx_unbiased (n m : Fin 2) : zxOverlap n m ^ 2 = 1 / 2 := by
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold zxOverlap
  split <;> nlinarith

/-- The Z-to-X equal-spectrum experiment model also separates the two trajectory factors. -/
theorem zx_mismatch :
    Real.exp (Real.log ((∑ n : Fin 2, gibbs n * zxOverlap n 1 ^ 2)) -
      Real.log (zxOverlap 0 1 ^ 2)) = 1 ∧
      Real.exp (workExponent 0 1) = 1 / 2 := by
  constructor
  · have hm : (∑ n : Fin 2, gibbs n * zxOverlap n 1 ^ 2) = 1 / 2 := by
      norm_num [zx_unbiased, Fin.sum_univ_two, gibbs_values.1, gibbs_values.2]
    rw [hm, zx_unbiased, sub_self, Real.exp_zero]
  · norm_num [work_factor, gibbs_values.1, gibbs_values.2]

end Qatlib.Papers.IonInfoFt18.MainResults.GibbsWitness
