/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.QubitDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fidelity with the instantaneous ground vector at every time

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

open IndependentRegister

/-- Excitation amplitude relative to the instantaneous, rather than final, eigenstate. -/
def leakage (T s : ℝ) :=
  ‖QInner (IndependentBit.path.excited s) (bit T s)‖

/-- Squared fidelity of the physical register at elapsed time s T. -/
def fidelity (n : ℕ) (T s : ℝ) :=
  ‖QInner (Hamming.vector n s) (run n T (s*T))‖^2

/-- Inner products of two homogeneous product states factor. -/
theorem overlap (n : ℕ) (u v : QState Bool) :
    QInner (productState n u) (productState n v) = QInner u v ^ n := by
  have h : (∑ x : Reg n, ∏ i, star (u (x i)) * v (x i)) =
      ∏ _i : Fin n, ∑ b : Bool, star (u b) * v b := by
    rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  simp only [QInner,inner_apply,productState,map_prod,← Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,RCLike.star_def] at h
  exact h

/-- The two coefficients exhaust the norm of the evolved bit. -/
theorem parseval (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖QInner (IndependentBit.path.ground s) (bit T s)‖^2 + leakage T s ^ 2 = 1 := by
  let g := IndependentBit.path.ground s
  let e := IndependentBit.path.excited s
  let v := bit T s
  have h := congrArg (fun x => QInner x v) (IndependentBit.path.resolve hs v)
  change QInner (QInner g v • g + QInner e v • e) v = QInner v v at h
  rw [Qatlib.Papers.AdiabLimit07.MainResults.inner_add_left,
    Qatlib.Papers.AdiabLimit07.MainResults.inner_smul_left,
    Qatlib.Papers.AdiabLimit07.MainResults.inner_smul_left,
    inner_self_nrmSq,show nrmSq v = 1 from bit_unit T hs,
    RCLike.star_def,mul_comm _ (QInner g v),mul_comm _ (QInner e v),
    Complex.mul_conj,Complex.mul_conj] at h
  apply Complex.ofReal_injective
  rw [leakage,Complex.sq_norm,Complex.sq_norm,Complex.ofReal_add]
  exact h

/-- Full-register fidelity includes the n-fold accumulation of one-bit error. -/
theorem product (n : ℕ) (ht : 0 < T) (hs : s ∈ Icc (0:ℝ) 1) :
    fidelity n T s = (1 - leakage T s ^ 2)^n := by
  rw [fidelity,run_product n ht hs,Hamming.product,overlap,norm_pow,pow_right_comm]
  exact congrArg (fun a : ℝ => a^n) (eq_sub_of_add_eq (parseval T hs))

/-- An upper bound on the one-site measurement error in terms of excitation amplitude. -/
theorem discrepancy (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖bit T s true‖^2 - ‖IndependentBit.path.ground s true‖^2 ≤ 2 * leakage T s := by
  let P := IndependentBit.path
  let v := bit T s
  have hg : ‖QInner (P.ground s) v‖ ≤ 1 := by
    have h := inner_norm_le (P.ground s) v
    rwa [show nrmSq (P.ground s) = 1 from P.ground_norm s hs,
      show nrmSq v = 1 from bit_unit T hs,Real.sqrt_one,one_mul] at h
  have h1 (u : QState Bool) (hu : Normalized u) : ‖u true‖ ≤ 1 := by
    rw [Normalized,Fintype.sum_bool] at hu
    nlinarith [sq_nonneg ‖u false‖]
  have hd : ‖v true‖ ≤ ‖P.ground s true‖ + leakage T s := by
    have h := congrFun (P.resolve hs v) true
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h
    rw [← h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hg)
      (mul_le_of_le_one_right (norm_nonneg _) (h1 _ (P.excited_norm s hs)))
  have he : ‖v true‖ + ‖P.ground s true‖ ≤ 2 := by
    linarith [h1 v (bit_unit T hs),h1 _ (P.ground_norm s hs)]
  have hx := mul_le_mul (sub_le_iff_le_add'.mpr hd) he
    (by positivity) (show 0 ≤ leakage T s from norm_nonneg _)
  change ‖v true‖^2 - ‖P.ground s true‖^2 ≤ _
  linarith

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
