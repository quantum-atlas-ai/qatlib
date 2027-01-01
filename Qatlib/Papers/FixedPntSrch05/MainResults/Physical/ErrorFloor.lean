/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ResidualNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonzero limiting error arbitrarily near the prepared input

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

omit [Fintype I] [DecidableEq I] in
/-- Projectors act linearly on a sum of continuing amplitudes. -/
theorem keep_add (M : I → Bool) (b : Bool) (x y : QState I) :
    keep M b (x+y) = keep M b x + keep M b y := by
  funext i
  by_cases hi : M i = b <;> simp [keep,hi]

/-- No ideal continuing step can distinguish how the input was decomposed. -/
theorem linear (M : I → Bool) (ψ x y : QState I) (a b : ℂ) (q : ℕ) :
    resumeRun M ψ (a • x + b • y) q =
      a • resumeRun M ψ x q + b • resumeRun M ψ y q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [resumeRun,Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    simp only [advance,keep_add,keep_smul,mulVec_add,mulVec_smul]

/-- The data error amplitude in the ideal branch retains the balanced ancilla. -/
theorem wrong (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    keep (readData M) false (live (select M) (joint (coin (1/2)) ψ) q) =
      ((mass M false ψ ^ q : ℝ) : ℂ) • joint (coin (1/2)) (keep M false ψ) := by
  funext x
  rcases x with ⟨a,i⟩
  cases hi : M i
  · have hh : select M (a,i) = false := by simp [select,hi]
    simp only [keep,readData,hi,ite_true,Pi.smul_apply,smul_eq_mul]
    rw [live_miss _ (normalized half_coin.1 h) q _ hh,half_gain M h]
    simp [joint,keep,hi]
  · simp [keep,readData,hi,joint]

/-- The wrong-data branch of the perturbed circuit has an exact residual term r
at every budget. No already-verified branch is counted as an error. -/
theorem error_floor (h : Normalized ψ) {i : I} (hi : M i = false)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (q : ℕ) :
    mass (readData M) false
      (resumeRun (select M) (joint (coin (1/2)) ψ) (noisy ψ i r) q) =
        (1-r)*mass M false ψ^(2*q+1)+r := by
  rw [noisy,linear,trapped hi]
  have hr₁ : resumeRun (select M) (joint (coin (1/2)) ψ) (joint (coin (1/2)) ψ) q =
      live (select M) (joint (coin (1/2)) ψ) q := rfl
  rw [hr₁,mass,keep_add,keep_smul,keep_smul,keep_smul,wrong M h,(rejected hi).2,dark,
    shift_scalar,shift_scalar,shift_scalar,shift_scalar,perpendicular_mass,
    scale,scale,scale,scale_complex]
  rw [Real.sq_sqrt hr.1,Real.sq_sqrt (sub_nonneg.mpr hr.2),
    show total (Ket i) = 1 from normalized_ket i]
  simp only [norm_pow,norm_neg,norm_one,one_pow,mul_one]
  rw [← mass,pow_succ (mass M false ψ) (2*q),← pow_mul,Nat.mul_comm q 2]

/-- On a reachable search problem with a nontrivial perturbation, the limiting
wrong-data probability is r even after arbitrarily many perfect operations. -/
theorem residual_limit (h : Normalized ψ) (hp : 0 < mass M true ψ)
    {i : I} (hi : M i = false) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Filter.Tendsto (fun q => mass (readData M) false
      (resumeRun (select M) (joint (coin (1/2)) ψ) (noisy ψ i r) q))
      Filter.atTop (nhds r) := by
  have hu : mass M false ψ < 1 := by rw [missed M h]; linarith
  have ht : Filter.Tendsto (fun q : ℕ => 2*q+1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [Filter.eventually_ge_atTop b] with j hj
    omega
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (mass_nonneg M false ψ) hu).comp ht
  simp only [error_floor h hi hr]
  simpa only [Function.comp_def,mul_zero,zero_add] using (hz.const_mul (1-r)).add_const r

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
