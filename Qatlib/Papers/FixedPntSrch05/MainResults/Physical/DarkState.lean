/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RecoveryPlane
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.TwoPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The enlarged problem register contains invariant errors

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

/-- A data component orthogonal to the intended ancilla state. -/
def dark (i : I) := joint Minus (Ket i)

/-- This is a realizable one-ancilla product input. -/
theorem dark_unit (i : I) : Normalized (dark i) :=
  normalized normalized_minus (normalized_ket i)

/-- Opposite first-ancilla phases make this state orthogonal to every
intended balanced joint preparation, independently of the data vector. -/
theorem dark_orthogonal (ψ : QState I) (i : I) :
    Qatlib.Foundations.PureStateMath.Inner (joint (coin (1/2)) ψ) (dark i) = 0 := by
  have he : coin (1/2) = Plus := by
    rw [← tilt_input,half_tilt,applyGate_hadamard_ket_false]
  rw [he,Qatlib.Foundations.PureStateMath.Inner,dotProduct,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [joint,dark,Plus,Minus,Hadamard]

omit [Fintype I] in
/-- The membership probe cannot notice a phase defect on unmarked data. -/
theorem rejected {i : I} (hi : M i = false) :
    keep (select M) false (dark i) = dark i ∧
      keep (readData M) false (dark i) = dark i := by
  constructor <;> funext x <;> rcases x with ⟨a,j⟩ <;> by_cases hj : j = i
  all_goals first | subst j; simp [keep,select,readData,hi] | simp [keep,dark,joint,Ket,hj]

/-- The continuing operator has eigenvalue -1 on this state. -/
theorem dark_step {i : I} (hi : M i = false) (ψ : QState I) :
    advance (select M) (joint (coin (1/2)) ψ) (dark i) = -dark i := by
  rw [advance,(rejected hi).1,diffuse,reflectionAbout_mulVec,outerProduct_mulVec,
    dark_orthogonal]
  simp

/-- Every later ideal attempt simply alternates the sign. -/
theorem trapped {i : I} (hi : M i = false) (ψ : QState I) (q : ℕ) :
    resumeRun (select M) (joint (coin (1/2)) ψ) (dark i) q = ((-1:ℂ)^q) • dark i := by
  induction q with
  | zero => simp [resumeRun]
  | succ q ih =>
    rw [resumeRun,Function.iterate_succ_apply',← resumeRun,ih,advance,keep_smul,
      mulVec_smul,← advance,dark_step hi,pow_succ,mul_smul]
    simp

/-- The entire error survives after every number of later ideal operations.
This illustrates the limitation of a full-register reading of v3 p.2. -/
theorem persistent_error {i : I} (hi : M i = false) (ψ : QState I) (q : ℕ) :
    mass (readData M) false
      (resumeRun (select M) (joint (coin (1/2)) ψ) (dark i) q) = 1 := by
  rw [trapped hi,mass,keep_smul,(rejected hi).2,scale_complex]
  simp [show total (dark i) = 1 from dark_unit i]

/-- A concrete starting problem has target probability one half but admits
a perturbed state on the same wires with failure probability one forever. -/
theorem example_error :
    let ψ := Cost.sample (1/2)
    Normalized ψ ∧ mass id true ψ = 1/2 ∧ Normalized (dark false) ∧
    ∀ q, mass (readData id) false
      (resumeRun (select id) (joint (coin (1/2)) ψ) (dark false) q) = 1 := by
  have h : 1/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hh := (Cost.prepare_sample h).2.2
  refine ⟨hh,?_,dark_unit _,fun q => persistent_error (M:=id) (i:=false) rfl _ q⟩
  rw [complement id hh,Cost.sample_error h]
  norm_num

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
