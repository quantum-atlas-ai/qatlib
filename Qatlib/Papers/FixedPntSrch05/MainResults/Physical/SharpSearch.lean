/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.SearchProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attaining the query exponent with a fixed program independent of the marked set

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
An independent bound for the query model used here. The cited lower bound in
reference [6] of v1 is attributed separately by the authors.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
variable [DecidableEq I] {u v : Finset I → ℂ}

namespace Degree

open Deferred
variable [Fintype I]

omit [DecidableEq I] in
/-- Normalization of the independent joint preparation. -/
theorem input_unit [Nonempty I] : Normalized (inputState I) :=
  normalized half_coin.1 (normalized_uniform Fintype.card_pos)

/-- The error at zero queries is exactly the fraction of unmarked items. -/
theorem initial_error (T : Finset I) :
    mass (marking T) false (Uniform I) = fraction T := by
  have he : keep (marking T) false (Uniform I) =
      keep (fun i => decide (i ∈ T)) true (Uniform I) := by
    funext i
    by_cases hi : i ∈ T <;> simp [marking,keep,hi]
  have hs : Finset.univ.filter (fun i => decide (i ∈ T) = true) = T := by
    ext
    simp
  rw [mass,he,← mass,RealCircuit.uniform_targets,RealCircuit.density,hs,fraction]

/-- Unitarity of every instruction in a scheduled search. -/
theorem admissible [Nonempty I] (l : List (Fin q)) :
    ∀ c ∈ program I l, ∀ T, gate T c ∈ unitaryGroup (Space I q) ℂ := by
  induction l with
  | nil => simp [program]
  | cons i l ih =>
    rw [program,List.forall_mem_cons,List.forall_mem_cons]
    refine ⟨fun T => ?_,fun T => ?_,ih⟩
    · rw [access_action]
      exact permMatrix_unitary (move_twice _ _ _)
    · rw [gate,reflectIf]
      apply controlled
      intro a
      split
      · exact diffuse_unitary input_unit
      · exact one_mem _

/-- Input with all history flags blank. -/
def seed (I : Type) [Fintype I] (q : ℕ) : QState (Space I q) :=
  pack (flags q).start (inputState I)

omit [DecidableEq I] in
/-- Normalization in the full basis including unreachable labels. -/
theorem seed_unit [Nonempty I] (q : ℕ) : Normalized (seed I q) := by
  unfold Normalized seed
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (flags q).start]
  · simpa only [pack,ite_true,total] using (show total (inputState I) = 1 from input_unit)
  · intro c _ hc
    simp [pack,hc]
  · simp

/-- Equality in the claimed power for a concrete, fixed, counted unitary
algorithm in the lower-bound model. The coefficients and workspace are
specified once, before T is supplied. -/
theorem upper_bound [Nonempty I] (q : ℕ) :
    let w := program I (schedule q q)
    cost w = q ∧ Normalized (seed I q) ∧
    (∀ c ∈ w, ∀ T, gate T c ∈ unitaryGroup (Space I q) ℂ) ∧
      ∀ T : Finset I, failure item w (seed I q) T = fraction T ^ (2*q+1) := by
  refine ⟨(program_cost _).trans (scheduled _),seed_unit _,admissible _,fun T => ?_⟩
  rw [failure]
  simp only [run_search]
  have hh := no_measurement q (marking T) (normalized_uniform Fintype.card_pos)
  rw [initial_error,probability,mass_sum] at hh
  have he (j : Space I q) : readData (marking T) j.2 = false ↔ item j ∈ T := by
    by_cases hj : j.2.2 ∈ T <;> simp [item,readData,marking,hj]
  simpa only [he,BornProb,seed,inputState] using hh

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
