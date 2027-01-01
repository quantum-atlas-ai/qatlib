/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CircuitDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A worst-case lower bound at small initial error for q calls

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

variable [Fintype I] [Fintype J]

/-- The hard input can be chosen with at most 2q+1 unmarked items.
Only normalization when no item is marked is used for this inequality. -/
theorem lower_bound (out : J → I) (w : List (Instruction I J)) (v : QState J)
    (hq : cost w ≤ q) (hv : Normalized (execute Finset.univ w v)) :
    ∃ T : Finset I, 0 < fraction T ∧
      fraction T ≤ ((2*q+1:ℕ):ℝ)/Fintype.card I ∧
      fraction T^(2*q+1) ≤ (3*((2*q+1:ℕ):ℝ))^(2*q+1) * failure out w v T := by
  have hh : (failure out w v Finset.univ : ℂ) = 1 := by
    have h1 : total (execute Finset.univ w v) = 1 := hv
    simp only [failure,Finset.mem_univ,ite_true]
    exact_mod_cast h1
  obtain ⟨T,hp,hs,hg⟩ := hard (error_degree out w v hq) (by simp [failure]) hh
  have h0 : 0 ≤ failure out w v T :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0] at hg
  exact ⟨T,hp,hs,hg⟩

/-- The factor below is uniform in the workspace, procedure, and database size. -/
def factor (q : ℕ) := (3*((2*q+1:ℕ):ℝ))^(2*q+1)

/-- At every positive error scale, all sufficiently large databases admit
a hard instance for *each* unitary algorithm of budget at most q. -/
theorem rare [DecidableEq J] (out : J → I) (w : List (Instruction I J)) (v : QState J)
    (hq : cost w ≤ q) (hv : Normalized v)
    (hu : ∀ c ∈ w, ∀ S : Finset I, gate S c ∈ unitaryGroup J ℂ)
    (hN : ((2*q+1:ℕ):ℝ) < ε * Fintype.card I) :
    ∃ T : Finset I, 0 < fraction T ∧ fraction T < ε ∧
      fraction T^(2*q+1) / factor q ≤ failure out w v T := by
  obtain ⟨T,hp,hs,hg⟩ := lower_bound out w v hq (valid hv hu _)
  have h₀ : 0 < Fintype.card I := by
    by_contra hn
    have hh := not_lt.mp hn
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at hN
    exact hN.not_ge (Nat.cast_nonneg _)
  refine ⟨T,hp,hs.trans_lt ((div_lt_iff₀ (by positivity)).mpr hN),?_⟩
  rw [factor,div_le_iff₀ (by positivity),mul_comm (failure _ _ _ _)]
  exact hg

/-- An extra power of the initial error cannot hold with an input-independent
constant for this fixed-q model. The conclusion is existential over databases. -/
theorem next_power {K : ℝ} (out : J → I) (w : List (Instruction I J)) (v : QState J)
    (hq : cost w ≤ q) (hv : Normalized (execute Finset.univ w v))
    (hK : 0 < K) (hN : ((2*q+1:ℕ):ℝ) * (factor q * K) < Fintype.card I) :
    ∃ T : Finset I, 0 < fraction T ∧ K * fraction T^(2*q+1+1) < failure out w v T := by
  obtain ⟨T,hp,hs,hg⟩ := lower_bound out w v hq hv
  have hc : 0 < factor q := by unfold factor; positivity
  have hn : 0 < (Fintype.card I:ℝ) := lt_trans (by positivity) hN
  have ht : fraction T * (factor q*K) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hn,one_mul]
    exact hN
  have hl := mul_lt_mul_of_pos_left ht (pow_pos hp (2*q+1))
  change fraction T^(2*q+1) ≤ factor q * failure out w v T at hg
  refine ⟨T,hp,?_⟩
  apply lt_of_mul_lt_mul_left _ hc.le
  rw [pow_succ]
  linarith only [hl,hg]

end Degree

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
