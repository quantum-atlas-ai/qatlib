/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Confidence
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.KnownCount.Section3KnownCountSubgoal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison to the library's known-count phase-oracle search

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

namespace Cost

open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.SearchStopping.KnownCount

/-- Elementary lower bound on the exact miss law. -/
theorem bernoulli (hu : f ≤ 1) (n : ℕ) :
    1 - (n:ℝ)*f ≤ (1-f)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hp := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    linarith only [hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg f)]

/-- To get success at least one half when f≤1/4, the new algorithm
has to pay at least 1/(8f) in maximum calls. -/
theorem half_needed (hf : 0 < f) (hu : f ≤ 1/4) (he : miss f q ≤ 1/2) :
    1/(8*f) ≤ (q:ℝ) := by
  have hb := (bernoulli (by linarith) (2*q+1)).trans he
  push_cast at hb
  rw [div_le_iff₀ (by positivity)]
  linarith only [hb,hu]

/-- Under the count promise the known-count algorithm's budget is at
most 2π√f times any sufficient fixed-point cap at half success. -/
theorem relative (hf : 0 < f) (hu : f ≤ 1/4) (he : miss f q ≤ 1/2)
    (hk : (k:ℝ) ≤ Real.pi / (4 * Real.sqrt f)) :
    (k:ℝ) ≤ 2 * Real.pi * Real.sqrt f * q := by
  refine hk.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have ht := half_needed hf hu he
  rw [div_le_iff₀ (by positivity)] at ht
  calc
    _ ≤ Real.pi * (q*(8*f)) := le_mul_of_one_le_right Real.pi_pos.le ht
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt hf.le]
      ring

/-- With known target count the existing query-word upper bound and the
physical directed search can be compared on the same databases. The
promise changes the selected iteration count. -/
theorem known [DecidableEq I] [Fintype I] {m : ℕ} (hm : 0 < m)
    (hn : 4*m ≤ Fintype.card I) :
    let f := (m:ℝ) / Fintype.card I
    ∃ k : ℕ, FixedSpaceQueryUpperBound
      (fun A : KnownMarkedSets I m => SetOracle A.val) (fun A => A.val) (1/2) k ∧
      (k:ℝ) ≤ Real.pi / (4 * Real.sqrt f) ∧
      ∀ (A : KnownMarkedSets I m) (q : ℕ),
        result (fun i => decide (i ∈ A.val)) false (coin (1/2)) (Uniform I) q ≤ 1/2 →
        (k:ℝ) ≤ 2*Real.pi*Real.sqrt f*q := by
  obtain ⟨k,hk,hb⟩ := knownCount_searchClaim (I:=I) hm (by omega)
  have hp : 0 < Fintype.card I := by omega
  have hu : (m:ℝ)/Fintype.card I ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : m*4 ≤ 1*Fintype.card I)
  refine ⟨k,hk,hb,fun A q h => ?_⟩
  have hs : Finset.univ.filter (fun i => decide (i ∈ A.val) = true) = A.val := by
    ext
    simp
  rw [error _ (normalized_uniform hp),RealCircuit.uniform_targets,RealCircuit.density,
    hs,A.property] at h
  exact relative (by positivity) hu h hb

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
