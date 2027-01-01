/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Derivative
public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Examples
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A mean-centered sign is biased in (6.9)–(6.12)

A single active 3SAT clause suffices. The frozen bits are uniform.
All four inputs avoid ties and the full-scope coefficient is
nonzero. An inactive SAT clause also illustrates the missing
centering in the literal formula (6.6).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.SignError

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- Uniformly chosen frozen values on the second and third sites. -/
def pair : FinDist (Bool × Bool) where
  prob _ := 1/4
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

/-- Three variables, with the all-positive forbidden pattern. -/
def clause := ksatPredicate (Finset.univ : Finset (Fin 3)) (fun _ => true)

/-- The two frozen bits with arbitrary initial value at site zero. -/
def input (x : Bool × Bool) : Fin 3 → Bool := ![false,x.1,x.2]

/-- The active derivative sum when site zero alone is greedy. -/
def Q (x : Bool × Bool) := slope clause 0 (input x)

/-- Mean used in (6.9). -/
def θ := pair.expect Q

/-- The centered sign rule, with a tie assigned to +1. -/
def sign (x : Bool × Bool) : ℝ := if θ ≤ Q x then 1 else -1

/-- This example has a nonvanishing highest-degree term. -/
theorem full : Walsh.coeff clause.val clause.scope ^ 2 = 1/64 := by
  change Walsh.coeff (ksatPredicate Finset.univ (fun _ : Fin 3 => true)).val Finset.univ ^ 2 = _
  rw [Walsh.sat_square (Finset.univ_nonempty (α := Fin 3))]
  norm_num

/-- The derivative is nonzero only at the doubly positive input. -/
theorem derivative (x : Bool × Bool) :
    Q x = if x.1 && x.2 then -(1:ℝ)/2 else 0 := by
  rcases x with ⟨_|_,_|_⟩ <;>
    norm_num [Q,Greedy.slope,clause,ksatPredicate,ksatVal,Fin.prod_univ_succ,Function.update,input,sgn]

/-- This distribution has no ties at the mean. -/
theorem mean : θ = -(1:ℝ)/8 ∧ ∀ x, Q x ≠ θ := by
  have h : θ = -(1:ℝ)/8 := by
    norm_num [θ,pair,FinDist.expect,Fintype.sum_prod_type,Fintype.sum_bool,derivative]
  refine ⟨h,fun x => ?_⟩
  rw [derivative,h]
  split <;> norm_num

/-- Both the zero-bias step and the identity (6.12) fail. -/
theorem equation612_counterexample :
    pair.expect sign = 1/2 ∧
    pair.expect (fun x => sign x * Q x) = 1/8 ∧
    pair.expect (fun x => |Q x - θ|) = 3/16 := by
  norm_num [pair,FinDist.expect,Fintype.sum_prod_type,Fintype.sum_bool,sign,mean.1,derivative]

/-- The raw score in (6.6) has the SAT baseline even on a
completely frozen scope. -/
theorem equation66_counterexample (z : Fin 3 → Bool) :
    uniformCube.expect (fun σ => (ksatPredicate Finset.univ σ).val z) = 7/8 := by
  have h := typical_ksat (Finset.univ : Finset (Fin 3)) z
  simp only [Walsh.sat_mean,FinDist.expect,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    FinDist.sum_one,one_mul,Finset.card_univ,Fintype.card_fin] at h
  unfold FinDist.expect
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.SignError
