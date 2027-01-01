/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Papers.FixedPntSrch05.MainResults.DirectedSearchFlag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unnormalized Born mass on both outcomes of a membership test

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- Squared mass of a branch. No conditional normalization is used. -/
def total (v : QState I) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- Coordinate restriction, preserving the complex phases. -/
def keep (M : I → Bool) (b : Bool) (v : QState I) : QState I :=
  fun i => if M i = b then v i else 0

/-- Joint mass of the observed outcome and the previous history. -/
def mass (M : I → Bool) (b : Bool) (v : QState I) := total (keep M b v)

/-- The Born rule for one branch of a binary projective measurement. -/
theorem mass_sum (M : I → Bool) (b : Bool) (v : QState I) :
    mass M b v = ∑ i, if M i = b then BornProb v i else 0 := by
  unfold mass total
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : M i = b <;> simp [keep,BornProb,h]

/-- Both outcomes together exhaust the incoming mass. -/
theorem split_mass (M : I → Bool) (v : QState I) :
    mass M false v + mass M true v = total v := by
  rw [mass_sum,mass_sum, ← Finset.sum_add_distrib,total]
  exact Finset.sum_congr rfl fun i _ => by cases M i <;> simp [BornProb]

/-- An individual outcome has nonnegative weight. -/
theorem mass_nonneg (M : I → Bool) (b : Bool) (v : QState I) : 0 ≤ mass M b v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The missed mass of a normalized input is one minus its hit probability. -/
theorem missed (M : I → Bool) (h : Normalized ψ) :
    mass M false ψ = 1 - mass M true ψ :=
  eq_sub_of_add_eq ((split_mass M ψ).trans h)

/-- Real rescaling of a branch gives a quadratic factor in its mass. -/
theorem scale (a : ℝ) (v : QState I) :
    total ((a:ℂ) • v) = a^2 * total v := by
  simp only [total,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Finset.mul_sum]

/-- The overlap with the projected state is the real outcome probability. -/
theorem overlap (M : I → Bool) (b : Bool) (v : QState I) :
    Qatlib.Foundations.PureStateMath.Inner v (keep M b v) = (mass M b v : ℂ) := by
  rw [Qatlib.Foundations.PureStateMath.Inner,dotProduct,mass_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : M i = b
  · simp only [keep,h,ite_true,Pi.star_apply,Complex.star_def, Complex.conj_mul',
      BornProb,Complex.ofReal_pow]
  · simp [keep,h]

/-- A unitary preserves even the weight of an unnormalized branch. -/
theorem preserved [DecidableEq I] {U : Matrix I I ℂ} (h : U ∈ unitaryGroup I ℂ)
    (v : QState I) : total (U *ᵥ v) = total v := by
  simpa only [Complex.normSq_eq_norm_sq,total] using sum_normSq_mulVec_of_mem_unitaryGroup h v

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
