/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Positive.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact local derivatives and global regularity of the perturbed potential
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Gauge.Positive
open UniformSpace (Completion)
open scoped ContDiff

/-- The physical potential and its successive derivatives. -/
def field (n : ℕ) := deriv^[n] (deriv perturbed)

/-- Differentiating once advances the field index. -/
theorem step (n : ℕ) : field (n+1) = deriv (field n) := by
  rw [field, Function.iterate_succ_apply']
  rfl

/-- Each field is a smooth compactly supported real function. -/
theorem field_data (n : ℕ) : ContDiff ℝ ∞ (field n) ∧ HasCompactSupport (field n) := by
  induction n with
  | zero => exact ⟨smooth.deriv',compact.deriv⟩
  | succ n ih =>
    rw [step]
    exact ⟨ih.1.deriv',ih.2.deriv⟩

/-- The first derivative of the local cubic has a quadratic term. -/
theorem first_derivative (a : ℝ) :
    deriv (fun y : ℝ => a*y + (scale/6)*y^3) = fun y => a + scale/2*y^2 := by
  funext x
  have h := ((hasDerivAt_id' x).const_mul a).add
    (((hasDerivAt_id' x).pow 3).const_mul (scale/6))
  exact h.deriv.trans (by norm_num;ring)

/-- Its next derivative is linear. -/
theorem second_derivative (a : ℝ) :
    deriv (fun y : ℝ => a + scale/2*y^2) = fun y => scale*y := by
  funext x
  have h := (((hasDerivAt_id' x).pow 2).const_mul (scale/2)).const_add a
  exact h.deriv.trans (by norm_num;ring)

/-- The perturbation of the potential on both packets is at most
twice the chosen scale. -/
theorem potential_change {x : ℝ} (hx : mixed x ≠ 0) :
    |field 0 x - deriv angle x| ≤ 2*scale := by
  obtain ⟨a,ha,hb⟩ := local_cubic hx
  change |deriv perturbed x - deriv angle x| ≤ _
  rw [hb.deriv_eq,ha.deriv_eq,first_derivative,((hasDerivAt_id' x).const_mul a).deriv,
    mul_one,add_sub_cancel_left,abs_of_nonneg (by unfold scale; positivity)]
  have hh := pow_le_pow_left₀ (abs_nonneg x) (local_form hx).1.le 2
  rw [sq_abs] at hh
  unfold scale
  linarith

/-- The third derivative equals the nonzero perturbation scale
on neighborhoods of all occupied points. -/
theorem local_third {x : ℝ} (hx : mixed x ≠ 0) :
    field 2 =ᶠ[𝓝 x] (fun _ => scale) := by
  obtain ⟨a,_,hb⟩ := local_cubic hx
  have hc : deriv (fun y : ℝ => scale*y) = fun _ => scale := by
    funext y
    exact ((hasDerivAt_id' y).const_mul scale).deriv.trans (mul_one _)
  have h := hb.deriv.deriv.deriv
  rw [first_derivative,second_derivative,hc] at h
  exact h

/-- Every subsequent derivative vanishes on both occupied regions. -/
theorem values_on_support {x : ℝ} (hx : mixed x ≠ 0) (j : ℕ) :
    field (2+j) x = if j = 0 then scale else 0 := by
  suffices field (2+j) =ᶠ[𝓝 x] (fun _ => if j = 0 then scale else 0) from this.eq_of_nhds
  induction j with
  | zero => exact local_third hx
  | succ j ih =>
    rw [← Nat.add_assoc,step]
    refine ih.deriv.trans ?_
    filter_upwards with y
    rw [(hasDerivAt_const y _).deriv,ite_eq_right (Nat.succ_ne_zero _)]

end Gauge.Positive

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
