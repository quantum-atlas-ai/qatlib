/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A Taylor bound with the generator power acting on the initial vector
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp
open scoped ContDiff


/-- The nth derivative of a one-term evolution can be read with
the full nth power on the input side. -/
theorem orbit_derivative (X : Matrix I I ℂ) (v : Space I) (n : ℕ) :
    iteratedDeriv n (orbit X v) = fun t => orbit X (onState v (X^n)) t := by
  induction n with
  | zero => simp [onState_one]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := (onState (onState v (X^n))).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t)
    simpa only [orbit,Function.comp_def,onState_mul,pow_succ'] using! hd.deriv

/-- The Taylor error bound for an individual state uses its nth
power norm. This retains the support dependence of unbounded pulses. -/
theorem state_taylor (X : Matrix I I ℂ) (v : Space I) (n : ℕ)
    (hx : Xᴴ = -X) (t : ℝ) :
    ‖orbit X v t -
      ∑ j ∈ Finset.range n, weight t j • onState v (X^j)‖ ≤
      ‖onState v (X^n)‖ * weight |t| n := by
  have hf : ContDiff ℝ ∞ (orbit X v) :=
    (onState v).contDiff.comp (trotter_exp_contDiff X)
  have hder (u : ℝ) (_ : u ∈ uIcc 0 t) :
      ‖iteratedDeriv n (orbit X v) u‖ ≤ ‖onState v (X^n)‖ := by
    rw [orbit_derivative]
    exact contract _ (general_trotter_exp_unitary X u hx)
  have h := pf_taylor_before_norm_bound _ hf n t _ (norm_nonneg _) hder
  simpa only [pfTaylorBefore,orbit_derivative,orbit_zero,weight,mul_div_assoc] using h

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
