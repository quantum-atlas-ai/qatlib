/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Weyl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The extremal occupation amplitude of a position monomial on the vacuum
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


/-- The normalized ground vector of the number basis on the
common polynomial domain. -/
def vacuum : core :=
  ⟨lp.single 2 0 (1 : ℂ),1,fun i hi => lp.single_apply_ne 2 _ _ (by omega)⟩

/-- Normalization in the very same Hilbert space as the oscillator. -/
theorem vacuum_norm : ‖(vacuum : State)‖ = 1 := by
  simp [vacuum,lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

/-- The vacuum occupies only the first level. -/
theorem vacuum_low : Low 1 (vacuum : State) :=
  fun _ hi => lp.single_apply_ne 2 _ _ (by omega)

/-- The coordinate just beyond the old support receives exactly
the ladder contribution from its former highest level. -/
theorem top_coordinate (v : core) {n : ℕ} (h : Low (n+1) (v : State)) :
    (Q v : State) (n+1) = (Real.sqrt (n+1):ℂ) * (v : State) n := by
  have he : (Q v : State) = lift (plus (n+2)) v := local_plus.operator_eq v h le_rfl
  rw [he,plus,lift_add,lp.coeFn_add,Pi.add_apply,lower_value,raise_value,
    ite_eq_right (by omega),ite_eq_left (by omega),zero_add]

/-- A degree-n position monomial on the vacuum stays within
the first n+1 number levels. -/
theorem vacuum_support (n : ℕ) : Low (n+1) ((Q^n) vacuum : State) := by
  induction n with
  | zero => rw [pow_zero]; exact vacuum_low
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact local_plus.operator_low _ ih

/-- The unique all-raising path contributes exactly n! to the
squared norm in its terminal coordinate. -/
theorem vacuum_top_sq (n : ℕ) :
    ‖((Q^n) vacuum : State) n‖^2 = (n.factorial:ℝ) := by
  induction n with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    simp [vacuum]
  | succ n ih =>
    rw [pow_succ' Q n,Module.End.mul_apply,top_coordinate _ (vacuum_support n),norm_mul,mul_pow,
      Complex.norm_real,Real.norm_of_nonneg (by positivity),Real.sq_sqrt (by positivity),ih,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]

/-- In particular the state norm after d unscaled position factors
is at least the square root of d factorial. -/
theorem vacuum_power (d : ℕ) :
    Real.sqrt (d.factorial:ℝ) ≤ ‖((Q^d) vacuum : State)‖ := by
  rw [← vacuum_top_sq d,Real.sqrt_sq (norm_nonneg _)]
  exact lp.norm_apply_le_norm (by norm_num) _ _

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
