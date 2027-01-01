/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Sextic
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Vacuum
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cubic factorial growth of the sextic vacuum profile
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


/-- The missing scalar multiplier alone already grows at least as
fast as n! up to the fixed generator normalization. -/
theorem multiplier_growth (n : ℕ) : (n.factorial:ℝ) ≤ 16 * ‖multiplier n‖ := by
  induction n with
  | zero => norm_num [multiplier]
  | succ n ih =>
    have h : ‖(4:ℂ)*n+6‖ = (4:ℝ)*n+6 := by
      rw [show (4:ℂ)*n+6 = (((4:ℝ)*n+6:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    rw [multiplier,norm_mul,norm_mul,h,norm_neg,norm_div,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_succ]
    norm_num
    have hstep : (n:ℝ)+1 ≤ 3/4*(4*n+6) := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith only [mul_le_mul hstep ih (by positivity) (by positivity)]

/-- Four disjoint blocks of n factors fit in (4n+6) factorial. -/
theorem four_factorials (n : ℕ) :
    (n.factorial:ℝ)^2 ≤ Real.sqrt ((4*n+6).factorial:ℝ) := by
  have hp (a b : ℕ) : a.factorial * b.factorial ≤ (a+b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  apply Real.le_sqrt_of_sq_le
  have he : (n.factorial^2)^2 ≤ (4*n+6).factorial := by
    rw [sq,sq]
    exact (Nat.mul_le_mul (hp n n) (hp n n)).trans
      ((hp (n+n) (n+n)).trans (Nat.factorial_le (by omega)))
  exact_mod_cast he

/-- On the normalized vacuum, at bracket count 2n the actual
sextic commutator has norm at least (n!)³/16. -/
theorem alternating_lower (n : ℕ) :
    (n.factorial:ℝ)^3 / 16 ≤ ‖(nested sextic (alternating n) vacuum : State)‖ := by
  rw [alternating_eq,LinearMap.smul_apply,Submodule.coe_smul_of_tower,norm_smul]
  have hu := (four_factorials n).trans (vacuum_power _)
  have h := mul_le_mul (multiplier_growth n) hu (by positivity) (by positivity)
  linarith only [h]

/-- Every finite trajectory maximum for the sextic oscillator
starting at the vacuum must dominate these time-zero measurements.
No assumption on the trajectory away from zero is needed. -/
def VacuumBound (b : ℕ → ℝ) :=
  ∀ A ∈ [sextic,free], ∀ w : List End, (∀ X ∈ w, X ∈ [sextic,free]) →
    ‖(nested A w vacuum : State)‖ ≤ b w.length

/-- A concrete nonvacuous bound, using the finite set of active
generator tuples at the initial time. -/
def vacuumMax (j : ℕ) :=
  sSup ((fun p : End × List End => ‖(nested p.1 p.2 vacuum : State)‖) ''
    ({A | A ∈ [sextic,free]} ×ˢ choices [sextic,free] j))

/-- The time-zero maximum really bounds every selected tuple. -/
theorem vacuum_max_bound : VacuumBound vacuumMax := by
  intro A hA w hw
  refine le_csSup ?_ ⟨(A,w),⟨hA,rfl,hw⟩,rfl⟩
  exact (([sextic,free].finite_toSet.prod (choices_finite [sextic,free] w.length)).image _).bddAbove

/-- Growth of any proposed β-profile, using only a single admissible
word from each even order. -/
theorem VacuumBound.lower {b : ℕ → ℝ} (h : VacuumBound b) (n : ℕ) :
    (n.factorial:ℝ)^3 / 16 ≤ b (2*n) := by
  have hh := h sextic List.mem_cons_self _ (alternating_mem n)
  rw [alternating_count] at hh
  exact (alternating_lower n).trans hh

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
