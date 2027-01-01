/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Divergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sextic estimate in Eq. (16) fails for every fixed cutoff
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


/-- Right hand side of Eq. (16) at q=6. The degree d is inserted
exactly as given in the source, with j counting brackets. -/
def sexticBound (m : ℝ) (j : ℕ) : ℝ :=
  let d : ℝ := (6-2)*(j+2)/2+2
  (2:ℝ)^(3*j/2:ℝ) * (m+d)^(d/2)

/-- Even bracket counts select precisely degree 4n+6. -/
theorem even_bound (m : ℝ) (n : ℕ) :
    sexticBound m (2*n) = (8:ℝ)^n * (m+(4*n+6))^(2*n+3 : ℕ) := by
  unfold sexticBound
  dsimp only
  rw [show ((6:ℝ)-2)*(((2*n:ℕ):ℝ)+2)/2+2 = 4*n+6 by push_cast; ring,
    show (3:ℝ)*((2*n:ℕ):ℝ)/2 = ((3*n:ℕ):ℝ) by push_cast; ring,
    show (4*(n:ℝ)+6)/2 = ((2*n+3:ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast,Real.rpow_natCast,pow_mul]
  norm_num

/-- A convenient uniform estimate for the scalar degree
factor at large n. -/
theorem degree_estimate {n : ℕ} (hn : 0 < n) :
    (5*(n:ℝ))^(2*n+3) ≤ (15^n * (n.factorial:ℝ))^2 * (125*8^n) := by
  have h1 : (n:ℝ)^n ≤ 3^n * (n.factorial:ℝ) := by
    have h := scaled_factorial hn
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at h
    exact h
  have h2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  have h3 : (5*(n:ℝ))^n ≤ 15^n * (n.factorial:ℝ) := by
    rw [mul_pow,show (15:ℝ) = 5*3 by norm_num,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (5*(n:ℝ))^3 ≤ 125 * (8:ℝ)^n := by
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 5)) 3).trans_eq ?_
    rw [mul_pow,← pow_mul,Nat.mul_comm n 3,pow_mul]
    norm_num
  rw [pow_add,Nat.mul_comm 2 n,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h3 2) h4 (by positivity) (by positivity)

/-- For fixed m the asserted bound grows no faster than two
factorials times an exponential. -/
theorem sextic_upper {m : ℝ} (hm : 0 ≤ m) {n : ℕ} (hn : m+6 ≤ n) :
    sexticBound m (2*n) ≤ 125 * (14400:ℝ)^n * (n.factorial:ℝ)^2 := by
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  rw [even_bound]
  calc
    _ ≤ 8^n * (5*(n:ℝ))^(2*n+3) := by gcongr; linarith
    _ ≤ 8^n * ((15^n * (n.factorial:ℝ))^2 * (125*8^n)) :=
      mul_le_mul_of_nonneg_left (degree_estimate hn0) (by positivity)
    _ = _ := by
      rw [show (14400:ℝ) = 8 * (15*15) * 8 by norm_num,
        mul_pow (8*(15*15):ℝ) 8 n,mul_pow (8:ℝ) (15*15) n,mul_pow (15:ℝ) 15 n]
      ring

/-- For every fixed truncation m, Eq. (16) fails at all sufficiently
high even orders for any profile including the vacuum at time zero.
This identifies a failure of the claimed majorant, independently of
the existence of other product-formula estimates. -/
theorem VacuumBound.eq_sixteen_fails {b : ℕ → ℝ} (h : VacuumBound b)
    {m : ℝ} (hm : 0 ≤ m) :
    ∀ᶠ n : ℕ in atTop, sexticBound m (2*n) < b (2*n) := by
  have hw := (weight_zero 14400).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2000))
  filter_upwards [hw,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (m+6))] with n hn hmn
  rw [weight,div_lt_iff₀ (by positivity)] at hn
  refine (sextic_upper hm hmn).trans_lt (lt_of_lt_of_le ?_ (h.lower n))
  have he : 125 * (14400:ℝ)^n < (n.factorial:ℝ)/16 := by linarith
  exact (mul_lt_mul_of_pos_right he (by positivity : (0:ℝ) < (n.factorial:ℝ)^2)).trans_eq
    (by ring)

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
