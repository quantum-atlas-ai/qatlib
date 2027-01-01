/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeReadout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial duration in the unscaled Hamiltonian units

A fixed positive field gives a sufficient time proportional to
n³√n for fixed accuracy. An explicit extra factor covers the
previous normalization in which the field grows with n.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open LinearEvolution Matrix Real Set
open scoped Matrix.Norms.L2Operator
variable {n m : ℕ} {d : ℝ}

/-- Explicit constant for duration estimates. Its field dependence
matters when the normalization changes with the number of bits. -/
def coefficient (d : ℝ) :=
  4*(384/min 1 d)^2*(1+d)+48*(384/min 1 d)^3*(1+d)^2

/-- For fixed positive field the constant is positive and independent
of the problem size. -/
theorem coefficient_pos (hd : 0 < d) : 0 < coefficient d := by
  unfold coefficient
  positivity

private theorem evaluate (n : ℕ) (d : ℝ) :
    Data.cost (certified n d) ((1+d)*n) =
      4*(384/min 1 d)^2*(1+d)*(n:ℝ)^2 +
      48*(384/min 1 d)^3*(1+d)^2*(n:ℝ)^3*√(n:ℝ) := by
  have he : (certified n d)⁻¹ = 384/min 1 d*√(n:ℝ) := by
    rw [certified,inv_div]
    ring
  rw [Data.cost,he,mul_pow,sq_sqrt (by positivity),mul_pow _ _ 3,
    pow_succ (√(n:ℝ)) 2,sq_sqrt (by positivity)]
  ring

/-- The sufficient time numerator is at most a constant times
n³√n for any fixed positive field. -/
theorem cost_bound (hn : 0 < n) (hd : 0 < d) :
    Data.cost (certified n d) ‖slope n d‖ ≤ coefficient d*(n:ℝ)^3*√(n:ℝ) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt hp
  have hg : 0 < certified n d := by unfold certified; positivity
  have hu := slope_bound n hd
  apply le_trans (b := Data.cost (certified n d) ((1+d)*n))
  · unfold Data.cost
    exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity))
  · rw [evaluate n d,coefficient,add_mul,add_mul]
    apply add_le_add _ le_rfl
    have hh := one_le_mul_of_one_le_of_one_le hp hs
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 4*(384/min 1 d)^2*(1+d)*(n:ℝ)^2 by positivity)]

/-- On the retained growing-field path only an extra n² factor
is needed for this particular bound. -/
theorem legacy_coefficient (hn : 4 ≤ n) :
    coefficient (((n:ℝ)-1)/2) ≤ coefficient 1*(n:ℝ)^2 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  let a := ((n:ℝ)-1)/2
  have ha : 1 ≤ a := by unfold a; linarith
  have hl : 1+a ≤ 2*(n:ℝ) := by unfold a; linarith
  change coefficient a ≤ _
  rw [coefficient,coefficient,min_eq_left ha,min_self]
  linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1+a) hl 2,hl,
    mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ n) (Nat.cast_nonneg (α := ℝ) n)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
