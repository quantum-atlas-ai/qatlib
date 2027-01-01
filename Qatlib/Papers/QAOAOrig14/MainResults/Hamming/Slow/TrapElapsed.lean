/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTransfer
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapLeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical elapsed time and the size-independent prefix budget
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Evolution
variable {T : ℝ}

/-- The actual Hamiltonian depends continuously on the interpolation
parameter. Its evolution is the one of Section VI. -/
theorem actual_continuous (n : ℕ) : Continuous (actual n) := by
  unfold actual symH
  simp only [lift_add,lift_scale]
  fun_prop

/-- The actual path is self-adjoint at all parameters. -/
theorem actual_self (n : ℕ) (s : ℝ) : IsSelfAdjoint (actual n s) :=
  lift_self (symH_isHermitian _ _ _)

/-- Restricting a linear schedule to an initial segment changes
the physical duration by the same factor as the parameter. -/
theorem prefix_state (n : ℕ) (r T : ℝ) (v : Sector n) :
    state (fun t => actual n (r*t)) (r*T) v 1 = state (actual n) T v r := by
  let ψ := fun t => state (actual n) T v (r*t)
  have hc : Continuous (fun t => actual n (r*t)) := (actual_continuous n).comp
    (continuous_const.mul continuous_id)
  have hd (t : ℝ) : HasDerivAt ψ
      ((-Complex.I*((r*T:ℝ):ℂ)) • actual n (r*t) (ψ t)) t := by
    have h := (state_derivative (actual_continuous n) T v (r*t)).scomp t
      ((hasDerivAt_id' t).const_mul r)
    rw [mul_one,← Complex.coe_smul,smul_smul] at h
    rw [show -Complex.I*((r*T:ℝ):ℂ) = (r:ℂ)*(-Complex.I*(T:ℂ)) by push_cast;ring]
    exact h
  have he := determined hc (fun _ => actual_self n _) hd 1
  have h₀ : ψ 0 = v := by rw [show ψ 0 = state (actual n) T v (r*0) from rfl,
    mul_zero,state_initial (actual_continuous n)]
  rw [h₀] at he
  exact he.symm.trans (by unfold ψ;rw [mul_one])

/-- Upper bound for the adiabatic numerator on the prefix. -/
def budget (δ : ℝ) := 4*(32/δ)^2*7 + 48*(32/δ)^3*7^2

/-- The cubic velocity and quadratic gap cancel all positive powers
of n in the adiabatic numerator. -/
theorem early_budget (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    Data.cost (early hr hδ).g ‖(early hr hδ).B‖ ≤ budget δ := by
  have hd := hδ.1
  have hn : 0 < n := by have := hr.1;omega
  have hu := early_velocity hr hδ
  have hg := (early hr hδ).positive
  have he : (early hr hδ).g⁻¹ = 32/δ/(n:ℝ)^2 := by
    change (δ/32*(n:ℝ)^2)⁻¹ = 32/δ/(n:ℝ)^2
    field_simp
  apply le_trans (b := Data.cost (early hr hδ).g (7*(n:ℝ)^3))
  · exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity))
  rw [Data.cost,he,budget]
  apply add_le_add
  · have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have eq : 4*(32/δ/(n:ℝ)^2)^2*(7*(n:ℝ)^3) = 4*(32/δ)^2*7/(n:ℝ) := by field_simp
    rw [eq]
    exact div_le_self (by positivity) h
  · apply le_of_eq
    field_simp

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
