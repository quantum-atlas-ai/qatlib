/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Moments
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The number Hamiltonian and its physical expectation as an occupation sum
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


open scoped InnerProductSpace

/-- A sufficiently large cutoff evaluates the harmonic polynomial
exactly on a core vector, including every intermediate ladder action. -/
theorem harmonic_lift (v : core) {D : ℕ} (hd : level v+2 ≤ D) :
    (hamiltonian 1 v : State) = Complex.I • lift (oscillatorGenerators D).sum v := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hq : (((Q ^ 2) v) : State) = lift (plus D ^ 2) v := by
    rw [sq,sq]
    exact local_plus.product_eq local_plus v (low_level v) hd
  have hr : (((R ^ 2) v) : State) = lift (minus D ^ 2) v := by
    rw [sq,sq]
    exact local_minus.product_eq local_minus v (low_level v) hd
  rw [hamiltonian,Nat.mul_one,position,momentum,smul_pow,smul_pow,
    mul_pow,Complex.I_sq,inv_pow,hs,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,hq,hr,
    generators,List.sum_cons,List.sum_singleton,potential,kinetic,lift_add,lift_smul,lift_smul]
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_comm]
  have h1 : Complex.I * (-Complex.I/4) = 1/2 * (2:ℂ)⁻¹ := by
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I]
    norm_num
  have h2 : Complex.I * (Complex.I/4) = 1/2 * (-1 * (2:ℂ)⁻¹) := by
    rw [← mul_div_assoc,Complex.I_mul_I]
    norm_num
  rw [h1,h2]

/-- The number form has its true diagonal on every coordinate. -/
theorem harmonic_coordinate (v : core) (i : ℕ) :
    (hamiltonian 1 v : State) i = ((i:ℂ)+1/2) * (v : State) i := by
  let D := level v + i + 2
  let j : Fin D := ⟨i,by unfold D; omega⟩
  rw [harmonic_lift v (D := D) (by unfold D; omega),oscillator_generators_sum,
    lift_eq,lp.coeFn_smul,Pi.smul_apply]
  change Complex.I • pad D _ j.val = _
  rw [pad_apply,diagonal_onState,cut_apply,oscillator_energy_interior j (by unfold D j; simp)]
  change Complex.I * (-Complex.I * ((i:ℂ)+1/2) * (v : State) i) = _
  rw [← mul_assoc,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

/-- The harmonic expectation is exactly the sum of occupation
probabilities weighted by their numbers plus one half. -/
theorem harmonic_sum (v : core) :
    HasSum (fun i : ℕ => ((i:ℝ)+1/2) * ‖(v : State) i‖^2)
      (pairing v (hamiltonian 1 v)) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (v:State) (hamiltonian 1 v : State)
  refine (h.mapL Complex.reCLM).congr_fun fun i => ?_
  symm
  rw [harmonic_coordinate]
  change Complex.re (inner ℂ ((v:State) i) ((((i:ℂ)+1/2):ℂ) • (v:State) i)) = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re,← Complex.ofReal_pow]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
