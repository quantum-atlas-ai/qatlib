/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Domain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical position and momentum on a common invariant number domain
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


/-- Multiplication of stabilized operators is read off in one cutoff
that contains the supports of the input and both successive actions. -/
theorem Local.product_eq {b c : ℕ} {X Y : Family} (h : Local b X) (g : Local c Y)
    (v : core) {m D : ℕ} (hv : Low m (v : State)) (hd : m+c+b ≤ D) :
    ((h.operator * g.operator) v : State) = lift (X D * Y D) v := by
  rw [Module.End.mul_apply,h.operator_eq _ (g.operator_low v hv) hd,
    g.operator_eq v hv (show m+c ≤ D by omega),lift_mul]

/-- The algebraic bracket on the common invariant domain. -/
def bracket (A B : End) : End := A*B-B*A

/-- Complex bilinearity of the domain bracket. -/
theorem bracket_smul (a b : ℂ) (X Y : End) :
    bracket (a • X) (b • Y) = (a*b) • bracket X Y := by
  simp only [bracket,mul_smul_comm,smul_mul_assoc,mul_smul]
  rw [smul_comm b a]
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_sub]

/-- The coordinate √2 x on the invariant number domain. -/
def Q : End := local_plus.operator

/-- The coordinate −i√2 p on the invariant number domain. -/
def R : End := local_minus.operator

/-- The unscaled canonical bracket, now exactly valid on the full
finite number domain without any residual boundary. -/
theorem QR : bracket Q R = (2:ℂ) • (1:End) := by
  apply LinearMap.ext
  intro v
  let m := level v
  let D := m+1+1
  have hv : Low m (v : State) := low_level v
  have h := edge_zero hv (D := D) (by unfold D; omega)
  rw [edge,lift_sub,lift_sub,lift_add,lift_one,hv.pad_cut (by unfold D; omega)] at h
  rw [bracket,two_smul]
  apply Subtype.ext
  change ((Q * R) v : State) - ((R * Q) v : State) = (v : State) + (v : State)
  rw [show ((Q * R) v : State) = lift (plus D * minus D) v from
    local_plus.product_eq local_minus v hv le_rfl,
    show ((R * Q) v : State) = lift (minus D * plus D) v from
    local_minus.product_eq local_plus v hv le_rfl]
  exact sub_eq_zero.mp h

/-- Physical position in the normalization used for Eq. (16). -/
def position : End := (Real.sqrt 2 : ℂ)⁻¹ • Q

/-- Physical momentum in the normalization used for Eq. (16). -/
def momentum : End := (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) • R

/-- The ladder coefficients give the canonical commutator iI
in the original physical normalization. -/
theorem CCR : bracket position momentum = Complex.I • (1:End) := by
  rw [position,momentum,bracket_smul,QR,smul_smul]
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  congr 1
  field_simp
  rw [h]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
