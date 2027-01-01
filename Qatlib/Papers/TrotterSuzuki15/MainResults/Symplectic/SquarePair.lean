/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Brackets
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Control of fourth moments from canonical commutators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable {A B : Operator D} {u : ℝ}

/-- A direct fourth-degree identity for two canonical variables
with scalar commutator i times u. Symmetric ordering produces
the correction −2u² times the identity. -/
theorem square_pair (h : ad A B = (Complex.I * (u:ℂ)) • (1 : Operator D)) :
    (A*A)*(B*B) + (B*B)*(A*A) =
      B*(A*A)*B + B*(A*A)*B + ((-2*u^2:ℝ):ℂ) • (1 : Operator D) := by
  let z := Complex.I * (u:ℂ)
  have ha : ad (A*A) B = (z+z) • A := by
    rw [left_product,h,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,← add_smul]
  have he : (z+z)*z = ((-2*u^2:ℝ):ℂ) := by
    unfold z
    rw [show (Complex.I * (u:ℂ) + Complex.I * u)*(Complex.I*u) =
      2*(Complex.I*Complex.I)*(u:ℂ)^2 by ring,Complex.I_mul_I]
    push_cast
    ring
  calc
    _ = B*(A*A)*B + B*(A*A)*B + (ad (A*A) B * B - B * ad (A*A) B) := by
      simp only [ad,LinearMap.coe_mk,AddHom.coe_mk]
      noncomm_ring
    _ = _ := by
      rw [ha,smul_mul_assoc,mul_smul_comm,← smul_sub,
        show A*B-B*A = z • (1 : Operator D) from h,← mul_smul,he]

/-- Real pairing of the two squared directions. This identity
controls mixed moments without imposing any operator-norm bound
or an artificial boundary on the oscillator levels. -/
theorem square_inner (ha : Skew (Complex.I • A)) (hb : Skew (Complex.I • B))
    (h : ad A B = (Complex.I * (u:ℂ)) • (1 : Operator D)) (v : D) :
    RCLike.re (inner ℂ (A (A v)) (B (B v))) = ‖A (B v)‖^2 - u^2*‖v‖^2 := by
  have hh := congrArg (fun X : Operator D => RCLike.re (inner ℂ v (X v))) (square_pair h)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,Module.End.one_apply,
    inner_add_right,inner_smul_right,map_add] at hh
  rw [symmetry ha v,symmetry ha (A v),symmetry hb v,symmetry hb (B v),
    symmetry hb v,symmetry ha (B v),inner_self_eq_norm_sq] at hh
  rw [inner_re_symm (𝕜 := ℂ) (B (B v)) (A (A v)),inner_self_eq_norm_sq_to_K] at hh
  have he : RCLike.re (((-2*u^2:ℝ):ℂ) * (‖v‖:ℂ)^2) = -2*u^2*‖v‖^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
    rfl
  erw [he] at hh
  linarith only [hh]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
