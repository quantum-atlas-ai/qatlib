/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Canonical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sparse structure constants of the quadratic Lie algebra
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}

/-- The infinitesimal action on a canonical coordinate has only
two terms. It is computed using the actual CCR on the domain. -/
theorem quadratic_action (h : Canonical x p) (a b c : Axis M) :
    ad (quadratic x p a b) (observable x p c) =
      omega b c • observable x p a + omega a c • observable x p b := by
  have hc (r : ℝ) : (-Complex.I/2)*(Complex.I*(r:ℂ)) = (r:ℂ)/2 := by
    rw [show (-Complex.I/2)*(Complex.I*(r:ℂ)) =
      -(Complex.I*Complex.I)*(r:ℂ)/2 by ring,Complex.I_mul_I]
    ring
  simp only [quadratic,left_scalar,left_add,left_product,canonical_form h,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul,smul_add,← mul_smul,hc]
  rw [← Complex.coe_smul (omega b c),← Complex.coe_smul (omega a c)]
  module

/-- Four signed coordinate pairs suffice for the commutator of
two symmetrically ordered quadratics. Coincident pairs may cancel. -/
theorem quadratic_bracket (h : Canonical x p) (a b c d : Axis M) :
    ad (quadratic x p a b) (quadratic x p c d) =
      omega b c • quadratic x p a d + omega a c • quadratic x p b d +
      omega b d • quadratic x p c a + omega a d • quadratic x p c b := by
  change ad (quadratic x p a b) ((-Complex.I/2) • (observable x p c * observable x p d +
    observable x p d * observable x p c)) = _
  rw [right_scalar,map_add,derivation,derivation]
  simp only [quadratic_action h]
  simp only [quadratic,add_mul,mul_add,mul_smul_comm,
    smul_mul_assoc,smul_add]
  simp only [smul_comm (-Complex.I/2 : ℂ) (omega _ _)]
  abel

/-- The original quadratic primitive with coefficient one half
is half of the diagonal generator used here. -/
theorem diagonal (x p : Fin M → Operator D) (a : Axis M) :
    quadratic x p a a = (2:ℝ) • square (observable x p a) := by
  rw [quadratic,square,smul_add,two_smul]

/-- Position pairs in different modes commute, so the physical
cross primitive only differs from the chosen direction by sign. -/
theorem position_pair (h : Canonical x p) (i j : Fin M) :
    quadratic x p (.inl i) (.inl j) = -(Complex.I • (x i*x j)) := by
  have he : x j*x i = x i*x j := sub_eq_zero.mp (h.xx j i)
  change (-Complex.I/2) • (x i*x j+x j*x i) = _
  rw [he,smul_add,← add_smul,show -Complex.I/2 + -Complex.I/2 = -Complex.I by ring,neg_smul]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
