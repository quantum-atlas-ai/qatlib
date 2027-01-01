/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Canonical
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic bracket identities retaining every finite top-edge term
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


variable {m D : ℕ} {v : State}

/-- Algebraic square commutator with all terms from the defect of
the canonical relation exposed. -/
theorem square_expansion (D : ℕ) :
    let P := plus D
    let R := minus D
    let K := edge D
    pfComm (P^2) (R^2) = (4:ℕ) • (P*R+R*P) +
      (P*(K*R) + P*(R*K) + K*(R*P) + R*(K*P)) := by
  dsimp only [edge,pfComm]
  noncomm_ring

/-- Action of the position square on the mixed term, including the
unremoved edge of the truncated model. -/
theorem position_expansion (D : ℕ) :
    let P := plus D
    let R := minus D
    let K := edge D
    pfComm (P^2) (P*R+R*P) = (8:ℕ) • P^2 +
      (P*(P*K) + P*(K*P) + P*(K*P) + K*(P*P)) := by
  dsimp only [edge,pfComm]
  noncomm_ring

/-- Action of the momentum square with every edge term retained. -/
theorem momentum_expansion (D : ℕ) :
    let P := plus D
    let R := minus D
    let K := edge D
    pfComm (R^2) (P*R+R*P) = -((8:ℕ) • R^2) -
      (R*(R*K) + R*(K*R) + R*(K*R) + K*(R*R)) := by
  dsimp only [edge,pfComm]
  noncomm_ring

/-- The first relation on all inputs three or more levels from the boundary. -/
theorem square_interior (hv : Low m v) (hd : m+3 ≤ D) :
    lift (pfComm (plus D ^ 2) (minus D ^ 2)) v =
      (4:ℂ) • lift (plus D * minus D + minus D * plus D) v := by
  have h0 := edge_zero (D := D) hv (by omega)
  have hp := edge_after (D := D) local_plus hv (by omega)
  have hr := edge_after (D := D) local_minus hv (by omega)
  have hrp := edge_after (D := D) (Local.mul local_minus local_plus) hv hd
  rw [lift_mul] at hrp
  rw [square_expansion,lift_add]
  have h4 := lift_nat_smul 4 (plus D * minus D + minus D * plus D) v
  push_cast at h4
  rw [h4]
  simp only [lift_add,lift_mul,h0,hp,hr,hrp,map_zero,add_zero]

/-- The second relation on vectors with the same available margin. -/
theorem position_interior (hv : Low m v) (hd : m+3 ≤ D) :
    lift (pfComm (plus D ^ 2) (plus D * minus D + minus D * plus D)) v =
      (8:ℂ) • lift (plus D ^ 2) v := by
  have h0 := edge_zero (D := D) hv (by omega)
  have hp := edge_after (D := D) local_plus hv (by omega)
  have hpp := edge_after (D := D) (Local.mul local_plus local_plus) hv hd
  rw [lift_mul] at hpp
  rw [position_expansion,lift_add]
  have h8 := lift_nat_smul 8 (plus D ^ 2) v
  push_cast at h8
  rw [h8]
  simp only [lift_add,lift_mul,h0,hp,hpp,map_zero,add_zero]

/-- The third relation on vectors with the same available margin. -/
theorem momentum_interior (hv : Low m v) (hd : m+3 ≤ D) :
    lift (pfComm (minus D ^ 2) (plus D * minus D + minus D * plus D)) v =
      -(8:ℂ) • lift (minus D ^ 2) v := by
  have h0 := edge_zero (D := D) hv (by omega)
  have hr := edge_after (D := D) local_minus hv (by omega)
  have hrr := edge_after (D := D) (Local.mul local_minus local_minus) hv hd
  rw [lift_mul] at hrr
  rw [momentum_expansion,lift_sub,lift_neg]
  have h8 := lift_nat_smul 8 (minus D ^ 2) v
  push_cast at h8
  rw [h8,neg_smul]
  simp only [lift_add,lift_mul,h0,hr,hrr,map_zero,add_zero,sub_zero]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
