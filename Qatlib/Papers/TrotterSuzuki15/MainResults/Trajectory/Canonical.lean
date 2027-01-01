/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.QuadraticNorm
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The canonical bracket and its exact cutoff defect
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


/-- Coordinate action of a diagonal operator below the cutoff. -/
theorem diagonal_onState {D : ℕ} (d : Fin D → ℂ) (z : Space (Fin D)) (i : Fin D) :
    onState z (Matrix.diagonal d) i = d i * z i := Matrix.mulVec_diagonal d z i

/-- On a state below the highest retained occupation, the finite
creation and annihilation matrices obey the exact canonical relation. -/
theorem canonical {m D : ℕ} {v : State} (hv : Low m v) (hd : m+1 ≤ D) :
    lift (pfComm (oscillatorLowering D) (raising D)) v = v := by
  have he : onState (cut D v) (pfComm (oscillatorLowering D) (raising D)) = cut D v := by
    rw [pfComm,raising,oscillator_lower_raise,oscillator_raise_lower,Matrix.diagonal_sub]
    ext i
    rw [diagonal_onState,cut_apply]
    by_cases hi : i.val+1 < D
    · simp [raisingWeight,hi]
    rw [hv _ (by omega),mul_zero]
  rw [lift_eq,he,hv.pad_cut (by omega)]

/-- The truncation defect of the commutator of the two unnormalized
directions. It is retained explicitly in finite polynomial identities. -/
def edge (D : ℕ) : Op D := plus D * minus D - minus D * plus D - (1 + 1)

/-- The truncation defect annihilates every vector with one unused
level at the top. -/
theorem edge_zero {m D : ℕ} {v : State} (hv : Low m v) (hd : m+1 ≤ D) :
    lift (edge D) v = 0 := by
  have he : edge D =
      pfComm (oscillatorLowering D) (raising D) + pfComm (oscillatorLowering D) (raising D) -
        (1+1) := by
    unfold edge plus minus pfComm
    noncomm_ring
  rw [he,lift_sub,lift_add,lift_add,canonical hv hd,lift_one,hv.pad_cut (by omega),sub_self]

/-- The defect also vanishes after any local polynomial whose
output still has at least one unused level. -/
theorem edge_after {b m D : ℕ} {X : Family} {v : State}
    (h : Local b X) (hv : Low m v) (hd : m+b+1 ≤ D) :
    lift (edge D) (lift (X D) v) = 0 :=
  edge_zero (h.low hv (by omega)) hd

/-- A matrix multiple by a natural number transfers to the same
integer scaling of the state vector. -/
theorem lift_nat_smul {D : ℕ} (n : ℕ) (X : Op D) (v : State) :
    lift (n • X) v = (n:ℂ) • lift X v := by
  rw [← Nat.cast_smul_eq_nsmul ℂ,lift_smul]

/-- A finite matrix action preserves the sign of a negated operator. -/
theorem lift_neg {D : ℕ} (X : Op D) (v : State) : lift (-X) v = -lift X v := by
  rw [lift_eq,map_neg,map_neg,lift_eq]

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
