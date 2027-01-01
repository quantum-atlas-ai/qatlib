/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Program
public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Flip

@[expose] public section

/-!
# A two-wire controlled flip for the CSP sign convention

The sign of true is +1, so toggling on a false control multiplies
the target sign by the control sign. The controlled flip below is
proved unitary on the full register and supported on its two sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V : Type} [DecidableEq V] (c t : V)

/-- Toggle t if the control c is false. -/
def toggleIf (x : V → Bool) := if x c then x else toggle t x

/-- The update leaves any other bit unchanged. -/
theorem off {u : V} (hu : u ≠ t) (x : V → Bool) : toggleIf c t x u = x u := by
  rw [toggleIf]
  split
  · rfl
  · simp [toggle,hu]

/-- The same controlled flip undoes the update. -/
theorem inverse (h : c ≠ t) (x : V → Bool) : toggleIf c t (toggleIf c t x) = x := by
  rw [toggleIf,off c t h]
  unfold toggleIf
  cases x c <;> simp [toggle_twice]

/-- Flips outside the controls commute with this update. -/
theorem commute {u : V} (hu : c ≠ u) (x : V → Bool) :
    toggleIf c t (toggle u x) = toggle u (toggleIf c t x) := by
  rw [toggleIf,toggleIf,show toggle u x c = x c by simp [toggle,hu]]
  cases x c <;> simp [toggle_comm u t]

variable [Fintype V]

/-- Matrix of a negative-control NOT on two specified wires. -/
def control : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun x y => if toggleIf c t x = y then 1 else 0

/-- Left action of the controlled permutation. -/
theorem control_mul (A : Matrix (V → Bool) (V → Bool) ℂ) (x y : V → Bool) :
    (control c t * A) x y = A (toggleIf c t x) y := by
  simp [control,Matrix.mul_apply]

/-- Applying the gate twice gives the identity. -/
theorem control_sq (h : c ≠ t) : control c t * control c t = 1 := by
  ext x y
  rw [control_mul,Matrix.one_apply]
  simp [control,inverse c t h]

/-- Unitarity on arbitrary superpositions. -/
theorem unitary (h : c ≠ t) : control c t ∈ unitaryGroup (V → Bool) ℂ := by
  have hh : (control c t)ᴴ = control c t := by
    ext x y
    have hi : toggleIf c t y = x ↔ toggleIf c t x = y :=
      ⟨fun e => e ▸ inverse c t h y,fun e => e ▸ inverse c t h x⟩
    simp [control,Matrix.conjTranspose_apply,hi]
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,hh,control_sq c t h]

/-- The controlled operation acts on at most the two named sites. -/
theorem control_local : ActsOn {c,t} (control c t) := by
  intro v hv
  have h₁ : c ≠ v := fun h => hv (by simp [h])
  have h₂ : v ≠ t := fun h => hv (by simp [h])
  constructor
  · change bitX v * control c t = control c t * bitX v
    ext x y
    rw [control_mul]
    simp only [bitX,Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [control,Matrix.of_apply,commute c t h₁]
  · change bitZ v * control c t = control c t * bitZ v
    ext x y
    rw [bitZ,Matrix.diagonal_mul,Matrix.mul_diagonal,control,Matrix.of_apply]
    split
    · next he => subst y;simp [off c t h₂]
    · simp

/-- A legal one-gate word in the existing circuit semantics. -/
theorem control_spec (h : c ≠ t) :
    Implements {c,t} [.gate (control c t)] (control c t) 1 :=
  Implements.single (unitary c t h) ⟨_,Finset.Subset.refl _,by simp [h],control_local c t⟩

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Gates
