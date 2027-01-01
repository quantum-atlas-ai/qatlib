/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction

@[expose] public section

/-!
# Two arbitrary layers on three wires

One layer acts by an arbitrary two-qubit unitary on a chosen pair
and an arbitrary one-qubit unitary on the remaining wire. Local
operations on the pair can be included in its unitary. We examine
all ordered choices of the two pairs on the same three wires.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction

/-- Single-qubit unitaries. -/
abbrev Single := Matrix.unitaryGroup Bool ℂ

/-- Arbitrary two-qubit unitaries. -/
abbrev Double := Matrix.unitaryGroup Pair ℂ

/-- The first two wires are controls and the third is the target. -/
abbrev Operator := Matrix (Pair × Bool) (Pair × Bool) ℂ

/-- Restrict the input target to zero, retaining both output slices. -/
def slices (M : Operator) : Slices :=
  fun z => Matrix.of fun y x => M (y,z) (x,false)

/-- A layer on the two controls and a local rotation of the flag. -/
def controls (U : Double) (c : Single) : Operator := TensorGate U.val c.val

/-- A layer on the second control and the flag, with a free local
rotation of the first control. -/
def coupled (U : Double) (a : Single) : Operator :=
  Matrix.of fun y x => a.val y.1.1 x.1.1 * U.val (y.1.2,y.2) (x.1.2,x.2)

/-- Two independent single-qubit rotations as a two-wire unitary. -/
def parallel (a b : Single) : Double :=
  ⟨TensorGate a.val b.val, tensorGate_unitary a.property b.property⟩

/-- Exchange the names of the two controls, leaving the flag fixed. -/
def swap (M : Operator) : Operator :=
  M.submatrix (Equiv.prodCongr (Equiv.prodComm Bool Bool) (Equiv.refl Bool))
    (Equiv.prodCongr (Equiv.prodComm Bool Bool) (Equiv.refl Bool))

/-- Renaming twice recovers the original matrix. -/
theorem swap_twice (M : Operator) : swap (swap M) = M := rfl

/-- Both layers have their controls exchanged by the same relabelling. -/
theorem swap_mul (M N : Operator) : swap (M * N) = swap M * swap N :=
  (Matrix.submatrix_mul_equiv M N _ _ _).symm

/-- Even the weak detection condition is invariant under exchange
of the two input labels. -/
theorem swap_detects {M : Operator} (h : Detects (slices M)) :
    Detects (slices (swap M)) := by
  obtain ⟨hz,⟨⟨a,b⟩,h₁⟩,⟨⟨c,d⟩,h₀⟩⟩ := h
  refine ⟨?_,⟨(b,a),h₁⟩,⟨(d,c),h₀⟩⟩
  rintro ⟨i,j⟩ h ⟨k,l⟩
  exact hz (j,i) (fun he => h (congrArg Prod.swap he)) (l,k)

/-- Exchange the two indices in a two-wire unitary. -/
def exchange (U : Double) : Double :=
  let e := Equiv.prodComm Bool Bool
  ⟨U.val.submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp U.property,
      Matrix.submatrix_one_equiv]⟩

/-- The exchanged control pair is still a control-only layer. -/
theorem swap_controls (U : Double) (c : Single) :
    swap (controls U c) = controls (exchange U) c := rfl

/-- The clean-input slice of a controlled-pair-only operation. -/
theorem controls_forbidden (U : Double) (c : Single) :
    ¬ Detects (slices (controls U c)) := by
  intro hw
  apply one_contact hw U 1 (c.val true false • (1 : Matrix Bool Bool ℂ))
  have h : onSecond (c.val true false • (1 : Matrix Bool Bool ℂ)) =
      c.val true false • (1 : Matrix Pair Pair ℂ) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [onSecond, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h, show (1 : Double).val = 1 from rfl, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  exact mul_comm _ _

/-- A single interaction between a control and the target also fails. -/
theorem coupled_forbidden (U : Double) (a : Single) :
    ¬ Detects (slices (coupled U a)) := by
  intro hw
  let C := Matrix.of (fun i j => U.val (i,true) (j,false))
  apply one_contact hw (parallel a 1) 1 C
  have h : onSecond C = TensorGate (1 : Matrix Bool Bool ℂ) C := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [onSecond, tensorGate_apply, Matrix.one_apply]
  rw [show (1 : Double).val = 1 from rfl, Matrix.mul_one, h,
    show (parallel a 1).val = TensorGate a.val (1 : Matrix Bool Bool ℂ) from rfl,
    tensorGate_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- Repetition on the same control pair leaves a single such layer. -/
theorem controls_mul (U V : Double) (a b : Single) :
    controls U a * controls V b = controls (U * V) (a * b) :=
  tensorGate_mul _ _ _ _

/-- Repetition on the same target pair leaves a single such layer. -/
theorem coupled_mul (U V : Double) (a b : Single) :
    coupled U a * coupled V b = coupled (U * V) (a * b) := by
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
  change _ = (a.val * b.val) i l * (U.val * V.val) (j,k) (m,n)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, coupled, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  simp only [Fintype.sum_bool]
  ring

end Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
