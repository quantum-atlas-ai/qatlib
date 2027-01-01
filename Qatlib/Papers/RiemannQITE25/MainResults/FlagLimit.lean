/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
public import Qatlib.Papers.RiemannQITE25.MainResults.GateCount.GateCountModel

@[expose] public section

/-!
# The last fresh AND cannot be a two-layer computation

Two interactions cannot even yield a flag outcome specific to a
single address, allowing the two control outputs to change. We allow every ordered
pair of three-wire layers. Each layer permits an arbitrary two-qubit
unitary and an independent unitary on its spectator. In particular,
identities may be used to pad a shorter circuit. The inputs on the two
controls are unrestricted, with a zero target and no additional ancilla.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers

private theorem factor (a : Single) (D : Matrix Bool Bool ℂ) :
    (parallel a 1).val * onSecond D = TensorGate a.val D ∧
    onSecond D * (parallel a 1).val = TensorGate a.val D := by
  have hd : onSecond D = TensorGate (1 : Matrix Bool Bool ℂ) D := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [onSecond, tensorGate_apply, Matrix.one_apply]
  rw [hd, show (parallel a 1).val = TensorGate a.val (1 : Matrix Bool Bool ℂ) from rfl,
    tensorGate_mul, tensorGate_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨rfl,rfl⟩

/-- A control pair operation followed by an operation on the second control
and the flag has a repeated block in the target-one slice. -/
theorem controls_first (U V : Double) (a b : Single) :
    ¬ Detects (slices (coupled V b * controls U a)) := by
  intro hw
  let D : Matrix Bool Bool ℂ :=
    Matrix.of fun i j => ∑ k, V.val (i,true) (j,k) * a.val k false
  apply one_contact hw (parallel b 1) U D
  rw [(factor b D).1]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [slices, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, coupled,
    controls, tensorGate_apply, D, Fintype.sum_bool]
  ring

/-- The opposite order gives the same rank obstruction. -/
theorem controls_last (U V : Double) (a b : Single) :
    ¬ Detects (slices (controls V b * coupled U a)) := by
  intro hw
  let D : Matrix Bool Bool ℂ :=
    Matrix.of fun i j => ∑ k, b.val true k * U.val (i,k) (j,false)
  apply one_contact hw V (parallel a 1) D
  rw [Matrix.mul_assoc, (factor a D).2]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [slices, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, coupled,
    controls, tensorGate_apply, D, Fintype.sum_bool]
  ring

/-- The two spectator rotations can be absorbed into the respective
interactions on their own wires. -/
theorem distinct_contacts (U V : Double) (a b : Single) :
    ¬ Detects (slices (coupled V b * swap (coupled U a))) := by
  let A := (parallel b 1).val * U.val
  let B := V * parallel a 1
  suffices h : slices (coupled V b * swap (coupled U a)) = sequential A B.val by
    rw [h]
    exact two_contacts _ _
  funext t
  ext ⟨i,j⟩ ⟨k,l⟩
  change _ = sequential (TensorGate b.val 1 * U.val) (V.val * TensorGate a.val 1)
    t (i,j) (k,l)
  simp only [slices, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    coupled, swap, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Prod.swap, Equiv.prodComm_apply,
    Equiv.refl_apply, sequential, tensorGate_apply, Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, Finset.sum_ite_eq', ↓reduceIte]
  simp only [Fintype.sum_bool]
  ring

/-- One arbitrary two-wire unitary and a free local gate on its spectator. -/
inductive Layer where
  | both (U : Double) (a : Single)
  | first (U : Double) (a : Single)
  | second (U : Double) (a : Single)

/-- Action on the two controls and the target in that order. -/
def layer : Layer → Operator
  | .both U a => controls U a
  | .first U a => swap (coupled U a)
  | .second U a => coupled U a

/-- All nine ordered pair choices fail, even with phases on the output columns. -/
theorem cannot_detect (P Q : Layer) : ¬ Detects (slices (layer Q * layer P)) := by
  cases P <;> cases Q <;> simp only [layer] <;> intro h
  · rw [controls_mul] at h
    exact controls_forbidden _ _ h
  · have he := swap_detects h
    rw [swap_mul, swap_twice, swap_controls] at he
    exact controls_first _ _ _ _ he
  · exact controls_first _ _ _ _ h
  · have he := swap_detects h
    rw [swap_mul, swap_twice, swap_controls] at he
    exact controls_last _ _ _ _ he
  · have he := swap_detects h
    rw [swap_mul, swap_twice, swap_twice, coupled_mul] at he
    exact coupled_forbidden _ _ he
  · exact distinct_contacts _ _ _ _ h
  · exact controls_last _ _ _ _ h
  · have he := swap_detects h
    rw [swap_mul, swap_twice] at he
    exact distinct_contacts _ _ _ _ he
  · rw [coupled_mul] at h
    exact coupled_forbidden _ _ h

/-- In particular no pair of layers can write a fresh AND while
retaining the input bits, even up to address-dependent phases. -/
theorem impossible (P Q : Layer) : ¬ Writes (slices (layer Q * layer P)) :=
  fun h => cannot_detect P Q (detects_of_writes h)

/-- The budget assigned to the final flag in the measured ledger is
precisely the excluded two-layer budget for a separate three-wire join. -/
theorem final_charge :
    GateCount.finalRungCost true = 2 ∧
      ¬ ∃ P Q, Writes (slices (layer Q * layer P)) :=
  ⟨rfl, fun ⟨P,Q,h⟩ => impossible P Q h⟩

end Qatlib.Papers.RiemannQITE25.MainResults.FlagLimit
