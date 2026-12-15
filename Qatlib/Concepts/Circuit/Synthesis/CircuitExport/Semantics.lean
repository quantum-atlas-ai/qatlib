/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Syntax
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Matrix semantics of open circuits

The interpretation supplies one matrix for each open slot on its ordered interface. Wire
placement preserves every spectator bit. In a coherent control block the full complex matrix
is applied, including its phase. `Qatlib.Concepts.CircuitExport.Circuit.wellFormed` checks
control-wire protection and slot capabilities before export.
-/

namespace Qatlib.Concepts.CircuitExport

open Qatlib.Foundations.PureStateMath Matrix
open scoped Matrix Classical

/-- An operator on the computational basis of `n` Boolean wires. -/
abbrev Operator (n : Nat) := Matrix (Reg n) (Reg n) ℂ

/-- An environment gives each open slot an operator on its own interface. -/
abbrev Bindings (slots : List Slot) := (slot : Fin slots.length) → Operator slots[slot].width

/-- Bind the sole slot of a single-oracle circuit. -/
noncomputable def singleBinding {slot : Slot} (U : Operator slot.width) : Bindings [slot] :=
  fun index => by
    have equal : index = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) index 0
    subst index
    exact U

/-- Place an operator in the ordered view, with the identity on the other wires. -/
noncomputable def View.place {n width : Nat} (view : View n width) (U : Operator width) :
    Operator n := fun row col =>
  if ∀ i : Fin n, i ∉ Set.range view → row i = col i then U (row ∘ view) (col ∘ view) else 0

/-- Placement on all wires in their existing order leaves the operator unchanged. -/
@[simp] theorem View.place_full {n : Nat} (U : Operator n) : (View.full n).place U = U := by
  ext row col
  have spectators : ∀ i : Fin n, i ∉ Set.range (View.full n) → row i = col i := by
    intro i outside
    exact (outside ⟨i, rfl⟩).elim
  simp only [View.place, ite_eq_left spectators]
  rfl

/-- The first `n` wires of a register of width `n + m`. -/
def inputView (n m : Nat) : View (n + m) n := View.slice 0 n (by omega)

/-- Read the consecutive address and answer registers from their flattened wire order. -/
def splitRegister (n m : Nat) : Reg (n + m) ≃ Reg n × Reg m :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool)

/-- Interpret a one-bit answer register as a Boolean. -/
def oneBit : Reg 1 ≃ Bool where
  toFun state := state 0
  invFun bit := fun _ => bit
  left_inv state := funext fun i => congrArg state (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- The two-register basis with a Boolean answer. -/
def splitBit (n : Nat) : Reg (n + 1) ≃ Reg n × Bool :=
  (splitRegister n 1).trans (Equiv.prodCongr (Equiv.refl _) oneBit)

/-- Reindex an operator from the basis described by `e` into flattened wire order. -/
noncomputable def inBasis {n : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (e : Reg n ≃ I) : Matrix I I ℂ ≃ₐ[ℂ] Operator n :=
  Matrix.reindexAlgEquiv ℂ ℂ e.symm

/-- The reindexed operator uses the same coordinate convention for rows and columns. -/
theorem in_basis_apply {n : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (e : Reg n ≃ I) (U : Matrix I I ℂ) (row col : Reg n) :
    inBasis e U row col = U (e row) (e col) := rfl

/-- Reindexing commutes with the action of the matrix on every input state. -/
theorem apply_gate_in_basis {n : Nat} {I : Type} [Fintype I] [DecidableEq I]
    (e : Reg n ≃ I) (U : Matrix I I ℂ) (ψ : QState I) :
    ApplyGate (inBasis e U) (ψ ∘ e) = (ApplyGate U ψ) ∘ e := by
  funext state
  simp only [ApplyGate, Matrix.mulVec, dotProduct, in_basis_apply, Function.comp_apply]
  exact e.sum_comp (fun col => U (e state) col * ψ col)

/-- The spectator bits of the first register form the second register. -/
private theorem split_spectators (n m : Nat) (row col : Reg (n + m)) :
    (∀ i : Fin (n + m), i ∉ Set.range (inputView n m) → row i = col i) ↔
      (splitRegister n m row).2 = (splitRegister n m col).2 := by
  constructor
  · intro h
    funext i
    change row (Fin.natAdd n i) = col (Fin.natAdd n i)
    apply h
    rintro ⟨j, equal⟩
    have numbers := congrArg Fin.val equal
    change 0 + j.val = n + i.val at numbers
    omega
  · intro h i outside
    refine Fin.addCases (fun j outside => ?_) (fun j _ => ?_) i outside
    · exact (outside ⟨j, Fin.ext (Nat.zero_add _)⟩).elim
    · exact congrFun h j

/-- An operation on the first register acts as the identity on the answer register. -/
theorem place_input (n m : Nat) (U : Operator n) :
    (inputView n m).place U = inBasis (splitRegister n m) (TensorGate U 1) := by
  ext row col
  have addr (state : Reg (n + m)) : state ∘ inputView n m = (splitRegister n m state).1 := by
    funext i
    exact congrArg state (Fin.ext (Nat.zero_add _))
  change (inputView n m).place U row col =
    U (splitRegister n m row).1 (splitRegister n m col).1 *
      (1 : Operator m) (splitRegister n m row).2 (splitRegister n m col).2
  simp only [View.place, split_spectators, addr, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- The address operation has the same lift when the single answer wire is indexed by `Bool`. -/
theorem place_input_bit (n : Nat) (U : Operator n) :
    (inputView n 1).place U = inBasis (splitBit n) (TensorGate U 1) := by
  rw [place_input]
  ext row col
  change U (splitRegister n 1 row).1 (splitRegister n 1 col).1 *
      (1 : Operator 1) (splitRegister n 1 row).2 (splitRegister n 1 col).2 =
    U (splitRegister n 1 row).1 (splitRegister n 1 col).1 *
      (1 : Matrix Bool Bool ℂ) (oneBit (splitRegister n 1 row).2) (oneBit (splitRegister n 1 col).2)
  simp only [Matrix.one_apply, oneBit.injective.eq_iff]

/-- The tensor power of a one-qubit matrix on the wires of one operand. -/
noncomputable def tensorPower (width : Nat) (gate : Matrix Bool Bool ℂ) : Operator width :=
  Matrix.of fun row col => ∏ i, gate (row i) (col i)

/-- A gate on the final wire acts as the identity on the address register. -/
theorem place_answer_bit (n : Nat) (gate : Matrix Bool Bool ℂ) :
    (View.single (Fin.last n)).place (tensorPower 1 gate) =
      inBasis (splitBit n) (TensorGate 1 gate) := by
  ext row col
  change (View.single (Fin.last n)).place (tensorPower 1 gate) row col =
    (1 : Operator n) (splitBit n row).1 (splitBit n col).1 * gate (splitBit n row).2 (splitBit n col).2
  have spectators : (∀ i : Fin (n + 1), i ∉ Set.range (View.single (Fin.last n)) → row i = col i) ↔
      (splitBit n row).1 = (splitBit n col).1 := by
    constructor
    · intro eq
      funext i
      change row (Fin.castAdd 1 i) = col (Fin.castAdd 1 i)
      apply eq
      rintro ⟨j, equal⟩
      have numbers := congrArg Fin.val equal
      change n = i.val at numbers
      omega
    · intro eq i outside
      refine Fin.addCases (fun j _ => congrFun eq j) (fun j outside => ?_) i outside
      have same : Fin.natAdd n j = Fin.last n := Fin.ext (by simp)
      exact (outside ⟨0, same.symm⟩).elim
  simp only [View.place, spectators, tensorPower, Matrix.of_apply, Fin.prod_univ_one,
    Function.comp_apply, View.single_apply, Matrix.one_apply]
  change (if (splitBit n row).1 = (splitBit n col).1 then
      gate ((splitBit n row).2) ((splitBit n col).2) else 0) = _
  split <;> simp_all

/-- Y rotation with output-indexed rows and input-indexed columns. -/
noncomputable def rotateY (angle : ℚ) : Matrix Bool Bool ℂ :=
  let half : ℝ := (angle : ℝ) / 2
  Matrix.of fun row col =>
    if row = col then (Real.cos half : ℂ)
    else if row then (Real.sin half : ℂ) else -(Real.sin half : ℂ)

/-- The exact complex phase of an angle in radians. -/
noncomputable def phaseValue (angle : ℚ) : ℂ := Complex.exp ((angle : ℂ) * Complex.I)

/-- The value of each bit of an unsigned little-endian control pattern. -/
def pattern {width : Nat} (value : Fin (2 ^ width)) : Reg width :=
  fun i => value.val.testBit i.val

/-- Apply an operator in the sector where both indices match the coherent guard. -/
noncomputable def controlled {n width : Nat} (view : View n width)
    (value : Fin (2 ^ width)) (U : Operator n) : Operator n :=
  Matrix.of fun row col =>
    if row ∘ view = pattern value ∧ col ∘ view = pattern value then U row col else (1 : Operator n) row col

/-- Evaluate the circuit for all inputs, independently of the terminal readout. -/
noncomputable def Circuit.matrix {slots : List Slot} {n : Nat} (bindings : Bindings slots) :
    Circuit slots n → Operator n
  | .id => 1
  | .seq first second => second.matrix bindings * first.matrix bindings
  | .h view => view.place (HadamardN _)
  | .x view => view.place (tensorPower _ PauliX)
  | .z view => view.place (tensorPower _ PauliZ)
  | .ry angle view => view.place (tensorPower 1 (rotateY angle))
  | .phase angle view => view.place (tensorPower _ (Matrix.diagonal fun bit : Bool =>
      if bit then phaseValue angle else 1))
  | .gphase angle => Matrix.diagonal fun _ => phaseValue angle
  | .call slot view => view.place (bindings slot)
  | .control view value body => controlled view value (body.matrix bindings)
  | .adjoint body => (body.matrix bindings)ᴴ
  | .repeat count body => body.matrix bindings ^ count

/-- The ordinary matrix word in circuit execution order. -/
noncomputable def matrixWord {I : Type} [Fintype I] [DecidableEq I] :
    List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | gate :: rest => matrixWord rest * gate

/-- The source sequence constructor evaluates to the product in execution order. -/
theorem Circuit.matrix_ofList {slots : List Slot} {n : Nat} (bindings : Bindings slots)
    (word : List (Circuit slots n)) :
    (Circuit.ofList word).matrix bindings = matrixWord (word.map (Circuit.matrix bindings)) := by
  induction word with
  | nil => rfl
  | cons gate rest ih => simp only [Circuit.ofList, Circuit.matrix, List.map_cons, matrixWord, ih]

end Qatlib.Concepts.CircuitExport
