/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspSourceOrbit
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.ReversibleModel.ReversibleOperationDefs

@[expose] public section

/-!
# Clean coordinate-power access with the action black box

[Kitaev1995], Equation (6) and Section 4. The restricted black box XORs
the encoding of the actual action value at a signed coordinate
address into its target register. One clean coordinate power uses
two calls to this same black box and a linear number of ordinary
bit gates. The address is preserved and the scratch register is
returned to zero.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AbelianStabil95.AbelianStabil.ReversibleModel
open scoped Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The address preserves both the original generator index and
the unsigned exponent. Its additional Boolean bit selects the sign. -/
abbrev AspActionMemory (k n r : ℕ) := (Fin k × Fin (r+1)) × (Bool × (Reg n × Reg n))

/-- The restricted action value at an encoded valid source input.
Outside the source input domain, extend it by the zero string. -/
def aspActionValue {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) (a : Fin k × Fin (r+1)) (neg : Bool) (x : Reg n) : Reg n :=
  let g : AspLattice k := a.2.val • Pi.single a.1 1
  if hx : ∃ y, e y = x then e ((if neg then -g else g) +ᵥ Classical.choose hx)
  else ZeroStr n

/-- On a valid input the extended value is exactly the action on that input. -/
theorem asp_action_value_encode {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) (j : Fin k) (m : Fin (r+1)) (neg : Bool) (x : I) :
    aspActionValue e (j,m) neg (e x) =
      e ((if neg then -(m.val • (Pi.single j 1 : AspLattice k)) else
        m.val • (Pi.single j 1 : AspLattice k)) +ᵥ x) := by
  unfold aspActionValue
  have hx : ∃ y, e y = e x := ⟨x, rfl⟩
  rw [dite_eq_left hx, e.injective (Classical.choose_spec hx)]

/-- The actual XOR action oracle, including its source input address. -/
def aspActionXor {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) (p : AspActionMemory k n r) : AspActionMemory k n r :=
  (p.1, p.2.1, p.2.2.1, bxor p.2.2.2 (aspActionValue e p.1 p.2.1 p.2.2.1))

/-- A single XOR action call is its own inverse. -/
theorem asp_action_xor_involutive {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) : Function.Involutive (aspActionXor (k := k) (r := r) e) := by
  rintro ⟨a,b,x,y⟩
  simp only [aspActionXor, bxor_bxor_cancel]

/-- Flipping the sign bit accesses the coordinate value with opposite exponent. -/
def aspActionSign {k n r : ℕ} (p : AspActionMemory k n r) : AspActionMemory k n r :=
  (p.1, !p.2.1, p.2.2)

/-- The sign-bit flip is a reversible single-bit operation. -/
private theorem asp_action_sign_involutive {k n r : ℕ} :
    Function.Involutive (@aspActionSign k n r) := by
  rintro ⟨a,b,x,y⟩
  cases b <;> rfl

/-- Copies one addressed bit with a CNOT into the other data register. -/
def aspActionCopyBit {k n r : ℕ} (back : Bool) (i : Fin n)
    (p : AspActionMemory k n r) : AspActionMemory k n r :=
  let (a,b,x,y) := p
  if back then (a,b,Function.update x i (x i ^^ y i),y)
  else (a,b,x,Function.update y i (y i ^^ x i))

/-- Each individual addressed bit copy is involutive. -/
private theorem asp_action_copy_bit_involutive {k n r : ℕ} (back : Bool) (i : Fin n) :
    Function.Involutive (@aspActionCopyBit k n r back i) := by
  rintro ⟨a,b,x,y⟩
  cases back <;> simp [aspActionCopyBit, Function.update_idem]

/-- The ordinary CNOT word copying every bit in the chosen direction. -/
def aspActionCopyWord (k n r : ℕ) (back : Bool) : Circuit (AspActionMemory k n r) :=
  (List.finRange n).map fun i => Step.gate (permMatrix (aspActionCopyBit back i))

/-- The first copy circuit XORs the first data register into the second. -/
private theorem asp_action_copy_run_forward {k n r : ℕ}
    (O : Matrix (AspActionMemory k n r) (AspActionMemory k n r) ℂ)
    (a : Fin k × Fin (r+1)) (b : Bool) (x y : Reg n) :
    Run O (aspActionCopyWord k n r false) (Ket (a,b,x,y)) = Ket (a,b,x,bxor y x) := by
  have h (is : List (Fin n)) (hn : is.Nodup) (y : Reg n) :
      Run O (is.map fun i => Step.gate (permMatrix (aspActionCopyBit false i))) (Ket (a,b,x,y)) =
        Ket (a,b,x,fun i => if i ∈ is then y i ^^ x i else y i) := by
    induction is generalizing y with
    | nil => simp
    | cons j js ih =>
      simp only [List.nodup_cons] at hn
      simp only [List.map_cons, Run, applyGate_permMatrix_ket
        (asp_action_copy_bit_involutive false j), aspActionCopyBit, Bool.false_eq_true, ite_false]
      rw [ih hn.2]
      congr 1
      apply congrArg (fun z => (a,b,x,z))
      funext i
      by_cases hi : i = j
      · subst i
        simp [hn.1]
      · simp [hi]
  change Run O ((List.finRange n).map fun i => Step.gate (permMatrix (aspActionCopyBit false i)))
    (Ket (a,b,x,y)) = Ket (a,b,x,fun i => y i ^^ x i)
  simpa only [List.mem_finRange, ite_true] using h (List.finRange n) (List.nodup_finRange n) y

/-- The reverse copy circuit XORs the second data register into the first. -/
private theorem asp_action_copy_run_backward {k n r : ℕ}
    (O : Matrix (AspActionMemory k n r) (AspActionMemory k n r) ℂ)
    (a : Fin k × Fin (r+1)) (b : Bool) (x y : Reg n) :
    Run O (aspActionCopyWord k n r true) (Ket (a,b,x,y)) = Ket (a,b,bxor x y,y) := by
  have h (is : List (Fin n)) (hn : is.Nodup) (x : Reg n) :
      Run O (is.map fun i => Step.gate (permMatrix (aspActionCopyBit true i))) (Ket (a,b,x,y)) =
        Ket (a,b,fun i => if i ∈ is then x i ^^ y i else x i,y) := by
    induction is generalizing x with
    | nil => simp
    | cons j js ih =>
      simp only [List.nodup_cons] at hn
      simp only [List.map_cons, Run, applyGate_permMatrix_ket
        (asp_action_copy_bit_involutive true j), aspActionCopyBit, ite_true]
      rw [ih hn.2]
      congr 1
      apply congrArg (fun z => (a,b,z,y))
      funext i
      by_cases hi : i = j
      · subst i
        simp [hn.1]
      · simp [hi]
  change Run O ((List.finRange n).map fun i => Step.gate (permMatrix (aspActionCopyBit true i)))
    (Ket (a,b,x,y)) = Ket (a,b,fun i => x i ^^ y i,y)
  simpa only [List.mem_finRange, ite_true] using h (List.finRange n) (List.nodup_finRange n) x

/-- The addressed copy words are unitary, query-free, and contain one CNOT per bit. -/
private theorem asp_action_copy_cost (k n r : ℕ) (b : Bool) :
    IsUnitaryCircuit (aspActionCopyWord k n r b) ∧
      QueryCount (aspActionCopyWord k n r b) = 0 ∧ GateCount (aspActionCopyWord k n r b) = n := by
  unfold aspActionCopyWord
  suffices ∀ is : List (Fin n),
    (let c : Circuit (AspActionMemory k n r) :=
      is.map fun i => Step.gate (permMatrix (aspActionCopyBit b i));
     IsUnitaryCircuit c ∧ QueryCount c = 0 ∧ GateCount c = is.length) by
    simpa using this (List.finRange n)
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, isUnitaryCircuit_gate, queryCount_gate, gateCount_gate,
      List.length_cons, permMatrix_unitary (asp_action_copy_bit_involutive b i), true_and]
    exact ⟨ih.1, ih.2.1, congrArg (·+1) ih.2.2⟩

/-- The in-place power word queries the actual restricted action
with the positive address, swaps data and scratch, and then clears
scratch by querying the negative address. -/
def aspActionPowerWord (k n r : ℕ) : Circuit (AspActionMemory k n r) :=
  [Step.query, Step.gate (permMatrix aspActionSign)] ++
    aspActionCopyWord k n r false ++ aspActionCopyWord k n r true ++
    aspActionCopyWord k n r false ++ [Step.query, Step.gate (permMatrix aspActionSign)]

/-- One clean power access uses exactly two calls to the same
restricted XOR black box, and (3n+2) ordinary bit gates. -/
theorem asp_action_power_word_cost (k n r : ℕ) :
    IsUnitaryCircuit (aspActionPowerWord k n r) ∧
      QueryCount (aspActionPowerWord k n r) = 2 ∧ GateCount (aspActionPowerWord k n r) = 3*n+2 := by
  obtain ⟨hf, hqf, hgf⟩ := asp_action_copy_cost k n r false
  obtain ⟨ht, hqt, hgt⟩ := asp_action_copy_cost k n r true
  have hsign : permMatrix (@aspActionSign k n r) ∈ Matrix.unitaryGroup (AspActionMemory k n r) ℂ :=
    permMatrix_unitary asp_action_sign_involutive
  simp [aspActionPowerWord, hf, ht, hqf, hqt, hgf, hgt, hsign, queryCount_append,
    gateCount_append]
  omega

/-- The two-query implementation performs the actual encoded positive
action while retaining its address and clearing the scratch register. -/
theorem asp_action_power_word_on_ket {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) (j : Fin k) (m : Fin (r+1)) (x : I) :
    Run (permMatrix (aspActionXor e)) (aspActionPowerWord k n r)
      (Ket ((j,m),false,e x,ZeroStr n)) =
        Ket ((j,m),false,e ((m.val • (Pi.single j 1 : AspLattice k)) +ᵥ x),ZeroStr n) := by
  let g : AspLattice k := m.val • Pi.single j 1
  let y := e (g +ᵥ x)
  have hforward : aspActionXor e ((j,m),false,e x,ZeroStr n) = ((j,m),false,e x,y) := by
    simp [aspActionXor, asp_action_value_encode, bxor_zero_left, y, g]
  have hinverse : aspActionXor e ((j,m),true,y,e x) = ((j,m),true,y,ZeroStr n) := by
    simp [aspActionXor, asp_action_value_encode, y, g, ← add_vadd, bxor_self]
  simp only [aspActionPowerWord, run_append, Run, applyGate_permMatrix_ket
    (asp_action_xor_involutive e), applyGate_permMatrix_ket asp_action_sign_involutive]
  rw [hforward]
  change _ = Ket ((j,m),false,y,ZeroStr n)
  rw [show aspActionSign ((j,m),false,e x,y) = ((j,m),true,e x,y) from rfl,
      asp_action_copy_run_forward, asp_action_copy_run_backward, asp_action_copy_run_forward]
  have hx₁ : bxor (e x) (bxor y (e x)) = y := by
    rw [← bxor_assoc, bxor_comm (e x) y, bxor_assoc, bxor_self, bxor_zero]
  rw [hx₁, bxor_comm y (e x), bxor_bxor_cancel,
    applyGate_permMatrix_ket (asp_action_xor_involutive e), hinverse,
    applyGate_permMatrix_ket asp_action_sign_involutive]
  rfl

/-- The source power compiler agrees on basis data with (V_j^m)
on the actual orbit. Each such use is the two-query word above. -/
theorem asp_action_power_word_on_orbit {k n r : ℕ} {I : Type} [AddAction (AspLattice k) I]
    (e : I ↪ Reg n) (a : I) (j : Fin k) (m : Fin (r+1)) (q : AspSourceQuotient k a) :
    Run (permMatrix (aspActionXor e)) (aspActionPowerWord k n r)
      (Ket ((j,m),false,aspSourceOrbitEncoding k n e a q,ZeroStr n)) =
        Ket ((j,m),false,aspSourceOrbitEncoding k n e a ((aspSourceCoordinatePerm k a j ^ m.val) q),
          ZeroStr n) := by
  rw [asp_source_coordinate_power_encode]
  exact asp_action_power_word_on_ket e j m
    (((AddAction.orbitEquivQuotientStabilizer (AspLattice k) a).symm q : AspSourceOrbit k a) : I)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
