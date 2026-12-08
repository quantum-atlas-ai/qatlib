/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicPreparationPlacement

@[expose] public section

/-!
# The Fourier preparation in the native reader register

[Kitaev1995], Section 5, Equation (25). Each of the actual source
preparation instructions is placed on the shared X and Y wires.
For every initialized basis state, the output is precisely the
physical matching-label Fourier state used by the inverse reader.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The coherent isometric inclusion with a fixed spectator ket. -/
private def cyclicPrepPlaceState {I J S : Type} [DecidableEq S]
    (e : I × S ≃ J) (z : S) : QState I →ₗ[ℂ] QState J where
  toFun v := relabelState e (TensorState v (Ket z))
  map_add' v w := by
    funext j
    simp only [relabelState,Function.comp_apply,TensorState,Pi.add_apply,add_mul]
  map_smul' t v := by
    funext j
    simp only [relabelState,Function.comp_apply,TensorState,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,mul_assoc]

/-- Each basis ket is sent to the corresponding physical basis ket. -/
private theorem cyclic_prep_place_ket {I J S : Type} [DecidableEq I] [DecidableEq J] [DecidableEq S]
    (e : I × S ≃ J) (z : S) (i : I) :
    cyclicPrepPlaceState e z (Ket i) = Ket (e (i,z)) := by
  change relabelState e (TensorState (Ket i) (Ket z)) = _
  rw [tensorState_ket_ket]
  funext j
  have h : e.symm j = (i,z) ↔ j = e (i,z) := Equiv.symm_apply_eq e
  simp [relabelState,Qatlib.Foundations.PureStateMath.Ket,h]

/-- Place every instruction on X and Y, leaving all other wires as spectators. -/
def cyclicPlacedPrepWord {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hnw : n ≤ w) : Circuit (Reg N) :=
  let e := cyclicPrepPlaceEquiv L hnw
  (cyclicPreparedGates q n).map (fun g => Step.gate (relabelGate e (TensorGate g 1)))

/-- The lifted word has the effect of the source word on the selected wires. -/
private theorem cyclic_run_placed_gates {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J] [DecidableEq S]
    (e : I × S ≃ J) (z : S) (gs : List (Matrix I I ℂ)) (v : QState I) :
    Run 1 (gs.map (fun g => Step.gate (relabelGate e (TensorGate g 1))))
      (cyclicPrepPlaceState e z v) = cyclicPrepPlaceState e z (Run 1 (gs.map Step.gate) v) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,run_gate]
    have h : ApplyGate (relabelGate e (TensorGate g 1)) (cyclicPrepPlaceState e z v) =
        cyclicPrepPlaceState e z (ApplyGate g v) := by
      change ApplyGate (relabelGate e (TensorGate g 1))
        (relabelState e (TensorState v (Ket z))) = relabelState e (TensorState (ApplyGate g v) (Ket z))
      rw [applyGate_relabelGate,applyGate_tensorGate,applyGate_one]
    rw [h,ih]

/-- Padding the source state agrees with summing its supported basis kets. -/
private theorem cyclic_extend_label_sum {q n : ℕ} [NeZero q] (hq : q ≤ 2^n)
    (v : QState (ZMod q)) (a : ZMod q) :
    cyclicExtendPair q n (TensorState v (Ket a)) =
      ∑ i, v i • Ket (cyclicAddress hq i,cyclicAddress hq a) := by
  let P : QState (ZMod q) →ₗ[ℂ] QState (PrefixIndex n × PrefixIndex n) :=
    { toFun := fun u => cyclicExtendPair q n (TensorState u (Ket a))
      map_add' := by
        intro u w
        funext j
        by_cases h : j.1.val < q ∧ j.2.val < q
        · simp [cyclicExtendPair,TensorState,h,add_mul]
        · simp [cyclicExtendPair,h]
      map_smul' := by
        intro t u
        funext j
        by_cases h : j.1.val < q ∧ j.2.val < q
        · simp [cyclicExtendPair,TensorState,h,smul_eq_mul,mul_assoc]
        · simp [cyclicExtendPair,h] }
  have hmap (i : ZMod q) : P (Ket i) = Ket (cyclicAddress hq i,cyclicAddress hq a) := by
    change cyclicExtendPair q n (TensorState (Ket i) (Ket a)) = _
    rw [tensorState_ket_ket,cyclic_extend_pair_ket hq]
  change P v = _
  calc
    _ = P (∑ i, v i • Ket i) := congrArg P (state_ket_expansion v)
    _ = _ := by simp only [map_sum,map_smul,hmap]

/-- Executing the full placed preparation rotates the data and
retains its matching label, on exactly the original physical
input and ideal output of the native Qq. -/
theorem cyclic_placed_prep_on_ket {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hnw : n ≤ w) (hq : q ≤ 2^n) (a : ZMod q) :
    Run 1 (cyclicPlacedPrepWord L hnw) (cyclicNativeInitial L (Ket a) 0) =
      cyclicNativeInitial L
        (fun j => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv j a) a := by
  let e := cyclicPrepPlaceEquiv L hnw
  let zero : CyclicSpectators (cyclicPrepWires L hnw) → Bool := fun _ => false
  let V := fun j => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv j a
  have hz : cyclicAddress hq (0 : ZMod q) = (0 : PrefixIndex n) :=
    Fin.ext (ZMod.val_zero)
  have hin : cyclicNativeInitial L (Ket a) 0 =
      cyclicPrepPlaceState e zero (Ket (cyclicAddress hq a,(0 : PrefixIndex n))) := by
    rw [cyclic_native_initial_basis,cyclic_prep_place_ket,← hz,cyclic_prep_place_basis L hnw hq]
    simp [Qatlib.Foundations.PureStateMath.Ket]
  have hout : cyclicPrepPlaceState e zero (cyclicExtendPair q n (TensorState V (Ket a))) =
      cyclicNativeInitial L V a := by
    rw [cyclic_extend_label_sum hq,cyclic_native_initial_basis]
    simp only [map_sum,map_smul,cyclic_prep_place_ket]
    apply Finset.sum_congr rfl
    intro i _
    rw [show e ((cyclicAddress hq i,cyclicAddress hq a),zero) = _ from cyclic_prep_place_basis L hnw hq i a]
  rw [hin, cyclicPlacedPrepWord,
    cyclic_run_placed_gates e zero,cyclic_prepared_gates_on_ket hq a]
  exact hout

/-- The placed source preparation has zero oracle calls and the exact
addressed instruction count. The two register-wide copy instructions
and each multi-controlled rotation are still recorded as source
instructions at this interface. -/
theorem cyclic_placed_prep_resources {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hnw : n ≤ w) :
    QueryCount (cyclicPlacedPrepWord L hnw) = 0 ∧
    GateCount (cyclicPlacedPrepWord L hnw) = (cyclicPreparedGates q n).length := by
  unfold cyclicPlacedPrepWord
  generalize cyclicPreparedGates q n = gs
  induction gs with
  | nil => simp
  | cons g gs ih => simp [ih.1,ih.2]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
