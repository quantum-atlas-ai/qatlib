/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicPreparedOperation

@[expose] public section

/-!
# Full-register preparation in the cyclic Fourier construction

[Kitaev1995], Section 5, Equations (24)–(25). The two reversible
binary copies and the reversed-register preparation are kept as
an actual word on the two binary registers. The initialized
output is zero outside the cyclic data and label addresses.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Matrices for the actual prefix rotations and pairwise phase instructions of Tq. -/
def cyclicPreparationGates (q n : ℕ) [NeZero q] :
    List (Matrix (PrefixIndex n × PrefixIndex n) (PrefixIndex n × PrefixIndex n) ℂ) :=
  ((prefixPrepareWord n q).map (fun g =>
    TensorGate (1 : Matrix (PrefixIndex n) (PrefixIndex n) ℂ) (prefixGateMatrix g))) ++
  ((cyclicPhaseWord n).map (cyclicPairPhase q))

/-- The matrices are exactly the gates of the previously verified preparation circuit. -/
theorem cyclic_preparation_gates_eq (q n : ℕ) [NeZero q] :
    (cyclicPreparationGates q n).map Step.gate = cyclicPreparationCircuit q n := by
  simp only [cyclicPreparationGates,cyclicPreparationCircuit,List.map_append,List.map_map,Function.comp_def]

/-- The source copies followed by Tq with the register addresses exchanged. -/
def cyclicPreparedGates (q n : ℕ) [NeZero q] :
    List (Matrix (PrefixIndex n × PrefixIndex n) (PrefixIndex n × PrefixIndex n) ℂ) :=
  permMatrix (cyclicBinaryCopyXY n) :: permMatrix (cyclicBinaryCopyYX n) ::
    (cyclicPreparationGates q n).map (relabelGate (Equiv.prodComm (PrefixIndex n) (PrefixIndex n)))

/-- Relabeling each matrix and the whole input register commutes with word execution. -/
theorem cyclic_run_relabel_gates {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (gs : List (Matrix I I ℂ)) (x : QState I) :
    Run 1 ((gs.map (relabelGate e)).map Step.gate) (relabelState e x) =
      relabelState e (Run 1 (gs.map Step.gate) x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,run_gate,applyGate_relabelGate,ih]

/-- The unprojected preparation gives precisely the padded Fourier
column and its matching label, including every invalid binary index. -/
theorem cyclic_prepared_gates_on_ket {q n : ℕ} [NeZero q] (hq : q ≤ 2^n) (a : ZMod q) :
    Run 1 ((cyclicPreparedGates q n).map Step.gate)
      (Ket (cyclicAddress hq a, (0 : PrefixIndex n))) =
    cyclicExtendPair q n (TensorState
      (fun j => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv j a) (Ket a)) := by
  let e := Equiv.prodComm (PrefixIndex n) (PrefixIndex n)
  let v := orbitFourierVec (ZMod q) ((AddChar.zmodAddEquiv (n := q)).toEquiv a)
  have hcopy : ApplyGate (permMatrix (cyclicBinaryCopyYX n))
      (ApplyGate (permMatrix (cyclicBinaryCopyXY n))
        (Ket (cyclicAddress hq a,(0 : PrefixIndex n)))) = Ket ((0 : PrefixIndex n),cyclicAddress hq a) := by
    change _ *ᵥ (_ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec]
    exact cyclic_binary_copy_pair_on_ket n _
  have hswap : Ket ((0 : PrefixIndex n),cyclicAddress hq a) =
      relabelState e (Ket (cyclicAddress hq a,(0 : PrefixIndex n))) := by
    funext p
    change (if p = (0,cyclicAddress hq a) then (1 : ℂ) else 0) =
      if p.swap = (cyclicAddress hq a,0) then 1 else 0
    have hp : p.swap = (cyclicAddress hq a,0) ↔ p = (0,cyclicAddress hq a) := by
      constructor <;> intro he <;> exact congrArg Prod.swap he
    simp only [hp]
  simp only [cyclicPreparedGates,List.map_cons,run_gate,hcopy,hswap]
  rw [cyclic_run_relabel_gates e,cyclic_preparation_gates_eq,cyclic_preparation_circuit_run,
    ← tensorState_ket_ket,cyclic_prepare_matches_tqMat hq a,tqMat_mulVec_ket]
  change relabelState e (cyclicExtendPair q n (TensorState (Ket a) v)) =
    cyclicExtendPair q n (TensorState v (Ket a))
  funext p
  change (if p.2.val < q ∧ p.1.val < q then
      (TensorState (Ket a) v) (p.2.val,p.1.val) else 0) =
    if p.1.val < q ∧ p.2.val < q then (TensorState v (Ket a)) (p.1.val,p.2.val) else 0
  simp [TensorState,and_comm,mul_comm]

/-- The source gate list has two binary copies and the stated
quadratic list of addressed preparation instructions. -/
theorem cyclic_prepared_gates_bound (q n : ℕ) [NeZero q] :
    2*(cyclicPreparedGates q n).length ≤ 4+n*(n+1)+2*(n*n) := by
  have h := cyclic_prepare_word_bound q n
  simp only [cyclicPreparedGates,cyclicPreparationGates,List.length_cons,List.length_append,
    List.length_map,cyclic_phase_word_length] at ⊢
  rw [cyclic_phase_word_length] at h
  omega

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
