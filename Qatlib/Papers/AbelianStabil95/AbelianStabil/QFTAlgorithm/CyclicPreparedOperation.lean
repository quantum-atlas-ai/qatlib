/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicFourierAssembly
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.ReversibleModel.ReversibleOperationDefs
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# The preparatory gate sequence of the cyclic Fourier transform

[Kitaev1995], Section 5, Equations (24)–(25). The source binary
copy instructions move the input label to the second register.
The addressed Fourier preparation then acts on the reversed
register layout. Both registers are restricted to their valid
cyclic addresses for the coherent inverse readout.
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
open Qatlib.Papers.AbelianStabil95.AbelianStabil.ReversibleModel

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A binary copy instruction in the computational basis of two physical registers. -/
def cyclicBinaryCopyXY (n : ℕ) (p : PrefixIndex n × PrefixIndex n) :
    PrefixIndex n × PrefixIndex n :=
  let e := (bitVecEquiv n).prodCongr (bitVecEquiv n)
  e (copyXY (e.symm p))

/-- The reverse-direction binary copy instruction. -/
def cyclicBinaryCopyYX (n : ℕ) (p : PrefixIndex n × PrefixIndex n) :
    PrefixIndex n × PrefixIndex n :=
  let e := (bitVecEquiv n).prodCongr (bitVecEquiv n)
  e (copyYX (e.symm p))

/-- The first binary copy is its own inverse. -/
private theorem cyclic_binary_copy_xy_involutive (n : ℕ) :
    Function.Involutive (cyclicBinaryCopyXY n) := by
  intro p
  let e := (bitVecEquiv n).prodCongr (bitVecEquiv n)
  change e (copyXY (e.symm (e (copyXY (e.symm p))))) = p
  rw [Equiv.symm_apply_apply, copyXY_involutive, Equiv.apply_symm_apply]

/-- The opposite binary copy is its own inverse. -/
private theorem cyclic_binary_copy_yx_involutive (n : ℕ) :
    Function.Involutive (cyclicBinaryCopyYX n) := by
  intro p
  let e := (bitVecEquiv n).prodCongr (bitVecEquiv n)
  change e (copyYX (e.symm (e (copyYX (e.symm p))))) = p
  rw [Equiv.symm_apply_apply, copyYX_involutive, Equiv.apply_symm_apply]

/-- The two source copies move a label to the second register
and clear the first register when the second starts at zero. -/
theorem cyclic_binary_copy_pair_on_ket (n : ℕ) (a : PrefixIndex n) :
    (permMatrix (cyclicBinaryCopyYX n) * permMatrix (cyclicBinaryCopyXY n)) *ᵥ
      Ket (a, (0 : PrefixIndex n)) = Ket ((0 : PrefixIndex n), a) := by
  rw [← Matrix.mulVec_mulVec]
  change ApplyGate (permMatrix (cyclicBinaryCopyYX n))
    (ApplyGate (permMatrix (cyclicBinaryCopyXY n)) (Ket (a, (0 : PrefixIndex n)))) = _
  rw [applyGate_permMatrix_ket (cyclic_binary_copy_xy_involutive n),
    applyGate_permMatrix_ket (cyclic_binary_copy_yx_involutive n)]
  congr 1
  simp [cyclicBinaryCopyYX, cyclicBinaryCopyXY, copyXY, copyYX, bitVecEquiv_symm_zero,
    bxor_zero_left, bxor_self, bitVecEquiv_zeroStr]

/-- The physical preparation word with its actual addressed rotations and phase gates. -/
def cyclicPreparationCircuit (q n : ℕ) [NeZero q] : Circuit (PrefixIndex n × PrefixIndex n) :=
  (prefixPrepareWord n q).map (fun g =>
    Step.gate (TensorGate (1 : Matrix (PrefixIndex n) (PrefixIndex n) ℂ) (prefixGateMatrix g))) ++
  (cyclicPhaseWord n).map (fun ij => Step.gate (cyclicPairPhase q ij))

/-- The explicit preparation word denotes the previously verified gate execution. -/
theorem cyclic_preparation_circuit_run (q n : ℕ) [NeZero q]
    (v : QState (PrefixIndex n × PrefixIndex n)) :
    Run 1 (cyclicPreparationCircuit q n) v = cyclicPrepareRun q n v := by
  let P := PrefixIndex n × PrefixIndex n
  have hrot (gs : List (PrefixGate n)) (u : QState P) :
      Run 1 (gs.map (fun g => Step.gate (TensorGate
        (1 : Matrix (PrefixIndex n) (PrefixIndex n) ℂ) (prefixGateMatrix g)))) u =
      prefixSecondRun gs u := by
    induction gs generalizing u with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, Run, prefixSecondRun, ApplyGate, ih]
  have hphase (gs : List (Fin n × Fin n)) (u : QState P) :
      Run 1 (gs.map (fun ij => Step.gate (cyclicPairPhase q ij))) u = cyclicPhaseRun q gs u := by
    induction gs generalizing u with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons, Run, cyclicPhaseRun, ApplyGate, ih]
  rw [cyclicPreparationCircuit, run_append, hphase, hrot]
  rfl

/-- Zero padding of a valid two-register basis ket yields its
basis ket in the physical binary registers. -/
theorem cyclic_extend_pair_ket {q n : ℕ} [NeZero q] (h : q ≤ 2^n) (a b : ZMod q) :
    cyclicExtendPair q n (Ket (a,b)) = Ket (cyclicAddress h a, cyclicAddress h b) := by
  funext xy
  obtain ⟨x,y⟩ := xy
  by_cases hx : x.val < q
  · by_cases hy : y.val < q
    · simp [cyclicExtendPair, hx, hy, Qatlib.Foundations.PureStateMath.Ket,
        cyclic_address_eq_iff h x a hx, cyclic_address_eq_iff h y b hy]
    · have hn : y ≠ cyclicAddress h b := fun he => hy (by rw [he]; exact b.val_lt)
      simp [cyclicExtendPair, hy, hn, Qatlib.Foundations.PureStateMath.Ket]
  · have hn : x ≠ cyclicAddress h a := fun he => hx (by rw [he]; exact a.val_lt)
    simp [cyclicExtendPair, hx, hn, Qatlib.Foundations.PureStateMath.Ket]

/-- The cyclic input with a clean label register is padded into
the physical register by this linear data embedding. -/
def cyclicPaddedInput (q n : ℕ) [NeZero q] :
    QState (ZMod q) →ₗ[ℂ] QState (PrefixIndex n × PrefixIndex n) where
  toFun v := cyclicExtendPair q n (TensorState v (Ket (0 : ZMod q)))
  map_add' v w := by
    funext p
    simp only [cyclicExtendPair, TensorState, Pi.add_apply, add_mul]
    split_ifs <;> simp
  map_smul' z v := by
    funext p
    simp only [cyclicExtendPair, TensorState, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc]
    split_ifs <;> simp

/-- The physical, reversed-layout Fourier preparation, preceded
by the two source binary copy instructions. -/
def cyclicPreparedBinary (q n : ℕ) [NeZero q] :
    Matrix (PrefixIndex n × PrefixIndex n) (PrefixIndex n × PrefixIndex n) ℂ :=
  relabelGate (Equiv.prodComm (PrefixIndex n) (PrefixIndex n)) (Denote 1 (cyclicPreparationCircuit q n)) *
    (permMatrix (cyclicBinaryCopyYX n) * permMatrix (cyclicBinaryCopyXY n))

/-- Restrict the physical preparation to its supported cyclic labels. -/
def cyclicPreparedPair {q n : ℕ} [NeZero q] (h : q ≤ 2^n) :
    QState (ZMod q) →ₗ[ℂ] QState (ZMod q × ZMod q) :=
  (LinearMap.funLeft ℂ ℂ (fun p : ZMod q × ZMod q => (cyclicAddress h p.1,cyclicAddress h p.2))).comp
    ((cyclicPreparedBinary q n).mulVecLin.comp (cyclicPaddedInput q n))

/-- The physical first three steps of Equation (25) preserve the
complete Fourier state and retain the matching label for erasure. -/
theorem cyclic_prepared_pair_on_ket {q n : ℕ} [NeZero q] (h : q ≤ 2^n) (a : ZMod q) :
    cyclicPreparedPair h (Ket a) =
      TensorState (fun j => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv j a) (Ket a) := by
  let e := Equiv.prodComm (PrefixIndex n) (PrefixIndex n)
  let φ := orbitFourierVec (ZMod q) ((AddChar.zmodAddEquiv (n := q)).toEquiv a)
  have hpad : cyclicPaddedInput q n (Ket a) = Ket (cyclicAddress h a, (0 : PrefixIndex n)) := by
    change cyclicExtendPair q n (TensorState (Ket a) (Ket (0 : ZMod q))) = _
    rw [tensorState_ket_ket, cyclic_extend_pair_ket h]
    have hz : cyclicAddress h (0 : ZMod q) = (0 : PrefixIndex n) := by
      apply Fin.ext
      change (0 : ZMod q).val = 0
      exact ZMod.val_zero
    rw [hz]
  have hswap : Ket ((0 : PrefixIndex n),cyclicAddress h a) =
      relabelState e (Ket (cyclicAddress h a,(0 : PrefixIndex n))) := by
    funext p
    change (if p = (0,cyclicAddress h a) then (1 : ℂ) else 0) =
      if p.swap = (cyclicAddress h a,0) then 1 else 0
    have hp : p.swap = (cyclicAddress h a,0) ↔ p = (0,cyclicAddress h a) := by
      constructor <;> intro he <;> exact congrArg Prod.swap he
    simp only [hp]
  change cyclicRestrictPair h (cyclicPreparedBinary q n *ᵥ cyclicPaddedInput q n (Ket a)) = _
  unfold cyclicPreparedBinary
  rw [hpad, ← Matrix.mulVec_mulVec, cyclic_binary_copy_pair_on_ket, hswap]
  change cyclicRestrictPair h (ApplyGate (relabelGate e (Denote 1 (cyclicPreparationCircuit q n)))
    (relabelState e (Ket (cyclicAddress h a, (0 : PrefixIndex n))))) = _
  rw [applyGate_relabelGate, ← run_denote, cyclic_preparation_circuit_run, ← tensorState_ket_ket,
    cyclic_prepare_matches_tqMat h a, tqMat_mulVec_ket]
  have hrel : cyclicRestrictPair h (relabelState e
      (cyclicExtendPair q n (TensorState (Ket a) φ))) = TensorState φ (Ket a) := by
    funext p
    have hp := congrFun (cyclic_restrict_extend h (TensorState (Ket a) φ)) (p.2,p.1)
    change cyclicExtendPair q n (TensorState (Ket a) φ)
        (cyclicAddress h p.2,cyclicAddress h p.1) = Ket a p.2 * φ p.1 at hp
    change cyclicExtendPair q n (TensorState (Ket a) φ)
        (cyclicAddress h p.2,cyclicAddress h p.1) = φ p.1 * Ket a p.2
    rw [hp, mul_comm]
  exact hrel

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
