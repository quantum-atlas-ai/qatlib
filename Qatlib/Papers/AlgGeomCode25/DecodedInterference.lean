/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.CharacterQFT
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

/-!
# Syndrome decoding in a Fourier preparation circuit

[AlgGeomCode25], Section 3.2. The error register starts in a superposition of
fixed-weight shells. An entrywise phase, a reversible syndrome write, and a
decoder-controlled erasure transfer the amplitudes to the syndrome register.
The Fourier transform then acts on that register. The decoder is supplied with
its bounded-distance correctness rule as used in Section 3.3.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AlgGeomCode25.DecodedInterference

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.QuditTeleport.TeleportCore

/-- Error and syndrome vectors use their own numbers of field coordinates. -/
abbrev FReg (p n : ℕ) := Fin n → ZMod p

/-- The Hamming weight is the number of nonzero field symbols. -/
def weight {p n : ℕ} (e : FReg p n) : ℕ :=
  (Finset.univ.filter (fun i => e i ≠ 0)).card

/-- A shell is the finite set of error patterns of the indicated weight. -/
def shell {p n : ℕ} [NeZero p] (j : ℕ) : Finset (FReg p n) :=
  Finset.univ.filter (fun e => weight e = j)

/-- One normalized Dicke shell, interpreted as the zero state when it is empty. -/
def dicke {p n : ℕ} [NeZero p] (j : ℕ) : QState (FReg p n) :=
  fun e => if weight e = j then (Real.sqrt (shell (p := p) (n := n) j).card : ℂ)⁻¹ else 0

/-- The amplitudes of the supplied shell superposition. -/
def profile {p n : ℕ} [NeZero p] (ℓ : ℕ) (a : Fin (ℓ + 1) → ℂ) : QState (FReg p n) :=
  fun e => ∑ j, a j * dicke j.val e

/-- A shell superposition carries no amplitude on words outside the decoder radius. -/
theorem profile_supported {p n : ℕ} [NeZero p] (ℓ : ℕ) (a : Fin (ℓ + 1) → ℂ)
    (e : FReg p n) (h : ℓ < weight e) : profile ℓ a e = 0 := by
  unfold profile
  apply Finset.sum_eq_zero
  intro j _
  have hn : weight e ≠ j.val := by
    have hj := j.isLt
    omega
  simp [dicke, hn]

/-- The source syndrome map is matrix-vector multiplication by the transpose check matrix. -/
def syndrome {p n k : ℕ} (B : Matrix (Fin n) (Fin k) (ZMod p))
    (e : FReg p n) : FReg p k :=
  Bᵀ *ᵥ e

/-- The constraint phases act diagonally as the product of the local phases. -/
def phaseGate {p n : ℕ} [NeZero p] (phase : Fin n → ZMod p → ℂ) :
    Matrix (FReg p n) (FReg p n) ℂ :=
  Matrix.diagonal (fun e => ∏ i, phase i (e i))

/-- Normalized local constraint phases make the collective phase gate unitary. -/
theorem phase_gate_unitary {p n : ℕ} [NeZero p] (phase : Fin n → ZMod p → ℂ)
    (h : ∀ i x, ‖phase i x‖ = 1) :
    phaseGate phase ∈ Matrix.unitaryGroup (FReg p n) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro e
  simp [norm_prod, h]

/-- Step 3 computes the syndrome without erasing the error register. Step 4 subtracts
the decoded error, with the syndrome register as its control. -/
def transfer {p n k : ℕ} [NeZero p] (B : Matrix (Fin n) (Fin k) (ZMod p))
    (decode : FReg p k → FReg p n) (ψ : QState (FReg p n)) :
    QState (FReg p n × FReg p k) :=
  ApplyGate (relabelGate (Equiv.prodComm (FReg p k) (FReg p n)) (AddOracle (-decode)))
    (ApplyGate (AddOracle (syndrome B)) (TensorState ψ (Ket 0)))

/-- In the decodable radius, the reversible compute-and-erase leaves a clean error register.
The remaining amplitude at a syndrome is the original amplitude of its decoded word. -/
theorem transfer_cleans {p n k : ℕ} [NeZero p] (B : Matrix (Fin n) (Fin k) (ZMod p))
    (decode : FReg p k → FReg p n) (ψ : QState (FReg p n)) (ℓ : ℕ)
    (hsupp : ∀ e, ℓ < weight e → ψ e = 0)
    (hdec : ∀ e, weight e ≤ ℓ → decode (syndrome B e) = e) :
    transfer B decode ψ = TensorState (Ket 0) (fun s =>
      if syndrome B (decode s) = s then ψ (decode s) else 0) := by
  ext ⟨e, s⟩
  unfold transfer
  have hswap (χ : QState (FReg p n × FReg p k)) :
      ApplyGate (relabelGate (Equiv.prodComm (FReg p k) (FReg p n)) (AddOracle (-decode)))
        χ (e, s) = ApplyGate (AddOracle (-decode)) (fun z => χ z.swap) (s, e) := by
    change (relabelGate (Equiv.prodComm (FReg p k) (FReg p n)) (AddOracle (-decode)) *ᵥ χ)
      (e, s) = (AddOracle (-decode) *ᵥ fun z => χ z.swap) (s, e)
    simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mulVec_apply_eq_sum, Equiv.prodComm_symm, Equiv.prodComm_apply]
    exact (Equiv.sum_comp (Equiv.prodComm (FReg p n) (FReg p k))
      (fun j => AddOracle (-decode) (s, e) j * χ j.swap))
  rw [hswap, applyGate_addOracle]
  change ApplyGate (AddOracle (syndrome B)) (TensorState ψ (Ket 0)) (e - (-decode) s, s) = _
  rw [applyGate_addOracle, tensorState_apply, tensorState_apply]
  simp only [Pi.neg_apply, sub_neg_eq_add, Ket, sub_eq_zero]
  by_cases he : e = 0
  · subst e
    by_cases hs : s = syndrome B (decode s)
    · rw [zero_add, ite_eq_left hs, ite_eq_left hs.symm, ite_eq_left rfl, mul_one, one_mul]
    · rw [zero_add, ite_eq_right hs, ite_eq_right (Ne.symm hs), mul_zero, mul_zero]
  · rw [ite_eq_right he, zero_mul]
    by_cases hsy : s = syndrome B (e + decode s)
    · have hw : ℓ < weight (e + decode s) := by
        by_contra! h
        have hd := hdec (e + decode s) h
        rw [← hsy] at hd
        have hsum : e + decode s = 0 + decode s := hd.symm.trans (zero_add _).symm
        exact he (add_right_cancel hsum)
      rw [ite_eq_left hsy, hsupp _ hw, zero_mul]
    · rw [ite_eq_right hsy, mul_zero]

/-- Steps 2–5 on the actual shell state give the same clean error register and the Fourier
transform of the decoded, phased syndrome amplitudes. -/
theorem dqi_readout {p n k : ℕ} [NeZero p] (B : Matrix (Fin n) (Fin k) (ZMod p))
    (decode : FReg p k → FReg p n) (ℓ : ℕ) (a : Fin (ℓ + 1) → ℂ)
    (phase : Fin n → ZMod p → ℂ)
    (hdec : ∀ e, weight e ≤ ℓ → decode (syndrome B e) = e) :
    ApplyGate (TensorGate (1 : Matrix (FReg p n) (FReg p n) ℂ) (characterQFTGate (N := p) k))
      (transfer B decode (ApplyGate (phaseGate phase) (profile ℓ a))) =
      TensorState (Ket 0) (characterQFT fun s =>
        if syndrome B (decode s) = s then
          (∏ i, phase i (decode s i)) * profile ℓ a (decode s)
        else 0) := by
  unfold phaseGate
  rw [applyGate_diagonal, transfer_cleans B decode _ ℓ _ hdec, applyGate_tensorGate,
    applyGate_one, characterQFT_eq_mulVec]
  · rfl
  · intro e h
    rw [profile_supported ℓ a e h, mul_zero]

end Qatlib.Papers.AlgGeomCode25.DecodedInterference
