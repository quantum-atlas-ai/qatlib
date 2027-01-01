/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SingleQudit14.MainResults.ForwardOracle
public import Qatlib.Papers.SingleQudit14.MainResults.MainResult
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.QuditTeleportationProtocol
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# A normalized one-query orientation circuit

The word in Figure 1 of Gedik et al. (arXiv:1403.5861v3) acts on a single
register. Its oracle maps each basis state forward, so its action on a
column of amplitudes is pullback by the inverse permutation. The sign of
the translation phase depends on this convention.

The labels `1` and `-1` in `ZMod d` correspond to positions `2` and `d`
in Equation (7). The output distinguishes translations from reflections
on the promised family. In dimension three this also gives ordinary
permutation parity.
-/

set_option autoImplicit false

namespace Qatlib.Papers.SingleQudit14.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QuditTeleport.TeleportCore
open scoped Matrix

variable {d : ℕ} [NeZero d]

/-- The normalized Fourier transform, one forward oracle call, then the inverse transform. -/
noncomputable def orientationCircuit (d : ℕ) [NeZero d] : Circuit (ZMod d) :=
  [.gate zmodQFTGate, .query, .gate zmodQFTGateᴴ]

/-- The word has three operations, two fixed unitary gates and exactly one query. -/
theorem orientation_circuit_cost (d : ℕ) [NeZero d] :
    IsUnitaryCircuit (orientationCircuit d) ∧ QueryCount (orientationCircuit d) = 1 ∧
      GateCount (orientationCircuit d) = 2 ∧ Size (orientationCircuit d) = 3 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  have h := zmodQFTGate_unitary (NeZero.pos d)
  rw [orientationCircuit, isUnitaryCircuit_gate, isUnitaryCircuit_query,
    isUnitaryCircuit_gate]
  exact ⟨h, conjTranspose_mem_unitaryGroup h, isUnitaryCircuit_nil⟩

/-- The matrix used by the query really maps `|x⟩` to `|f(x)⟩`. -/
theorem forward_basis_action (f : Equiv.Perm (ZMod d)) (x : ZMod d) :
    ApplyGate (permMatrix f) (Ket x) = Ket (f x) := by
  have he (a : ZMod d) : basisVec a = Ket a := by
    funext b
    simp [basisVec, Ket, Pi.single_apply]
  rw [← he, ← he, ← forward_oracle_basis]
  exact funext (qudit_perm_apply f _)

/-- The actual normalized state at the input to the oracle. -/
theorem orientation_preparation (k : ZMod d) :
    ApplyGate zmodQFTGate (Ket k) = (Real.sqrt (d : ℝ) : ℂ)⁻¹ • qftVec k := by
  funext x
  rw [applyGate_eq_mulVec_ket, zmodQFTGate_apply]
  rfl

/-- On any permutation, even outside the promise, the forward query is unitary
and the three-operation word produces a normalized state. -/
theorem orientation_normalized (f : Equiv.Perm (ZMod d)) (k : ZMod d) :
    permMatrix f ∈ Matrix.unitaryGroup (ZMod d) ℂ ∧
      Normalized (Run (permMatrix f) (orientationCircuit d) (Ket k)) := by
  have h := qudit_equiv_perm_unitary f
  exact ⟨h, (orientation_circuit_cost d).1.normalized_run h (normalized_ket k)⟩

private theorem run_column (f : Equiv.Perm (ZMod d)) (k j : ZMod d) (u : ℂ)
    (h : applyPerm f.symm (qftVec k) = u • qftVec j) :
    Run (permMatrix f) (orientationCircuit d) (Ket k) = u • Ket j := by
  have hlin (A : Matrix (ZMod d) (ZMod d) ℂ) (c : ℂ) (v : QState (ZMod d)) :
      ApplyGate A (c • v) = c • ApplyGate A v := Matrix.mulVec_smul A c v
  have hor : ApplyGate (permMatrix f) (qftVec k) = u • qftVec j :=
    (funext (qudit_perm_apply f _)).trans h
  change ApplyGate zmodQFTGateᴴ (ApplyGate (permMatrix f) (ApplyGate zmodQFTGate (Ket k))) = _
  rw [orientation_preparation, hlin (permMatrix f), hor, smul_comm _ u,
    ← orientation_preparation, hlin, applyGate_zmodQFTGate_conjTranspose,
    applyGate_zmodQFTGate, zmodQFTInv_zmodQFT]

/-- A translation preserves the input pointer and contributes the inverse character. -/
theorem run_rotation (s k : ZMod d) :
    Run (permMatrix (rotPerm s)) (orientationCircuit d) (Ket k) =
      ZMod.stdAddChar (-s * k) • Ket k := by
  apply run_column
  have he : (rotPerm s).symm = rotPerm (-s) := by
    ext x
    exact sub_eq_add_neg x s
  rw [he, applyPerm_rot]

/-- A reflection negates the input pointer and contributes the center character. -/
theorem run_reflection (c k : ZMod d) :
    Run (permMatrix (reflPerm c)) (orientationCircuit d) (Ket k) =
      ZMod.stdAddChar (c * k) • Ket (-k) := by
  apply run_column
  exact applyPerm_refl c k

private theorem born_phase_ket (t k i : ZMod d) :
    BornProb (ZMod.stdAddChar t • Ket k) i = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst i
    simp [BornProb, Ket]
  · simp [BornProb, Ket, h]

/-- The complete Born distribution for both families and any starting Fourier label. -/
theorem orientation_readout (f : Equiv.Perm (ZMod d)) (k i : ZMod d) :
    (IsPositiveCyclic f →
      BornProb (Run (permMatrix f) (orientationCircuit d) (Ket k)) i =
        if i = k then 1 else 0) ∧
    (IsNegativeCyclic f →
      BornProb (Run (permMatrix f) (orientationCircuit d) (Ket k)) i =
        if i = -k then 1 else 0) := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [run_rotation, born_phase_ket]
  · rintro ⟨c, rfl⟩
    rw [run_reflection, born_phase_ket]

/-- With the promised orientation and at least three levels, measuring label one
decides the orientation without error. No second register is used. -/
theorem orientation_one_query (hd : 3 ≤ d) (f : Equiv.Perm (ZMod d))
    (hf : IsPositiveCyclic f ∨ IsNegativeCyclic f) :
    QueryCount (orientationCircuit d) = 1 ∧
      Normalized (Run (permMatrix f) (orientationCircuit d) (Ket 1)) ∧
      (IsPositiveCyclic f →
        BornProb (Run (permMatrix f) (orientationCircuit d) (Ket 1)) 1 = 1) ∧
      (IsNegativeCyclic f →
        BornProb (Run (permMatrix f) (orientationCircuit d) (Ket 1)) (-1) = 1) ∧
      (BornProb (Run (permMatrix f) (orientationCircuit d) (Ket 1)) 1 = 1 ↔
        IsPositiveCyclic f) := by
  have hp (h : IsPositiveCyclic f) := (orientation_readout f 1 1).1 h
  have hn (h : IsNegativeCyclic f) := (orientation_readout f 1 (-1)).2 h
  refine ⟨(orientation_circuit_cost d).2.1, (orientation_normalized f 1).2,
    fun h => by simpa using hp h, fun h => by simpa using hn h, ?_,
    fun h => by simpa using hp h⟩
  intro hb
  rcases hf with h | h
  · exact h
  · rw [(orientation_readout f 1 1).2 h, ite_eq_right (one_ne_neg_one hd)] at hb
    exact (zero_ne_one hb).elim

end Qatlib.Papers.SingleQudit14.MainResults
