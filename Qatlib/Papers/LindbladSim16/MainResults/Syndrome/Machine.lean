/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Flow
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Named

@[expose] public section

/-!
# Loading the grouped law on ordinary quantum registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Syndrome

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
open Qatlib.Papers.LindbladSim16.MainResults.Syndrome

variable {R S : Type} {p : ℕ}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- Store each Pauli mask by its individual Boolean signs. -/
def register (R : Type) [Fintype R] : SignCube R ↪ Reg (Fintype.card R) :=
  (Law.order R Bool).toEmbedding

/-- Each prefix gets one parity bit. Every group, parity and count
digit gets one small mask register. -/
def code (I J R : Type) [Fintype I] [Fintype J] [Fintype R] (d : ℕ) :=
  pair (Law.array I Native.digit) (Law.array (Slot J d) (register R))

def prep (m b a : ℕ) := m*Native.denseCost 1+b*Native.denseCost a

theorem loaded (μ : Law Bool) (ν : J × Bool → Law (SignCube R))
    (d : ℕ) (hr : 0 < Fintype.card R) :
    ∃ z, (draw μ ν d).Prepared (code I J R d) z
      (prep (Fintype.card I) (Fintype.card (Slot J d)) (Fintype.card R)) := by
  have h₁ := Law.prepare_array (μ:=fun _ : I => μ)
    (fun _ => μ.load Native.digit false (by decide))
  have h₂ := Law.prepare_array (μ:=fun r : Slot J d => power (ν r.1) (2^r.2.val))
    (fun _ => Law.load _ (register R) (fun _ => false) hr)
  exact ⟨_,h₁.pair h₂⟩

variable [Fintype W]

omit [DecidableEq I] [DecidableEq J] [DecidableEq R] in
theorem front_bit (e : Fin (dim W) ↪ Reg n) (a : I) :
    (fun x : Record I J R d × Fin (dim W) => x.1.1 a) ∈
      source (pair (code I J R d) e) := by
  have h := ((Proposal.Reads.first (code I J R d) e).trans
    (Proposal.Reads.first (Law.array I Native.digit) (Law.array (Slot J d) (register R)))).trans (Law.array_read I Native.digit a)
  exact Boolean.direct h ⟨0,rfl⟩

omit [DecidableEq I] [DecidableEq J] [DecidableEq R] in
theorem back_bit (e : Fin (dim W) ↪ Reg n) (j : Slot J d) (r : R) :
    (fun x : Record I J R d × Fin (dim W) => x.1.2 j r) ∈
      source (pair (code I J R d) e) := by
  have h := ((Proposal.Reads.first (code I J R d) e).trans
    (Proposal.Reads.second (Law.array I Native.digit) (Law.array (Slot J d) (register R)))).trans (Law.array_read (Slot J d) (register R) j)
  refine Boolean.direct h ⟨Fintype.equivFin R r,funext fun x => ?_⟩
  change register R (x.1.2 j) (Fintype.equivFin R r) = _
  simp [register,Law.order]

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
