/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Cubes
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Program

@[expose] public section

/-!
# All active parities and the selected Pauli sign
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SignLogic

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

open Qatlib.Papers.LindbladSim16.MainResults.Wires
open Qatlib.Papers.LindbladSim16.MainResults.Boolean

variable {A B : Signals I} {x y : I → ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

variable [Fintype W] [DecidableEq W]

/-- Conditional application of every selected phase, sharing all
data parities across the entire list of Pauli strings. -/
theorem selected (s : Fin m → SignCube W) (S : Finset W)
    (hs : ∀ j, Supported S (s j)) (e : Reg m ↪ Reg b)
    (he : ∀ j, (fun x : Reg m × Fin (dim W) => x.1 j) ∈
      source (pair e (data W).toEmbedding)) :
    Computes (source (pair e (data W).toEmbedding)) (fun i => signs s i.1 i.2)
      (2^S.card-1+m*2) := by
  let d := fun x : Reg m × Fin (dim W) => (basis W).symm x.2
  let A := source (pair e (data W).toEmbedding)
  have hc : Constants A := constants _
  obtain ⟨B,hB,hp⟩ := characters hc d S (fun w _ => data_bits e w)
  let f := fun j (x : Reg m × Fin (dim W)) => applyBit (x.1 j) (phase (s j) x.2)
  have hf (j : Fin m) (_ : j ∈ Finset.univ) : Computes (A ∪ B) (f j) 1 := by
    obtain ⟨p,hp,he'⟩ := hp _ (hs j)
    have h₀ : Computes (A ∪ B) (fun i => phase (s j) i.2) 0 :=
      ⟨p,available (.inr hp),he'⟩
    exact h₀.conditional (.inl (he j))
  obtain ⟨p,hp,he⟩ := product (hc.mono Set.subset_union_left) Finset.univ f hf
  rw [Finset.card_univ,Fintype.card_fin] at hp
  exact ⟨p,hB.chain hp,he⟩

/-- A direct address for each independently prepared parity bit. -/
theorem coin_read (j : Fin m) :
    (fun x : Reg m × Fin (dim W) => x.1 j) ∈
      source (pair (Native.many Native.digit m) (data W).toEmbedding) := by
  have hx := (Proposal.Reads.first (Native.many Native.digit m) (data W).toEmbedding).trans
    (Proposal.Reads.at_index Native.digit j)
  exact Boolean.direct hx ⟨0,rfl⟩

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
