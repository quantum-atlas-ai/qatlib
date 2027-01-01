/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Shared

@[expose] public section

/-!
# Character bits for every active Pauli mask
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

variable [DecidableEq W]

/-- Only these data wires can have a nonidentity Z factor. -/
def Supported (S : Finset W) (s : SignCube W) := ∀ w, w ∉ S → s w = true

/-- An ordinary Boolean wire records whether the corresponding
coordinate of the data basis state is occupied. -/
def data (W : Type) [Fintype W] [DecidableEq W] :
    Fin (dim W) ≃ Reg (Fintype.card W) where
  toFun i j := decide ((Fintype.equivFin W).symm j ∈ (basis W).symm i)
  invFun x := basis W (Finset.univ.filter (fun w => x (Fintype.equivFin W w)))
  left_inv i := by simp
  right_inv x := by funext i; simp

variable [Fintype W]

theorem data_bits (e : I ↪ Reg b) (w : W) :
    (fun x : I × Fin (dim W) => decide (w ∈ (basis W).symm x.2)) ∈
      source (pair e (data W).toEmbedding) := by
  refine .inl ⟨Fin.natAdd b (Fintype.equivFin W w),funext fun x => ?_⟩
  have he := Native.suffix_read (e x.1) (data W x.2) (Fintype.equivFin W w)
  exact he.trans (by simp [data])

theorem mask_eq {S : Finset W} {s : SignCube W} (hs : Supported S s)
    (d : I → Finset W) (i : I) :
    parity d (S.filter (fun w => s w = false)) i = character (d i) s := by
  rw [parity,character,← Fintype.prod_extend_by_one (S.filter (fun w => s w = false))
    (fun w => bitSign (decide (w ∈ d i))),
    ← Fintype.prod_extend_by_one (d i) (fun w => boolSign (s w))]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w ∈ S
  · by_cases hi : w ∈ d i <;> cases h : s w <;> simp [hw,hi,h,boolSign,bitSign]
  · simp [hw,hs w hw,boolSign]

/-- All Pauli signs supported on the given data wires can be
computed at once at a price exponential only in their number. -/
theorem characters (hc : Constants A) (d : I → Finset W) (S : Finset W)
    (hd : ∀ w ∈ S, (fun i => decide (w ∈ d i)) ∈ A) :
    ∃ B, Net A B (2^S.card-1) ∧
      ∀ s, Supported S s → ∃ p ∈ B, ∀ i, bitSign (p i) = character (d i) s := by
  obtain ⟨B,hB,hp⟩ := shared d hc S hd
  refine ⟨B,hB,fun s hs => ?_⟩
  obtain ⟨p,hp,he⟩ := hp (S.filter (fun w => s w = false)) (Finset.filter_subset _ _)
  exact ⟨p,hp,fun i => (he i).trans (mask_eq hs d i)⟩

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
