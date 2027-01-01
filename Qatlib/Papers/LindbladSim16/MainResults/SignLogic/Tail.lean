/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Budget
public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Flow

@[expose] public section

/-!
# Computing the phase of a sampled tail mask from ordinary bits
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

open Qatlib.Papers.LindbladSim16.MainResults.Syndrome

variable {R S P : Type} {p : ℕ}
  [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

theorem mask_bit {z : I → Bool} (hz : z ∈ A) :
    Computes A (fun i => boolSign (z i)) 1 := by
  refine ⟨_,(available hz).unary Bool.not,fun i => ?_⟩
  dsimp only
  cases z i <;> simp [bitSign,boolSign]

omit [DecidableEq R] in
/-- Read one small mask and compute its sign on the occupied wires. -/
theorem mask (hc : Constants A) (w : R → W) (u : I → Fin (dim W)) (z : I → SignCube R)
    (hu : ∀ r, (fun i => decide (w r ∈ (basis W).symm (u i))) ∈ A)
    (hz : ∀ r, (fun i => z i r) ∈ A) :
    Computes A (fun i => character (occupied w (u i)) (z i)) (Fintype.card R*3) := by
  let f := fun r i => applyBit (decide (w r ∈ (basis W).symm (u i))) (boolSign (z i r))
  have h (r : R) (_ : r ∈ Finset.univ) : Computes A (f r) 2 :=
    (mask_bit (hz r)).conditional (hu r)
  have ht := product hc Finset.univ f h
  rw [Finset.card_univ] at ht
  refine ht.eq fun i => ?_
  simp [f,character,occupied,Finset.prod_filter,applyBit]

omit [DecidableEq R] [DecidableEq P] in
/-- Charge every conditional tail phase, including masks from empty
groups and unused high powers. -/
theorem masks (hc : Constants A) (w : R → W) (u : I → Fin (dim W))
    (f : P → J) (z : I → P → Bool) (v : I → Slot J d → SignCube R)
    (ha : ∀ r : Slot J d, (fun i => active f (z i) r) ∈ A)
    (hu : ∀ r, (fun i => decide (w r ∈ (basis W).symm (u i))) ∈ A)
    (hv : ∀ j r, (fun i => v i j r) ∈ A) :
    Computes A (fun i => factor f (z i) (v i) (occupied w (u i)))
      (Fintype.card (Slot J d)*(Fintype.card R*3+2)) := by
  let g := fun j i => applyBit (active f (z i) j) (character (occupied w (u i)) (v i j))
  have h (j : Slot J d) (_ : j ∈ Finset.univ) :
      Computes A (g j) (Fintype.card R*3+1) :=
    (mask hc w u (fun i => v i j) hu (hv j)).conditional (ha j)
  have ht := product hc Finset.univ g h
  rw [Finset.card_univ] at ht
  exact ht

end Qatlib.Papers.LindbladSim16.MainResults.SignLogic
