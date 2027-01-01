/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalCases.Model

@[expose] public section

/-!
# Linear exact dephasing circuits on different local supports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalCases

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (Supported data Computes)
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound (site localTarget)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.LocalLists (Data)

variable {W : Type} [Fintype W] [DecidableEq W] {n m k w g : ℕ} {t : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Native (Realized pair many digit)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (source cellPrice)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Constants constants)
open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

variable {s : Fin m → SignCube W}

/-- Compute a single parity from its own support. All jumps may
use different supports, even if their union is the whole system. -/
theorem parity {z : SignCube W} {S : Finset W} (hz : Supported S z)
    (hk : S.card ≤ k) (m : ℕ) :
    Computes (source (pair (many digit m) (data W).toEmbedding))
      (fun i => phase z i.2) k := by
  let e := many digit m
  let A := source (pair e (data W).toEmbedding)
  let T := S.filter fun w => z w = false
  let f := fun w (i : Reg m × Fin (dim W)) => bitSign (decide (w ∈ (basis W).symm i.2))
  have hf (w : W) (_ : w ∈ T) : Computes A (f w) 0 :=
    SignLogic.from_signal (SignLogic.data_bits e w)
  have h := SignLogic.product (constants _) T f hf
  have ht : T.card * (0+1) ≤ k := by
    rw [zero_add,mul_one]
    exact (Finset.card_filter_le _ _).trans hk
  exact (h.mono ht).eq (fun i => SignLogic.mask_eq hz (fun x : Reg m × Fin (dim W) => (basis W).symm x.2) i)

theorem all_signs (hs : Small s k) :
    Computes (source (pair (many digit m) (data W).toEmbedding))
      (fun i => signs s i.1 i.2) (m*(k+2)) := by
  let A := source (pair (many digit m) (data W).toEmbedding)
  let f := fun j (i : Reg m × Fin (dim W)) => applyBit (i.1 j) (phase (s j) i.2)
  have hf (j : Fin m) (_ : j ∈ Finset.univ) : Computes A (f j) (k+1) := by
    obtain ⟨S,hk,hz⟩ := hs j
    exact (parity hz hk m).conditional (SignLogic.coin_read j)
  have h := SignLogic.product (constants _) Finset.univ f hf
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact h

/-- The only time-dependent gates are the independent parity
coin preparations. Size is linear in m for fixed support bound. -/
theorem exact_program (hs : Small s k) (hm : 0 < m) (ht : 0 ≤ t) :
    Realized (data W) (2+m+m*(k+2)) ((model hs).spec.flow t ht)
      (PhaseNoise.price m (m*Native.denseCost 1) (m*(k+2))) := by
  obtain ⟨p,hp,he⟩ := all_signs hs
  have hu := ((coin m t ht).load digit false (by decide)).repeated m
  have hh := dephase (d:=data W) (many digit m) hm ht (represents_parity s hm ht p he) hu hp
  rw [Native.space_eq,mul_one] at hh
  rw [model_eq]
  exact hh

private theorem arithmetic (x y : ℕ) (hn : 0 < n) :
    (2+n+n*(1+2))+(2*(x*(n*(1+2)))+1+n*y) ≤ (8+8*x+y)*n := by
  have hu : n*(1+2) ≤ 4*n := by omega
  nlinarith only [Nat.mul_le_mul_left x hu,hn,hu]

/-- On the hard family of one-site jumps the exact time-one
program uses at most a constant times the number of system bits. -/
theorem upper (hn : 0 < n) :
    Realized (data (Fin n)) (2+4*n) (localTarget n) (SignLogic.linearPrice*n) := by
  have hh := exact_program (sites n) hn (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [target,show 2+n+n*(1+2) = 2+4*n by omega] at hh
  refine Native.Realized.increase _ hh ?_
  exact arithmetic cellPrice (Native.denseCost 1) hn

end Qatlib.Papers.LindbladSim16.MainResults.LocalCases
