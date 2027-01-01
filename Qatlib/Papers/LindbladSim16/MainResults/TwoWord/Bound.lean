/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Width

@[expose] public section

/-!
# Linear dependence on the original table with logarithmic address costs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

set_option synthInstance.maxSize 4096

private theorem arithmetic (n b l x y z : ℕ) (hb : b ≤ 3+l) :
    2*(2+x*(b*2))+(y+n*z) ≤ (4+12*x+y+z)*(n+l+1) := by
  have hu : x*b ≤ x*(3+l) := Nat.mul_le_mul_left _ hb
  linarith only [hu,Nat.zero_le (x*n),Nat.zero_le (x*l),Nat.zero_le (y*n),
    Nat.zero_le (y*l),Nat.zero_le (z*l),Nat.zero_le z,Nat.zero_le n,Nat.zero_le l]

/-- A universal constant in the elementary gate model. -/
def slope := 12*(4+12*Wires.cellPrice+denseCost 1+denseCost 2)

/-- One complete rate-pair selector requires a linear scan of the
original terms and a logarithmic number of address bits per entry. -/
theorem price_bound (n m q : ℕ) :
    price n m q ≤ slope * ((m+1)*(q+1)) * (n+length m q+1) := by
  have h := arithmetic n _ _ Wires.cellPrice (denseCost 1) (denseCost 2) (index_bound m q)
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (size m q) h)).trans_eq ?_
  unfold slope
  ring

/-- At bounded jump count this is the printed order in q and n.
The constant grows with the stipulated bound on the number of jumps. -/
theorem fixed {M : ℕ} (hm : m ≤ M) (hq : 0 < q) (n : ℕ) :
    price n m q ≤ (2*slope*(M+1))*q*(n+length m q+1) := by
  refine (price_bound n m q).trans ?_
  have h : (m+1)*(q+1) ≤ (M+1)*(2*q) := Nat.mul_le_mul (by omega) (by omega)
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left slope h).trans_eq (by ring)

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (hp : ProductLists d L)
include hp

/-- The encoded h-fold selection has the same linear allowance per
layer. This estimate charges no encoder or state preparation. -/
theorem selection (r h : ℕ) (t : ℝ) :
    Compiles (pair (layout L t r h) d.toEmbedding)
      (ControlEncoding.selections (L.rows t) (bypass m q) r h).prod
      (h*(slope*((m+1)*(q+1))*(n+length m q+1))) :=
  Compiles.increase _ (layers L t d hp r h) (Nat.mul_le_mul_left _ (price_bound _ _ _))

theorem restricted {M : ℕ} (hm : m ≤ M) (hq : 0 < q) (r h : ℕ) (t : ℝ) :
    Compiles (pair (layout L t r h) d.toEmbedding)
      (ControlEncoding.selections (L.rows t) (bypass m q) r h).prod
      (h*((2*slope*(M+1))*q*(n+length m q+1))) :=
  Compiles.increase _ (layers L t d hp r h) (Nat.mul_le_mul_left _ (fixed hm hq _))

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
