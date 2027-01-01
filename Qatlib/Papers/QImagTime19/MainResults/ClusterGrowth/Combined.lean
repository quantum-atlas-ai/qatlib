/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combine the costs of cluster acquisition, matrix products and gate counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth

open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (depth)
open Qatlib.Papers.QImagTime19.MainResults.ClusterData (cost differenceCost)
open Qatlib.Papers.QImagTime19.MainResults.WindowWork
  (vectorCost quadraticCost wordCost tableCost matrixCost)

variable {N n m k q r d l t : ℕ} {C ε : ℝ}

open Qatlib.Papers.QImagTime19.MainResults.WindowResult (level)
open Qatlib.Papers.QImagTime19.MainResults.Resource.GlobalCost (curve sites side)
open Qatlib.Papers.QImagTime19.MainResults.WindowProgram (scalarCost)
open Qatlib.Papers.QImagTime19.MainResults.Resource (gateBudget)

/-- Real arithmetic outside the singular vector primitive. -/
def arithmetic (q k l n r : ℕ) := cost q k l n r + scalarCost (2^q) + scalarCost (2^q)

/-- The sum prices one unit for a scalar operation and one for an executed
one-qubit gate or CNOT. Primitive calls remain separate. -/
def budget (q k l n r : ℕ) := arithmetic q k l n r + gateBudget q

theorem product (q k r l : ℕ) : scalarCost (2^q) ≤ 9*2^(slope k r*(q+l)) := by
  have h₁ : ((2:ℕ)^q)^2 ≤ 2^(slope k r*(q+l)) := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left q (by decide : 2 ≤ 5)).trans
      (small q k r l))
  have h₂ : ((2:ℕ)^q)^3 ≤ 2^(slope k r*(q+l)) := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left q (by decide : 3 ≤ 5)).trans
      (small q k r l))
  unfold scalarCost
  linarith only [h₁,h₂]

theorem gates (q k r l : ℕ) : gateBudget q ≤ 768*2^(slope k r*(q+l)) := by
  refine (Resource.DenseWork.native q).trans (Nat.mul_le_mul_left _ ?_)
  have h : (32:ℕ)^q = 2^(q*5) := by rw [mul_comm q,pow_mul]; rfl
  rw [h]
  exact Nat.pow_le_pow_right (by decide) (small q k r l)

theorem per_step (q k r l n : ℕ) :
    budget q k l n r ≤ (880 + 8*r*n)*2^(slope k r*(q+l)) := by
  unfold budget arithmetic
  linarith only [single q k l n r,product q k r l,gates q k r l]

end Qatlib.Papers.QImagTime19.MainResults.ClusterGrowth
