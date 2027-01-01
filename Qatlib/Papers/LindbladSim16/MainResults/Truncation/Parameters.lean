/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Rows

@[expose] public section

/-!
# The compressed preparation fits the same amplification budget

Row masses can only decrease under truncation. The all-identity term is
retained, so the compressed weight never vanishes for Lindblad inputs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

theorem compressed_mass (j : Small z.1 n h) :
    (compressed R z n h).mass j ≤ ∏ i, R.mass (j.val i) := by
  change (∑ a : Small z n h, ‖component R j.val a.val‖) ≤ _
  rw [sum_small z h (fun a => ‖component R j.val a‖),← component_mass]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · exact le_rfl
  · exact norm_nonneg _

theorem compressed_weight (n h : ℕ) : (compressed R z n h).weight ≤ R.weight^n := by
  have hu : (compressed R z n h).weight ≤
      ∑ j : Small z.1 n h, (∏ i, R.mass (j.val i))^2 :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀
      ((compressed R z n h).mass_nonneg j) (compressed_mass R z j) _
  refine hu.trans ?_
  rw [sum_small z.1 h (fun j : Fin n → J => (∏ i, R.mass (j i))^2)]
  have he : R.weight^n = ∑ j : Fin n → J, (∏ i, R.mass (j i))^2 := by
    have hp := Fintype.prod_sum (fun _ : Fin n => fun j => R.mass j^2)
    simpa only [Rows.weight,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.prod_pow] using hp
  rw [he]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem compressed_ge (hz : R.coeff z.1 z.2 = 1) (n h : ℕ) :
    1 ≤ (compressed R z n h).weight := by
  let j := vacant z.1 n h
  let a := vacant z n h
  have hc : (compressed R z n h).coeff j a = 1 := by
    simp [compressed,j,a,vacant,component,scalar,hz]
    rfl
  have hm : 1 ≤ (compressed R z n h).mass j := by
    have h₁ := Finset.single_le_sum
      (f := fun b => ‖(compressed R z n h).coeff j b‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
    rw [hc,norm_one] at h₁
    exact h₁
  exact (one_le_pow₀ hm).trans (Finset.single_le_sum
    (f := fun i => (compressed R z n h).mass i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j))

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
