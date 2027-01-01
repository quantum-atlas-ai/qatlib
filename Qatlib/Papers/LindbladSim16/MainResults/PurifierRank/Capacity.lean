/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PurifierRank.Diagonal

@[expose] public section

/-!
# Capacity of the untested control register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PurifierRank

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound hiding width
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Preparation
open Qatlib.Papers.LindbladSim16.MainResults.Mirror

variable {n r h : ℕ} {I A B : Type}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (U : Matrix (A × B) (A × B) ℂ) (z : A)

/-- The first registers are tested against a fixed blank string.
There is no restriction on the last register. -/
def blank (z : A) (x : A × B) := decide (x.1=z)

theorem capacity (hu : U ∈ Matrix.unitaryGroup _ ℂ) (e : Fin r ↪ A × B) :
    (∑ k, mass U (blank z) (e k)) ≤ Fintype.card B := by
  rw [← Finset.sum_map]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun a _ _ => mass_nonneg U (blank z) a)).trans_eq ?_
  rw [sum_mass U _ hu,Fintype.sum_prod_type]
  simp [blank]

theorem light (hu : U ∈ Matrix.unitaryGroup _ ℂ) (e : Fin r ↪ A × B)
    (hr : 16*Fintype.card B ≤ r) (hp : 0 < r) :
    ∃ k, mass U (blank z) (e k) ≤ 1/16 := by
  by_contra! he
  let : Nonempty (Fin r) := ⟨⟨0,hp⟩⟩
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin r))
    (fun k _ => he k)
  have hk := hh.trans_le (capacity U z hu e)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
  have hs : 16*(Fintype.card B:ℝ) ≤ r := by exact_mod_cast hr
  linarith only [hs,hk]

/-- One of r distinct retained addresses has large probability of
returning to itself under the encoded reflection. -/
theorem high_return (hu : U ∈ Matrix.unitaryGroup _ ℂ) (e : Fin r ↪ A × B)
    (hr : 16*Fintype.card B ≤ r) (hp : 0 < r) :
    ∃ k, 49/64 ≤ ‖through U (blank z) (e k) (e k)‖^2 := by
  obtain ⟨k,hk⟩ := light U z hu e hr hp
  refine ⟨k,?_⟩
  rw [return_probability U _ hu]
  exact (show (49:ℝ)/64 = (7/8)^2 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num) (by linarith only [hk]) _)

end Qatlib.Papers.LindbladSim16.MainResults.PurifierRank
