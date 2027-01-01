/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Pair

@[expose] public section

/-!
# An exact equal-coefficient decomposition on the original space

The coefficient is γ on each of 2d²⌈M/(2γ)⌉ terms. There is no
operator approximation error. Every selected unitary is one-sparse.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseLists

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {D d m q : ℕ} {A : Operator D} {γ M : ℝ}

/-- Number of repeated pairs per matching. -/
def copies (γ M : ℝ) := ⌈M/(2*γ)⌉₊

/-- Exact number of equal-weight terms. -/
def count (d : ℕ) (γ M : ℝ) := 2*d^2*copies γ M

theorem count_mono (d : ℕ) (hg : 0 < γ) {N : ℝ} (h : M ≤ N) :
    count d γ M ≤ count d γ N :=
  Nat.mul_le_mul_left _ (Nat.ceil_mono (div_le_div_of_nonneg_right h (by positivity)))

theorem mass_bound (d : ℕ) (hg : 0 < γ) (hm : 0 ≤ M) :
    count d γ M * γ ≤ d^2*(M+2*γ) := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ M/(2*γ) by positivity)
  have hl := mul_le_mul_of_nonneg_right hc.le (show 0 ≤ 2*γ by positivity)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul] at hl
  rw [count,copies]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (d:ℝ))]

theorem count_bound (d : ℕ) (hg : 0 < γ) (hm : γ ≤ M) :
    (count d γ M:ℝ) ≤ 3*d^2*M/γ := by
  rw [le_div_iff₀ hg]
  refine (mass_bound d hg (hg.le.trans hm)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (d:ℝ))]

private theorem enough (hg : 0 < γ) : M ≤ 2*(copies γ M*γ) := by
  have h := (div_le_iff₀ (show 0 < 2*γ by positivity)).mp (Nat.le_ceil (M/(2*γ)))
  rw [copies]
  linarith only [h]

private theorem labels (d n : ℕ) :
    Nonempty (Fin (2*d^2*n) ≃ ((Fin d × Fin d) × Bool × Fin n)) :=
  ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
                             ring)⟩

/-- Direct complex one-sparse list. No Hermiticity premise is needed
for a jump. A Hermitian energy is reproduced exactly. -/
theorem equal_weight (hs : Sparse d A) (hg : 0 < γ) (hm : 0 < M)
    (hb : ∀ i j, ‖A i j‖ ≤ M) :
    ∃ U : Fin (count d γ M) → Operator D,
      (∀ j, U j ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (U j)) ∧
      ∑ j, (γ:ℂ) • U j = A := by
  let R := slots hs
  let n := copies γ M
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hw : 0 < (n:ℝ)*γ := by positivity
  choose U hU he using fun k => paired (R.piece_sparse k) hw
    (fun i j => (R.piece_bound hb k i j).trans (enough hg))
  let e : Fin (count d γ M) ≃ ((Fin d × Fin d) × Bool × Fin n) := Classical.choice (labels d n)
  refine ⟨fun i => U (e i).1 (e i).2.1,fun i => hU _ _,?_⟩
  change ∑ i, (γ:ℂ) • U (e i).1 (e i).2.1 = A
  rw [Equiv.sum_comp e (fun a => (γ:ℂ) • U a.1 a.2.1),Fintype.sum_prod_type]
  refine Eq.trans ?_ R.sum_piece
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type,← he k]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ _ : Fin n, (γ:ℂ) • U k b) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,Complex.ofReal_mul,Complex.ofReal_natCast]

end Qatlib.Papers.LindbladSim16.MainResults.SparseLists
