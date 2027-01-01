/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Local
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite coding of an arbitrary continuous two-qubit gate

The code stores integer bins of the real and imaginary parts. The
matrices at bin centers need not be unitary. Only collisions between
codes of genuine unitaries are used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable {k : ℕ}

/-- A closed unit-interval coordinate has at most 2k+1 bins. -/
def bin (k : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2*k+1) := by
  have h := abs_le.mp hx
  have h₀ : 0 ≤ k*(x+1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h₁ : k*(x+1) ≤ ((2*k:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg k)]
  exact ⟨⌊k*(x+1)⌋₊,Nat.lt_succ_of_le (by exact_mod_cast (Nat.floor_le h₀).trans h₁)⟩

theorem bin_close {x y : ℝ} {hx : |x| ≤ 1} {hy : |y| ≤ 1}
    (hk : 0 < k) (h : bin k x hx = bin k y hy) :
    |x-y| ≤ 1/k := by
  have he : ⌊k*(x+1)⌋₊ = ⌊k*(y+1)⌋₊ := congrArg Fin.val h
  have hf {z : ℝ} (hz : |z| ≤ 1) := Nat.floor_le
    (show 0 ≤ k*(z+1) from mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.mp hz).1]))
  have h₁ := Nat.lt_floor_add_one (k*(x+1))
  have h₂ := Nat.lt_floor_add_one (k*(y+1))
  have h₃ := hf hx
  have h₄ := hf hy
  rw [he] at h₁ h₃
  rw [abs_le,← neg_div,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  constructor <;> linarith

/-- The 32 real coordinates of a 4 × 4 complex matrix. -/
abbrev Grid (k : ℕ) := Pair → Pair → Fin (2*k+1) × Fin (2*k+1)

def grid (k : ℕ) (M : Local) (h : M ∈ Matrix.unitaryGroup _ ℂ) : Grid k :=
  fun i j =>
    (bin k (M i j).re ((Complex.abs_re_le_norm _).trans (entry_unit h i j)),
      bin k (M i j).im ((Complex.abs_im_le_norm _).trans (entry_unit h i j)))

theorem grid_close {U V : Local} {hu : U ∈ Matrix.unitaryGroup _ ℂ}
    {hv : V ∈ Matrix.unitaryGroup _ ℂ} (hk : 0 < k) (h : grid k U hu = grid k V hv) :
    ‖U-V‖ ≤ 32/k := by
  refine (local_bound _ (x := 1/(k:ℝ)+1/k) ?_).trans_eq (by ring)
  intro i j
  have he := congrFun (congrFun h i) j
  unfold grid at he
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Matrix.sub_apply,Complex.sub_re,Complex.sub_im]
  exact add_le_add (bin_close hk (Prod.mk.inj he).1)
    (bin_close hk (Prod.mk.inj he).2)

theorem grid_count (k : ℕ) : Fintype.card (Grid k) = (2*k+1)^32 := by
  simp only [Grid,Pair,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [← sq,← pow_mul,← pow_mul]

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
