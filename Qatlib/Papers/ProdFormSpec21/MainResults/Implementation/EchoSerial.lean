/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparing serial powers with the resource expressions (39) and (40)

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}
open PhaseCircuit
open Filter
variable {C c : ℝ}


/-- A count beyond the enlarged threshold necessarily exceeds the rounded segment formula. -/
theorem serial_count (ha : 0 < a) (hC : 0 ≤ C)
    (h : 2*Real.sqrt (count a)*(C*stepsScale (count a) 1 (resolution a) (spacing (size a))+1)
      < L) :
    C*stepsScale (count a) 1 (resolution a) (spacing (size a))+1 < L := by
  have ht : 1 ≤ Real.sqrt (count a) := by
    apply Real.le_sqrt_of_sq_le
    simp
  have hu : (0:ℝ) ≤ C*stepsScale (count a) 1 (resolution a) (spacing (size a))+1 := by
    rw [segments_eq ha]
    positivity
  exact lt_of_le_of_lt (le_mul_of_one_le_left hu (by linarith only [ht])) h

/-- With a separate product traversal for each power and segment, even the number
of traversals alone beats the proposed depth, allowing a rounding unit. -/
theorem serial_depth (ha : 2 ≤ a)
    (h : 2*Real.sqrt (count a)*(C*stepsScale (count a) 1 (resolution a) (spacing (size a))+1)
      < L) :
    C*depthScale (count a) 1 (resolution a) (spacing (size a))+1 < (((a^4-1)*L:ℕ):ℝ) := by
  have ht : 1 ≤ Real.sqrt (count a) := by
    apply Real.le_sqrt_of_sq_le
    simp
  have hm : 2 ≤ a^4 := by
    exact ha.trans (Nat.le_self_pow (by decide : 4 ≠ 0) a)
  have he : (2:ℝ) ≤ (a:ℝ)^4 := by exact_mod_cast hm
  have hg : 1 ≤ Real.sqrt (count a)*(a:ℝ)^4 :=
    one_le_mul_of_one_le_of_one_le ht (by linarith)
  have hl := mul_lt_mul_of_pos_right h (by positivity : 0 < (a:ℝ)^4)
  rw [depth_factor _ _ _ (show 0 < resolution a by unfold resolution; positivity),resolution,
    div_div_eq_mul_div,div_one,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ a^4),Nat.cast_one,Nat.cast_pow]
  unfold resolution at hl
  linarith only [hl,hg,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) L)]

/-- One charged block per segment suffices for the same strict inequality in the
paper's serial phase-cost model. -/
theorem serial_cost (hm : 0 < r) (a L : ℕ) :
    (a^4-1)*L ≤ phaseCost (a^4) L r := by
  exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right L hm)).trans
    (Nat.le_add_left _ _)

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
