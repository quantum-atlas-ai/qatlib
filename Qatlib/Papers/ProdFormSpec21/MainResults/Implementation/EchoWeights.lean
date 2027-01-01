/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoCodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating a cardinality code from smaller local perturbations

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


/-- The spacing between consecutive unperturbed diagonal labels. -/
def unit (n : ℕ) : ℝ := 1/(4*((n:ℝ)+1)*2^n)

/-- A lower bound on the energy difference at the top. -/
def spacing (n : ℕ) : ℝ := 1/(4*((n:ℝ)+1))

/-- Each leaf contributes at least the common spacing. -/
def weight (i : Fin n) : ℝ := unit n * ((2:ℝ)^n + 2^i.val)

/-- Each triple will have too small a diagonal shift to upset the binary tie break. -/
def charge (n r : ℕ) := unit n/(2*(r:ℝ)+1)

/-- All spacings are positive, including on the empty register. -/
theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit; positivity

/-- A positive spacing for every finite set of leaves. -/
theorem spacing_pos (n : ℕ) : 0 < spacing n := by unfold spacing; positivity

/-- The high bit realizes the advertised spacing. -/
theorem high (n : ℕ) : unit n*(2:ℝ)^n = spacing n := by
  rw [unit,spacing]
  field_simp

/-- Each leaf weight fits the single-term norm budget. -/
theorem weight_bounds (i : Fin n) : 0 < weight i ∧ weight i ≤ 1/4 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt)
  have hp : (2:ℝ)^i.val ≤ 2^n := pow_le_pow_right₀ (by norm_num) i.isLt.le
  have hu : spacing n ≤ 1/8 := by
    rw [spacing,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [weight,mul_add,high]
  exact ⟨add_pos (spacing_pos n) (mul_pos (unit_pos n) (by positivity)),
    (add_le_add_right (mul_le_mul_of_nonneg_left hp (unit_pos n).le) _).trans
      (by rw [high]; linarith)⟩

/-- Positive triple weights. Their entire mass is less than a single low bit. -/
theorem charge_bounds (n r : ℕ) :
    0 < charge n r ∧ charge n r ≤ 1/4 ∧ 2*r*charge n r < unit n := by
  have hh := unit_pos n
  have hu : unit n ≤ 1/4 := by
    rw [unit,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hw : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    nlinarith only [hw,Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n)]
  unfold charge
  refine ⟨by positivity,(div_le_self hh.le (by linarith [Nat.cast_nonneg (α:=ℝ) r])).trans hu,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

/-- Scalar sum of the one-leaf contributions. -/
theorem total_weight (x : Fin n → Bool) :
    (∑ i, if x i then weight i else 0) = unit n*index x := by
  rw [index,Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp [weight]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
