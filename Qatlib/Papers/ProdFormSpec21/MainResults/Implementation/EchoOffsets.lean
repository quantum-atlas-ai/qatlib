/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simple energies with an isolated top level from bounded local shifts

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


/-- A perturbation consuming less than a single low bit cannot change the order. -/
theorem stable_order {x y : Fin n → Bool} {u v : ℝ}
    (hx : index x < index y) (hu : u < unit n) (hv : 0 ≤ v) :
    unit n*index x+u < unit n*index y+v := by
  have hi : (index x:ℝ)+1 ≤ index y := by exact_mod_cast Nat.succ_le_of_lt hx
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hi (unit_pos n).le]

/-- An arbitrary one-sided perturbation smaller than one label unit
preserves injectivity on the entire register of spectator bits. -/
theorem disturb (g : (Fin n → Bool) → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x < unit n) :
    Function.Injective fun x => unit n*index x + g x := by
  intro x y h
  rcases lt_trichotomy (index x) (index y) with hl|he|hl
  · exact False.elim ((stable_order hl (hg x).2 (hg y).1).ne h)
  · exact index_injective n he
  · exact False.elim ((stable_order hl (hg y).2 (hg x).1).ne h.symm)

/-- Positive offsets at nonempty words and a common upper bound.
The empty word has offset zero when its perturbation vanishes. -/
theorem shifted (x : Fin n → Bool) {v : ℝ} (hv : 0 ≤ v) (hu : v < unit n) :
    let y := unit n * index x + v
    0 ≤ y ∧ y < 1/4 ∧ (x ≠ (fun _ => false) → spacing n ≤ y) := by
  intro y
  have hh := unit_pos n
  refine ⟨add_nonneg (mul_nonneg hh.le (by positivity)) hv,?_,?_⟩
  · have hi : (index x:ℝ)+1 ≤ (2:ℝ)^n*((n:ℝ)+1) := by
      exact_mod_cast Nat.succ_le_of_lt (index_bounds x).1
    have he : unit n*((2:ℝ)^n*((n:ℝ)+1)) = 1/4 := by unfold unit; field_simp
    unfold y
    linarith only [hu,he,mul_le_mul_of_nonneg_left hi hh.le]
  · intro hx
    have hl : (2:ℝ)^n ≤ index x := by exact_mod_cast (index_bounds x).2 hx
    rw [← high]
    exact (mul_le_mul_of_nonneg_left hl hh.le).trans (le_add_of_nonneg_right hv)

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
