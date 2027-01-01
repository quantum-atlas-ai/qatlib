/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Support
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A three-step correction localized at a marked site

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Short local series for the marked trial vector. -/
def localState (H : Matrix V V ℂ) (w : EuclideanSpace ℂ V) (a : ℝ) :=
  w + ((a:ℂ)⁻¹) • op H w + ((a:ℂ)⁻¹)^2 • op (H^2) w +
    ((a:ℂ)⁻¹)^3 • op (H^3) w

omit [DecidableEq V] in
/-- Multiplication by a coefficient of the local series is a contraction. -/
theorem local_factor (ha : 1 ≤ a) (k : ℕ) (v : EuclideanSpace ℂ V) :
    ‖((a:ℂ)⁻¹)^k • v‖ ≤ ‖v‖ := by
  rw [norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < a)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha))

/-- Norm error of the correction in terms of three local moments. -/
theorem local_distance (H : Matrix V V ℂ) (w : EuclideanSpace ℂ V) (ha : 1 ≤ a) :
    ‖localState H w a - w‖ ≤ ‖op H w‖ + ‖op (H^2) w‖ + ‖op (H^3) w‖ := by
  rw [localState,add_sub_right_comm,add_sub_right_comm,add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (local_factor ha 2 _))) (local_factor ha 3 _))
  simpa only [pow_one] using local_factor ha 1 (op H w)

/-- One further multiplication by H. -/
theorem local_action (H : Matrix V V ℂ) (w : EuclideanSpace ℂ V) (a : ℝ) :
    op H (localState H w a) = op H w + ((a:ℂ)⁻¹) • op (H^2) w +
      ((a:ℂ)⁻¹)^2 • op (H^3) w + ((a:ℂ)⁻¹)^3 • op (H^4) w := by
  have hf : ∀ k : ℕ, op H (op (H^k) w) = op (H^(k+1)) w := by
    intro k
    rw [pow_succ',map_mul]
    rfl
  have he : op H (op H w) = op (H^2) w := by simp
  rw [localState,map_add,map_add,map_add,map_smul,map_smul,map_smul,he,hf 2,hf 3]

/-- Telescoping leaves only the marked site and the fourth power term. -/
theorem local_telescope (H : Matrix V V ℂ) (w : EuclideanSpace ℂ V) (ha : 1 ≤ a) :
    op (shifted H a) (localState H w a) =
      ((a:ℂ)⁻¹)^3 • op (H^4) w - (a:ℂ) • w := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have he (k : ℕ) (u : EuclideanSpace ℂ V) :
      (a:ℂ) • (((a:ℂ)⁻¹)^(k+1) • u) = ((a:ℂ)⁻¹)^k • u := by
    rw [← mul_smul,pow_succ',← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have hu : (a:ℂ) • ((a:ℂ)⁻¹ • op H w) = op H w := by
    rw [← mul_smul,mul_inv_cancel₀ hn,one_smul]
  rw [shifted_eval,local_action,localState,smul_add,smul_add,smul_add,hu,he 1,he 2,pow_one]
  abel

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
