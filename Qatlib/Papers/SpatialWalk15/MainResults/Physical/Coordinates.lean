/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Rescaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Relative control of centered powers on the uniform input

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

/-- The normalized coordinate has the unscaled path sum multiplied
by the amplitude of one vertex and the reciprocal degree factors. -/
theorem applied_power (p : unitInterval) (G : SimpleGraph V) (m : ℕ) (i : V) :
    op (perturb p G ^ m) (initial V) i =
      (((scale (Fintype.card V) p)⁻¹ ^ m * rowSum p G i m *
        ρ (Fintype.card V) : ℝ):ℂ) := by
  rw [perturb,smul_pow,← liftC_pow,map_smul,_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,
    at_vertex,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
    mul_assoc]
  congr 1
  unfold rowSum liftC
  rw [mulVec,dotProduct,mulVec,dotProduct,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.map_apply,initial_at,mul_one]

/-- Physical version of the coordinate tests for every mark at once. -/
theorem Typical.coordinates {G : SimpleGraph V}
    (h : Typical p (depth (Fintype.card V)) G) (hd : 0 < scale (Fintype.card V) p)
    (i : V) (hm : 0 < m) (hk : m ≤ depth (Fintype.card V)) :
    ‖op (perturb p G ^ m) (initial V) i‖ ≤
      spread (Fintype.card V) p ^ m * ρ (Fintype.card V) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [applied_power,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,
    abs_of_pos (inv_pos.mpr hd),abs_of_pos (rho_pos hn),spread,div_eq_inv_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.2 i m hm hk)
    (by positivity)) (rho_pos hn).le

/-- The solution of the shifted mean equation in action form. -/
theorem free_action (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : 0 < scale (Fintype.card V) p) (x : EuclideanSpace ℂ V) :
    op (free p G) x =
      ⟪initial V,x⟫_ℂ • initial V + op (perturb p G) x -
        ((1/(Fintype.card V:ℝ):ℝ):ℂ) • x := by
  rw [corrected_mean G hd,shifted_eval,map_add,_root_.add_apply,apply_target]

/-- Error radius including the missing diagonal. -/
def radius (n : ℕ) (p : unitInterval) := spread n p + 1/(n:ℝ)

/-- The radius tends to zero in the high-degree regime. -/
theorem HighDegree.radius_limit {f : ℕ → unitInterval} (h : HighDegree f) :
    Tendsto (fun n => radius n (f n)) atTop (𝓝 0) := by
  unfold radius
  simpa only [add_zero] using h.vanish.add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)

/-- A uniform operator estimate on the true rescaled adjacency. -/
theorem Typical.free_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : Typical p (depth (Fintype.card V)) G)
    (hk : 0 < depth (Fintype.card V)) (hd : 0 < scale (Fintype.card V) p)
    (x : EuclideanSpace ℂ V) :
    ‖op (free p G) x - ⟪initial V,x⟫_ℂ • initial V‖ ≤ radius (Fintype.card V) p * ‖x‖ := by
  rw [free_action G hd,sub_right_comm,add_sub_cancel_left,radius,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h.normalized hk hd x) ?_)
  rw [scale_norm,abs_of_nonneg (by positivity)]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
