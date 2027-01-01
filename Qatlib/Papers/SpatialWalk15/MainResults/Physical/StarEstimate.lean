/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TwoPorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator and scalar costs of Charlie's coupling edit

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Apply the edit without constructing an extra graph or deleting
its unobserved vertices. -/
theorem edit_action (H : Matrix V V ℂ) (w : V) (x : EuclideanSpace ℂ V) :
    op (starEdit H w) x = op H x w • ket w + x w • op H (ket w) := by
  rw [starEdit,map_add,map_mul,map_mul,_root_.add_apply]
  change op (mark w) (op H x) + op H (op (mark w) x) = _
  rw [mark_value,mark_value,map_smul]

/-- The operator cost is controlled by twice the outgoing column norm. -/
theorem edit_cost (hh : H.IsHermitian) (w : V) (hb : ‖op H (ket w)‖ ≤ b)
    (x : EuclideanSpace ℂ V) :
    ‖op (starEdit H w) x‖ ≤ 2*b*‖x‖ := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) (op H (ket w)) x
  rw [test_hermitian hh,read_ket] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [edit_action]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,ket_norm,mul_one]
  linarith [mul_le_mul (PiLp.norm_apply_le x w) hb (norm_nonneg _) (norm_nonneg x)]

/-- One of the two terms in the mean correction. -/
theorem edit_mean (hh : H.IsHermitian) (w : V) (x : EuclideanSpace ℂ V) :
    ‖⟪x,op (starEdit H w) x⟫_ℂ‖ ≤ 2*‖x w‖*‖op H x w‖ := by
  rw [edit_action,inner_add_right,inner_smul_right,inner_smul_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← inner_conj_symm x (ket w),← inner_conj_symm x (op H (ket w)),
    Complex.norm_conj,Complex.norm_conj,test_hermitian hh,read_ket,read_ket]
  exact le_of_eq (by ring)

/-- Actual multiplier at Charlie differs from one by at most three. -/
theorem Adequate.boost_bound (h : Adequate G d b) (w : V) : |boost G w d - 1| ≤ 3 := by
  have hd := h.1
  have he := (h.2.2.2.2 w).2.1
  have hp : 0 < valence G w := by linarith
  have hv : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hm : 0 ≤ boost G w d := by unfold boost; positivity
  rw [abs_le]
  refine ⟨by linarith,?_⟩
  have hu : boost G w d ≤ 4 := by
    rw [boost,div_le_iff₀ hp]
    nlinarith
  linarith

/-- The revised free operator on the whole graph is still close to the
same uniform projector. -/
theorem Adequate.star_near (h : Adequate G d b) (w : V) :
    NearProjector (tunedStar G w d) (initial V) (10*b) := by
  have hb := h.2.2.1.2.2.1
  refine ⟨star_hermitian G w d,h.2.2.1.2.1,by positivity,?_⟩
  intro x
  have he := edit_cost (scaled_hermitian G d) w (h.2.2.2.2 w).2.2.2 x
  rw [tunedStar,map_add,_root_.add_apply,map_smul,_root_.smul_apply,add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [scale_norm]
  have ht := mul_le_mul (h.boost_bound w) he (norm_nonneg _) (by norm_num)
  linarith [h.2.2.1.2.2.2 x,mul_nonneg hb (norm_nonneg x)]

/-- The central diagonal changes by a quadratic amount. -/
theorem Adequate.star_mean (h : Adequate G d b) (w : V) :
    ‖⟪initial V,op (tunedStar G w d) (initial V)⟫_ℂ - 1‖ ≤ (10*b)^2 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hb := h.2.2.1.2.2.1
  have he := edit_mean (scaled_hermitian G d) w (initial V)
  rw [initial_at,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos hn)] at he
  have hu := he.trans (mul_le_mul (mul_le_mul_of_nonneg_left h.2.1 (by norm_num : (0:ℝ) ≤ 2))
    (h.entry_size w) (norm_nonneg _) (by positivity))
  rw [tunedStar,map_add,_root_.add_apply,map_smul,_root_.smul_apply,inner_add_right,
    inner_smul_right,add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht := mul_le_mul (h.boost_bound w) hu (norm_nonneg _) (by norm_num)
  nlinarith [h.2.2.2.1]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
