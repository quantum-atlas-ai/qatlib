/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.FilterScale
public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Pencil
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact imaginary-time columns for QLanczos

Main text pp. 4–5 of arXiv:1901.07653v3 uses unnormalized columns.
Equation (59) of the supplementary material uses their normalized
versions. Both are generated here by the same exponential of a fixed
Hamiltonian, without a local approximation or a Trotter splitting.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Trajectory

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι}

/-- The unnormalized column at integer time l, with c_l equal to its norm. -/
def raw (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l : ℕ) : State ι :=
  act (filterOp H (l * τ)) ψ

/-- The scalar n_l in the supplementary material is the reciprocal of c_l. -/
def factor (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l : ℕ) : ℝ :=
  ‖raw H τ ψ l‖⁻¹

/-- The normalized column of Eq. (59). -/
def column (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l : ℕ) : State ι :=
  normalize (raw H τ ψ l)

/-- Exact correspondence between the paper's linear-operator and matrix actions. -/
theorem ham_apply (H : Matrix ι ι ℂ) (x : State ι) : hamCLM H x = act H x := rfl

/-- The initial unnormalized column is the initial state. -/
theorem raw_zero (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) : raw H τ ψ 0 = ψ := by
  simp [raw,filterOp,NormedSpace.exp_zero,act_one]

/-- A real imaginary-time filter of a Hermitian Hamiltonian is Hermitian. -/
theorem hermitian (hH : H.IsHermitian) (s : ℝ) : (filterOp H s).IsHermitian :=
  (hH.smul (k := -s) (by simp [IsSelfAdjoint])).exp

/-- Exact semigroup identity for a single fixed Hamiltonian. -/
theorem filter_add (H : Matrix ι ι ℂ) (s t : ℝ) :
    filterOp H (s+t) = filterOp H s * filterOp H t := by
  have hc : Commute ((-s) • H) ((-t) • H) := ((Commute.refl H).smul_left _).smul_right _
  rw [filterOp,neg_add,add_smul,Matrix.exp_add_of_commute _ _ hc]
  rfl

/-- The exact Hamiltonian commutes with each filter, including on the
unoccupied eigenspaces. -/
theorem filter_commute (H : Matrix ι ι ℂ) (s : ℝ) : Commute H (filterOp H s) :=
  ((Commute.refl H).smul_right (-s)).exp_right

/-- Composition on the actual unnormalized columns. -/
theorem raw_add (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l k : ℕ) :
    raw H τ ψ (l+k) = act (filterOp H (l*τ)) (raw H τ ψ k) := by
  rw [raw,Nat.cast_add,add_mul,filter_add,act_mul]
  rfl

/-- Multiplication by the inverse exponential recovers the starting state. -/
theorem undo (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l : ℕ) :
    act (filterOp H (-(l*τ))) (raw H τ ψ l) = ψ := by
  rw [raw, ← act_mul, FilterScale.invert,act_one]

/-- A nonzero initial vector stays nonzero, so no denominator vanishes. -/
theorem raw_ne (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (l : ℕ) : raw H τ ψ l ≠ 0 := by
  intro h
  have hr := undo H τ ψ l
  rw [h,← ham_apply,map_zero] at hr
  exact hψ hr.symm

/-- Every normalization factor is positive. -/
theorem factor_pos (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (l : ℕ) :
    0 < factor H τ ψ l :=
  inv_pos.mpr (norm_pos_iff.mpr (raw_ne H τ hψ l))

/-- Equation (59) uses n_l times the raw exponential vector. -/
theorem column_eq (H : Matrix ι ι ℂ) (τ : ℝ) (ψ : State ι) (l : ℕ) :
    column H τ ψ l = (factor H τ ψ l : ℂ) • raw H τ ψ l := by
  rw [column,normalize,factor,Complex.ofReal_inv]

/-- Each exact normalized column has unit norm. -/
theorem unit_column (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (l : ℕ) :
    ‖column H τ ψ l‖ = 1 :=
  norm_normalize_eq_one (raw_ne H τ hψ l)

/-- Every normalized time label supplies a valid nonzero trial vector. -/
theorem column_ne (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (l : ℕ) :
    column H τ ψ l ≠ 0 :=
  norm_ne_zero_iff.mp ((unit_column H τ hψ l).trans_ne one_ne_zero)

omit [DecidableEq ι] in
private theorem normalize_pos {a : ℝ} (ha : 0 < a) (x : State ι) :
    normalize ((a : ℂ) • x) = normalize x := by
  rw [normalize, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.ofReal_mul,
    _root_.mul_inv_rev, smul_smul,mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'),mul_one]
  rfl

/-- Normalizing after each exact step gives the same sequence as normalizing
the full exponential at the requested time. -/
theorem step (H : Matrix ι ι ℂ) (τ : ℝ) (hψ : ψ ≠ 0) (l : ℕ) :
    imaginaryStep H τ (column H τ ψ l) = column H τ ψ (l+1) := by
  rw [imaginaryStep, column_eq, act_smul, normalize_pos (factor_pos H τ hψ l),
    column,Nat.add_comm,raw_add,Nat.cast_one,one_mul]
  rfl

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Trajectory
