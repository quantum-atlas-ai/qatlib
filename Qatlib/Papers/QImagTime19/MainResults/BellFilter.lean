/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ChainCut
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge

/-!
# A homogeneous nearest-neighbor imaginary-time filter

Every link of the four-site open line will carry minus the Bell
projector. The local filter is its actual matrix exponential. This is
an admissible local Hamiltonian for the discussion after Eq. (43)
of arXiv:1901.07653v3, with translation invariance understood as
using a common interaction on each existing link.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.BellFilter

open Matrix ChainCut FilterScale LocalSupport
open scoped Matrix.Norms.L2Operator

/-- Projector onto the Bell vector (|00⟩ + |11⟩)/√2. -/
def bell : Matrix Pair Pair ℂ :=
  of fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1/2 else 0

/-- The common Hamiltonian on each adjacent pair. -/
def term : Matrix Pair Pair ℂ := -bell

/-- The one-sweep step is small enough to meet n ≥ 2β at n = 1. -/
def time : ℝ := Real.log (4 / 3)

/-- The parameter is positive and at most one half. -/
theorem small : 0 < time ∧ 2 * time ≤ 1 :=
  ⟨Real.log_pos (by norm_num),
    by unfold time; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]⟩

/-- The local matrix is self-adjoint and idempotent. -/
theorem projection : bell.IsHermitian ∧ bell * bell = bell := by
  constructor
  · ext ⟨x,y⟩ ⟨a,b⟩
    simp [bell, and_comm]
    split <;> simp [map_ofNat]
  · ext ⟨x,y⟩ ⟨a,b⟩
    cases x <;> cases y <;> cases a <;> cases b <;>
      norm_num [bell, Matrix.mul_apply, Fintype.sum_prod_type]

/-- In every placement the Hamiltonian is Hermitian and norm-bounded by one. -/
theorem placed {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E]
    (e : ι ≃ E × Pair) :
    (lift e term).IsHermitian ∧ ‖lift e term‖ ≤ 1 := by
  have hh : (lift e term)ᴴ = lift e term := by
    rw [lift_adjoint, term, Matrix.conjTranspose_neg, projection.1.eq]
  have hs : lift e term * lift e term = -(lift e term) := by
    rw [lift_mul, term, neg_mul_neg, projection.2]
    ext i j
    simp [lift]
    split <;> simp
  have hn := CStarRing.norm_star_mul_self (x := lift e term)
  rw [Matrix.star_eq_conjTranspose, hh, hs, norm_neg] at hn
  exact ⟨hh, by nlinarith [sq_nonneg (‖lift e term‖ - 1)]⟩

/-- Both qubits participate in an actual off-diagonal coupling. -/
theorem coupling : term (true,true) (false,false) = -1/2 := by
  norm_num [term, bell]

/-- Explicit local gate at time log(4/3). -/
def gate : Matrix Pair Pair ℂ := 1 + (1/3 : ℂ) • bell

/-- The gate is an exact imaginary-time filter of the same local interaction. -/
theorem exponential : filterOp term time = gate := by
  have he : Complex.exp (time : ℂ) = 4/3 := by
    rw [time, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  rw [filterOp, term, neg_smul, smul_neg, neg_neg]
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  let y := bell *ᵥ x
  have hy : bell *ᵥ y = y := by rw [show y = bell *ᵥ x from rfl, Matrix.mulVec_mulVec, projection.2]
  have h₁ : NormedSpace.exp (time • bell) *ᵥ y = (4/3 : ℂ) • y := by
    rw [← he]
    apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
    rw [Matrix.smul_mulVec, hy]
    ext a
    simp [Complex.real_smul]
  have h₀ : NormedSpace.exp (time • bell) *ᵥ (x-y) = x-y := by
    have hz : (time • bell) *ᵥ (x-y) = (0:ℂ) • (x-y) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_sub, hy, show bell *ᵥ x = y from rfl,
        sub_self, smul_zero, zero_smul]
    rw [Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen _ _ _ hz,
      Complex.exp_zero, one_smul]
  rw [← sub_add_cancel x y, Matrix.mulVec_add, h₀, h₁, sub_add_cancel,
    gate, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    show bell *ᵥ x = y from rfl]
  ext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The local gate formula also gives the physical filter on the whole register. -/
theorem inserted {ι E : Type} [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E]
    (e : ι ≃ E × Pair) : filterOp (lift e term) time = lift e gate := by
  rw [LocalFilter.filter_lift, exponential]

end Qatlib.Papers.QImagTime19.MainResults.BellFilter
