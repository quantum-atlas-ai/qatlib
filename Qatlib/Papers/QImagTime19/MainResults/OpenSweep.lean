/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.BellFilter

/-!
# A four-site sweep in the order 12, 34, 23

We use one common bond Hamiltonian on a homogeneous open chain and a
product input. In Eq. (43) of arXiv:1901.07653v3 the rightmost factor
acts first. Here the two disjoint end links precede the middle link.
This is neither a periodic chain nor a prescribed left-to-right sweep.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OpenSweep

open Matrix ChainCut BellFilter FilterScale LocalSupport
open scoped Matrix.Norms.L2Operator

/-- The four physical qubits, with the central cut exposed. -/
abbrev Register := Pair × Pair

/-- Extract 12, 34 and 23 in application order. -/
def sites : Fin 3 → Register ≃ Pair × Pair :=
  ![Equiv.prodComm _ _, Equiv.refl _, ChainCut.split Bool Bool]

/-- Each link carries the same two-site interaction. -/
def terms (j : Fin 3) : Matrix Register Register ℂ := lift (sites j) term

/-- Each inserted Hamiltonian is Hermitian and its ℓ² operator norm is at most one. -/
theorem admissible (j : Fin 3) : (terms j).IsHermitian ∧ ‖terms j‖ ≤ 1 := placed (sites j)

/-- Coefficient of |00⟩ at a two-bit label. -/
def zeroPair (x : Pair) : ℂ := if x = (false,false) then 1 else 0

/-- Product input |0000⟩. -/
def initial : State Register := state (Equiv.refl _) (vecMulVec zeroPair zeroPair)

/-- This is the normalized computational basis vector with all four bits zero. -/
theorem input :
    initial = EuclideanSpace.single ((false,false),(false,false)) 1 ∧ ‖initial‖ = 1 := by
  have he : initial = EuclideanSpace.single ((false,false),(false,false)) 1 := by
    ext ⟨a,b⟩
    by_cases ha : a = (false,false) <;> by_cases hb : b = (false,false) <;>
      simp [initial, state, zeroPair, vecMulVec_apply, ha, hb]
  exact ⟨he, by simp [he]⟩

/-- The three factors of the unnormalized expression in Eq. (43). -/
def raw : State Register :=
  act (filterOp (terms 2) time)
    (act (filterOp (terms 1) time) (act (filterOp (terms 0) time) initial))

/-- The one-sweep output normalized at the end. -/
def output : State Register := normalize raw

private theorem nested (A : Matrix Register Register ℂ) (x : State Register) :
    imaginaryStep A time (normalize x) = normalize (act (filterOp A time) x) := by
  by_cases hx : x = 0
  · subst x
    simp [normalize, imaginaryStep, act]
  have hp := norm_pos_iff.mpr hx
  change normalize (act (filterOp A time) (normalize x)) = _
  rw [show normalize x = ((‖x‖ : ℝ) : ℂ)⁻¹ • x from rfl, act_smul]
  rw [normalize, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    Complex.ofReal_mul, Complex.ofReal_inv, _root_.mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')), mul_one]
  rfl

/-- The same state results from the library sequence renormalizing at every link. -/
theorem sequence : trotterSeq terms time initial 3 = output := by
  change imaginaryStep (terms 2) time (imaginaryStep (terms 1) time
    (normalize (act (filterOp (terms 0) time) initial))) = _
  rw [nested, nested]
  rfl

/-- The output has unit norm. -/
theorem normalized : ‖output‖ = 1 := by
  rw [← sequence]
  exact trotterSeq_norm_eq_one terms time input.2 3

/-- A single application on |00⟩ yields amplitudes 7/6 and 1/6. -/
def ends (x : Pair) : ℂ := if x.1 = x.2 then if x.1 then 1/6 else 7/6 else 0

private theorem pair_action : gate *ᵥ zeroPair = ends := by
  funext x
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;>
    norm_num [gate,bell,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      Matrix.one_apply, zeroPair, ends]

/-- After the two end factors the flattening still has product form. -/
theorem end_links :
    amplitude (Equiv.refl _) (act (filterOp (terms 1) time)
      (act (filterOp (terms 0) time) initial)) = vecMulVec ends ends := by
  rw [terms, terms, inserted, inserted]
  change amplitude (Equiv.refl _) (act (lift (Equiv.refl _) gate)
    (act (FilterIdentity.exterior (Equiv.refl _) gate) initial)) = _
  rw [amplitude_act, FilterIdentity.outside_action, initial, amplitude_state,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, pair_action, Matrix.vecMul_transpose, pair_action]

/-- The central two-site filter is the sole crossing in this schedule. -/
theorem flattening :
    amplitude (Equiv.refl _) raw = cross gate (vecMulVec ends ends) := by
  rw [raw, terms, inserted]
  exact (physical gate _).trans (congrArg (cross gate) end_links)

end Qatlib.Papers.QImagTime19.MainResults.OpenSweep
