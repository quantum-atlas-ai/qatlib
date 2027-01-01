/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
public import Qatlib.Papers.QImagTime19.MainResults.Resource.SiteOrder
public import Qatlib.Papers.QImagTime19.MainResults.MarginalControl

@[expose] public section

/-!
# Local Pauli tomography on the selected QITE sites

Use all tensor products of I, X, Y and Z on the actual selected sites.
Their moments reconstruct the reduced matrix used by the local solver.
The identity entry of a normalized input is known. The number of
entries is distinct from a count of independent preparations or of
joint measurement settings.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.PauliClifford.PauliBasis
open LocalSupport LocalFilter LatticeSupport SiteOrder

variable {N : ℕ} (S : Finset (Fin N))

/-- A local Pauli label, in exactly the site order used for compilation. -/
abbrev Label := Fin S.card → Fin 4

/-- The observable on the original physical coordinates of S. -/
def test (w : Label S) : Matrix (S → Bool) (S → Bool) ℂ :=
  (pauliWord w).submatrix (compact S) (compact S)

theorem hermitian (w : Label S) : (test S w).IsHermitian := by
  unfold Matrix.IsHermitian test
  rw [Matrix.conjTranspose_submatrix, word_adjoint]

theorem unitary (w : Label S) : test S w ∈ Matrix.unitaryGroup (S → Bool) ℂ := by
  have h := word_unitary w
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h ⊢
  rw [test, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h,
    Matrix.submatrix_one_equiv]

/-- The full table includes one identity string. -/
theorem entries : Fintype.card (Label S) = 4 ^ S.card := by simp [Label]

/-- Exact moments of any local matrix. -/
def moments (ρ : Matrix (S → Bool) (S → Bool) ℂ) (w : Label S) : ℂ :=
  (test S w * ρ).trace

/-- The moment is the expectation of the full-register observable
with the identity on all other sites. -/
theorem on_state (ψ : State (Bits N)) (w : Label S) :
    moments S (marginal S ψ) w = inner ℂ ψ (act (lift (splitSites S) (test S w)) ψ) := by
  rw [moments, marginal_eq]
  exact FilterIdentity.test ((splitSites S).trans (Equiv.prodComm _ _)) _ _

/-- Each entry is real on the physical input. -/
theorem real_value (ψ : State (Bits N)) (w : Label S) :
    ((moments S (marginal S ψ) w).re : ℂ) = moments S (marginal S ψ) w := by
  apply Complex.conj_eq_iff_re.mp
  have hm : (marginal S ψ).IsHermitian := by
    rw [marginal_eq]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  change star (test S w * marginal S ψ).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hm.eq, (hermitian S w).eq,
    Matrix.trace_mul_comm]
  rfl

/-- The physical signal lies in the unit disk. -/
theorem bounded {ψ : State (Bits N)} (hψ : ‖ψ‖ = 1) (w : Label S) :
    ‖moments S (marginal S ψ) w‖ ≤ 1 := by
  rw [on_state]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_act_unitary (lift_unitary _ (unitary S w)), hψ, one_mul]

/-- Assemble a local matrix from a table of measured or estimated moments. -/
def reconstruct (t : Label S → ℂ) : Matrix (S → Bool) (S → Bool) ℂ :=
  ∑ w, ((1/2 : ℂ) ^ S.card * t w) • test S w

/-- Exact recovery, also valid for singular and unnormalized matrices. -/
theorem recovery (ρ : Matrix (S → Bool) (S → Bool) ℂ) :
    reconstruct S (moments S ρ) = ρ := by
  let e := compact S
  let A := ρ.submatrix e.symm e.symm
  have ht (w : Label S) : moments S ρ w = (pauliWord w * A).trace := by
    have h : ρ = A.submatrix e e := by ext; simp [A]
    unfold moments test
    rw [h, Matrix.submatrix_mul_equiv _ _ _ e]
    exact e.sum_comp (fun x => (pauliWord w * A) x x)
  ext x y
  have h := congrArg (fun M => M (e x) (e y)) (word_expansion A).symm
  simp only [Matrix.sum_apply, Matrix.smul_apply, pauliCoefficient] at h
  simp only [reconstruct, Matrix.sum_apply, Matrix.smul_apply, ht]
  simpa only [A, test, e, Matrix.submatrix_apply, Equiv.symm_apply_apply] using h

end Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
