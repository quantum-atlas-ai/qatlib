/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.NestedComm

/-!
# Double-bracket flow and its Hermitian generator

The finite matrix identities compare the two displays in §1.2 of the fixed arXiv edition.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.MatrixAlgebra

namespace Qatlib.Papers.BracketFlow22.MainResults

variable {D : Type*} [Fintype D]

/-- The right-hand side of the double-bracket equation on page 2. -/
noncomputable def flowRhs (V H : Matrix D D ℂ) : Matrix D D ℂ :=
  NestedComm.comm (NestedComm.comm V H) H

/-- The literal right-hand side in the next display, with the extra factor of (i). -/
noncomputable def printedRhs (V H : Matrix D D ℂ) : Matrix D D ℂ :=
  Complex.I • flowRhs V H

/-- The instantaneous generator named in the sentence below the page-3 display. -/
noncomputable def flowGenerator (V H : Matrix D D ℂ) : Matrix D D ℂ :=
  (-Complex.I) • NestedComm.comm V H

/-- For Hermitian inputs the inner commutator is skew-Hermitian. -/
theorem comm_adjoint (V H : Matrix D D ℂ) (hV : V.IsHermitian) (hH : H.IsHermitian) :
    (NestedComm.comm V H)ᴴ = -(NestedComm.comm V H) := by
  simp only [NestedComm.comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hV.eq, hH.eq]
  abel

/-- The double bracket of page 2 preserves the Hermitian tangent space. -/
theorem flow_rhs_hermitian (V H : Matrix D D ℂ)
    (hV : V.IsHermitian) (hH : H.IsHermitian) : (flowRhs V H).IsHermitian := by
  have heq : flowRhs V H = NestedComm.nested H H V := by
    simp only [flowRhs, NestedComm.nested, NestedComm.comm]
    noncomm_ring
  rw [heq]
  exact NestedComm.nested_hermitian H H V hH hH hV

/-- The generator (-i[V,H]) on page 3 is Hermitian for Hermitian inputs. -/
theorem flow_generator_hermitian (V H : Matrix D D ℂ)
    (hV : V.IsHermitian) (hH : H.IsHermitian) : (flowGenerator V H).IsHermitian := by
  change ((-Complex.I) • NestedComm.comm V H)ᴴ = (-Complex.I) • NestedComm.comm V H
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_neg_I,
    comm_adjoint V H hV hH, smul_neg, neg_smul]

/-- The named generator gives the page-2 derivative via the usual Heisenberg commutator. -/
theorem heisenberg_eq_flow_rhs (V H : Matrix D D ℂ) :
    Complex.I • NestedComm.comm (flowGenerator V H) H = flowRhs V H := by
  simp only [flowGenerator, flowRhs, NestedComm.comm, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The extra factor in the printed display makes the derivative skew-Hermitian. -/
theorem printed_adjoint (V H : Matrix D D ℂ) (hV : V.IsHermitian) (hH : H.IsHermitian) :
    (printedRhs V H)ᴴ = -(printedRhs V H) := by
  simp only [printedRhs, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    (flow_rhs_hermitian V H hV hH).eq, neg_smul]

end Qatlib.Papers.BracketFlow22.MainResults
