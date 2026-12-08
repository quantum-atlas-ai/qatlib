/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumFEM15.MassMatrixNorm
import all Qatlib.Papers.QuantumFEM15.MassMatrixNorm
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Classical Matrix.Norms.L2Operator

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W : Matrix ι ι ℂ) (hW : W.IsHermitian) (s : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ j, (Finset.univ.filter (fun i => W i j ≠ 0)).card ≤ s)
    (hentry : ∀ i j, ‖W i j‖ ≤ M) :
    ‖W‖ ≤ (s : ℝ) * M :=
  Qatlib.Papers.QuantumFEM15.mass_matrix_norm_le W hW s M hM hs hentry

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.QuantumFEM15.mass_matrix_norm_le
    ``Qatlib.Papers.NonSparseHam09.MainResults.lemma1_norm_chain
