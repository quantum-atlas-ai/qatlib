/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.CopyExponentialPrecision

@[expose] public section

/-!
# Dephased density evolution and basis probabilities

Dephasing preserves the computational-basis probabilities and yields a
density operator whose Hamiltonian evolution acts by the corresponding basis
phases. For the density-exponentiation step in [BaskaranEtAl2023], Eq. (16),
the finite fresh-copy simulation uses copies of this dephased density and
controls reference-extended output in trace norm. Phase estimation and its
sampling and controlled-operation costs require separate guarantees.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.DensityKernels.MatrixProducts

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.FreshCopyExec.QpeConsumers (freshCopyReferenceRun)
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Computational-basis dephasing retains only the diagonal. -/
def basisDephase {d : ℕ} (ρ : Operator d) : Operator d :=
  Matrix.diagonal ρ.diag

/-- A basis population is unchanged by dephasing. -/
@[simp] theorem basis_dephase_diagonal {d : ℕ} (ρ : Operator d) (i : Fin d) :
    basisDephase ρ i i = ρ i i := by
  simp [basisDephase, Matrix.diag]

/-- Removing off-diagonal entries preserves positivity and unit trace of a density operator. -/
theorem basis_dephase_density {d : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ) :
    IsDensityOperator (basisDephase ρ) := by
  exact ⟨Matrix.PosSemidef.diagonal (fun _ => hρ.1.diag_nonneg),
    (Matrix.trace_diagonal _).trans hρ.2⟩

/-- Each diagonal population gives its own basis phase under the dephased generator. -/
theorem basis_dephase_evolution_eq_diagonal {d : ℕ} (ρ : Operator d) (t : ℝ) :
    HamiltonianEvolution (basisDephase ρ) t =
      Matrix.diagonal (fun i => Complex.exp ((-Complex.I * (t : ℂ)) * ρ i i)) := by
  rw [HamiltonianEvolution, basisDephase, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Pi.exp_def, Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.diag]

/-- A run with `n` fresh copies of the dephased density approximates its
Hamiltonian conjugation on positive inputs, including a reference register. -/
theorem basis_dephase_fresh_copy_error {d : ℕ} {ρ : Operator d} (hρ : IsDensityOperator ρ)
    (t : ℝ) (n : ℕ) (hn : 0 < n) (a : ℕ)
    (X : Matrix (Fin d × Fin a) (Fin d × Fin a) ℂ) (hX : X.PosSemidef) :
    let U := TensorGate (HamiltonianEvolution (basisDephase ρ) t) (1 : Operator a)
    (freshCopyReferenceRun (basisDephase ρ) (List.replicate n (t / (n : ℝ))) a X -
      U * X * Uᴴ).traceNorm ≤ 8 * t ^ 2 / (n : ℝ) * X.traceNorm :=
  copy_fresh_actual_global_exponential_error d a (basisDephase ρ) t n X
    (basis_dephase_density hρ) hX hn

end Qatlib.Concepts.DensityKernels.MatrixProducts
