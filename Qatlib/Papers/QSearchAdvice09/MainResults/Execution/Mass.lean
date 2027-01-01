/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Report
public import Qatlib.Concepts.Execution.Programs.Execution.CircuitCompile.InstrumentCircuitTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Branch amplitudes for adaptive search with mixed states

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}

/-- The squared Hilbert--Schmidt norm of a branch amplitude. This is
its probability when the branch density is A A†. -/
def mass (A : Operator d) : ℝ := (Matrix.trace (A * Aᴴ)).re

/-- Entries of the amplitude include the reference system purifying the input. -/
theorem entries (A : Operator d) :
    mass A = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [mass,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,
    Complex.ofReal_re]

/-- Mass is nonnegative, including at zero-probability nodes. -/
theorem positive (A : Operator d) : 0 ≤ mass A := by
  rw [entries]
  positivity

/-- A complete family of Kraus operators preserves the sum of masses. -/
theorem split {s : ℕ} {K : Fin s → Operator d} (hk : ∑ i, (K i)ᴴ * K i = 1)
    (A : Operator d) : ∑ i, mass (K i * A) = mass A := by
  have hid (i : Fin s) :
      Matrix.trace (K i * A * (K i * A)ᴴ) = Matrix.trace (Aᴴ*((K i)ᴴ*K i)*A) := by
    rw [Matrix.trace_mul_comm,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [mass,hid,← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,
    ← Finset.mul_sum,hk,Matrix.mul_one]
  rw [Matrix.trace_mul_comm]

/-- A unitary preserves the same branch mass. -/
theorem gate {G : Operator d} (hg : G ∈ unitaryGroup (Fin d) ℂ) (A : Operator d) :
    mass (G*A) = mass A := by
  have h : Gᴴ * G = 1 := hg.1
  rw [mass,Matrix.trace_mul_comm,conjTranspose_mul,← Matrix.mul_assoc _ G A,
    Matrix.mul_assoc Aᴴ,h,Matrix.mul_one,Matrix.trace_mul_comm]
  rfl

/-- Sum of masses over a candidate set, before any averaging. -/
def total (S : Finset (Fin n)) (A : Fin n → Operator d) := ∑ x ∈ S, mass (A x)

/-- Coherence is large when the oracle inputs have yet to be distinguished. -/
def coherence (S : Finset (Fin n)) (A : Fin n → Operator d) := mass (∑ x ∈ S, A x)

/-- The covariance factors used in the proof evolve by left multiplication. -/
theorem branch (G A : Operator d) : conjBranch G (A*Aᴴ) = (G*A)*(G*A)ᴴ := by
  change G * (A*Aᴴ) * Gᴴ = _
  simp only [conjTranspose_mul,Matrix.mul_assoc]

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
