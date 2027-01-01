/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Endpoints
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Interval
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Symmetry
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The symmetric adiabatic minimization example

Use Eqs. (13), (16)–(20) of arXiv:quant-ph/0201031v1, the example
cited in Section VI of arXiv:1411.4028v1. The prefactor in Eq. (18)
is the number of triples containing one prescribed bit. The run
uses the positive cost Hamiltonian and starts at its driver's
ground state, with the physical duration factored out of the path.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution

/-- Euclidean ket space of the full n-bit register. -/
abbrev Register (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- The coefficient of nI−B in the initial Hamiltonian of Eq. (18). -/
def coefficient (n : ℕ) : ℝ := ((n-1).choose 2 : ℝ) / 2

/-- Initial Hamiltonian with one transverse term per incident triple. -/
def start (n : ℕ) : Register n →L[ℂ] Register n :=
  (coefficient n:ℂ) • ((n:ℂ) • 1 - op (mixer (Fin n)))

/-- Terminal energy in the computational basis, with q = 3. -/
def finish (n : ℕ) : Register n →L[ℂ] Register n := op (driver cost)

/-- Linear path of Eq. (20) on scaled time 0 ≤ s ≤ 1. -/
def path (n : ℕ) := line (start n) (finish n)

/-- Full Schrödinger evolution at physical runtime T and scaled time s. -/
def run (n : ℕ) (T s : ℝ) : Register n := U (path n) T s (uniform (Fin n))

/-- The true distribution upon measurement of the evolved state. -/
def mass (n : ℕ) (T s : ℝ) (x : Fin n → Bool) := ‖run n T s x‖^2

/-- The coefficient is always nonnegative. -/
theorem coefficient_nonneg (n : ℕ) : 0 ≤ coefficient n := by unfold coefficient; positivity

private theorem scaled_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (a : ℝ) (k : ℕ) {B : E →L[ℂ] E} (hb : IsSelfAdjoint B) :
    IsSelfAdjoint ((a:ℂ) • ((k:ℂ) • 1 - B)) := by
  simp [IsSelfAdjoint,hb.star_eq]

/-- The transverse Hamiltonian is self-adjoint. -/
theorem start_self (n : ℕ) : IsSelfAdjoint (start n) :=
  scaled_self _ _ (self_op mixer_hermitian)

/-- Continuity of the path on the entire real line. -/
theorem path_continuous (n : ℕ) : Continuous (path n) := (smooth_line _ _).continuous

/-- Self-adjointness holds for every scaled time. -/
theorem path_self (n : ℕ) : ∀ s, IsSelfAdjoint (path n s) :=
  line_self (start_self n) (self_op (driver_hermitian _))

/-- Actual state at the beginning of the run. -/
theorem run_zero (n : ℕ) (T : ℝ) : run n T 0 = uniform (Fin n) := by
  rw [run,initial (path_continuous n)]
  rfl

/-- The physical solution has unit norm at every time. -/
theorem run_norm (n : ℕ) (T s : ℝ) : ‖run n T s‖ = 1 :=
  (state_norm (path_continuous n) (path_self n) T (uniform _) s).trans uniform_norm

/-- The Born weights sum to one. -/
theorem mass_total (n : ℕ) (T s : ℝ) : ∑ x, mass n T s x = 1 := by
  exact (EuclideanSpace.norm_sq_eq (run n T s)).symm.trans
    ((congrArg (fun r : ℝ => r^2) (run_norm n T s)).trans (one_pow 2))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
