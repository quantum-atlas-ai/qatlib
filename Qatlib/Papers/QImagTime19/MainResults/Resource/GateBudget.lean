/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Mathlib.Data.Nat.Basic

/-!
# Gate budget for a QITE update on q selected qubits

This counts an exact synthesis over arbitrary single-qubit gates and
CNOT. The count does not include tomography, solution of a classical
linear system, or approximation of continuous parameters in a discrete
basis. See arXiv:1901.07653v3, p. 8, Eq. (36).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource

/-- Upper bound for one local unitary without scratch qubits. -/
def gateBudget (q : ℕ) : ℕ := 768 * (q+1)^3 * 4^q

/-- A uniform support bound can be used even when supports change
between consecutive steps. -/
theorem gateBudget_mono {r q : ℕ} (h : r ≤ q) : gateBudget r ≤ gateBudget q :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _))
    (Nat.pow_le_pow_right (by decide) h)

/-- A single phase correction fits the count even at the empty support. -/
theorem gateBudget_pos (q : ℕ) : 1 ≤ gateBudget q :=
  Nat.le_trans (show 1 ≤ gateBudget 0 by decide) (gateBudget_mono (Nat.zero_le q))

end Qatlib.Papers.QImagTime19.MainResults.Resource
