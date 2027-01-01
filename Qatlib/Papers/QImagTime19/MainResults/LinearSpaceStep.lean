/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Conditional arithmetic bounds for QITE

These inequalities use a supplied per-term charge and domain width.
The local time estimate assumes both a uniform domain bound and
at most N terms. The arithmetic space estimate allows a separate
workspace of size Nq.

For the actual original-register circuits of [QImagTime19], see
`Resource.KnownCost.global` and `Resource.KnownCost.local_linear`.
The latter derives the term count from site incidence and requires
clustering on a chosen Trotter order. See `Resource.PrefixCost` for
the extra executions needed by a sampling protocol.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults

open scoped BigOperators

/-- Space of a QITE step: the register has `N` qubits and the local unitary acts
on `N_q ≤ N` of them, so the total footprint `N + N_q` is at most `2N`, linear
in `N`. -/
theorem qite_step_space_linear (N Nq : ℕ) (h : Nq ≤ N) :
    ((N : ℝ) + (Nq : ℝ)) ≤ 2 * (N : ℝ) := by
  have h' : (Nq : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
  linarith

/-- Time of a QITE step with a bounded domain: if the per-term cost is
`e^{c N_q}` and the unitary acts on at most `D` qubits, then a step over `m ≤ N`
terms costs at most `N e^{c D}`, linear in `N`. -/
theorem qite_step_time_polynomial_local (N m Nq D : ℕ) (c : ℝ)
    (hm : m ≤ N) (hNq : Nq ≤ D) (hc : 0 ≤ c) :
    (m : ℝ) * Real.exp (c * (Nq : ℝ)) ≤ (N : ℝ) * Real.exp (c * (D : ℝ)) := by
  have hm' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
  have hNq' : (Nq : ℝ) ≤ (D : ℝ) := by exact_mod_cast hNq
  have hexp : Real.exp (c * (Nq : ℝ)) ≤ Real.exp (c * (D : ℝ)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hNq' hc
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  calc (m : ℝ) * Real.exp (c * (Nq : ℝ))
      ≤ (N : ℝ) * Real.exp (c * (Nq : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
    _ ≤ (N : ℝ) * Real.exp (c * (D : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hexp hNnonneg

/-- Conditional estimate under the stated polylogarithmic bound
on Nq. The integer lattice bound for the physical circuit is in
`Resource.GlobalCost.global_bound`. -/
theorem qite_step_time_quasipolynomial_global (N m Nq : ℕ) (c C ε : ℝ) {k d : ℕ}
    (hm : m ≤ N)
    (hNq : (Nq : ℝ) ≤
      (k : ℝ) * (2 * C) ^ d * (Real.log (2 * Real.sqrt 2 * (N : ℝ) ^ 2 / ε)) ^ d)
    (hc : 0 ≤ c) :
    (m : ℝ) * Real.exp (c * (Nq : ℝ)) ≤
      (N : ℝ) * Real.exp (c * ((k : ℝ) * (2 * C) ^ d *
        (Real.log (2 * Real.sqrt 2 * (N : ℝ) ^ 2 / ε)) ^ d)) := by
  have hm' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
  have hexp : Real.exp (c * (Nq : ℝ)) ≤
      Real.exp (c * ((k : ℝ) * (2 * C) ^ d *
        (Real.log (2 * Real.sqrt 2 * (N : ℝ) ^ 2 / ε)) ^ d)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hNq hc
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  calc (m : ℝ) * Real.exp (c * (Nq : ℝ))
      ≤ (N : ℝ) * Real.exp (c * (Nq : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
    _ ≤ (N : ℝ) * Real.exp (c * ((k : ℝ) * (2 * C) ^ d *
        (Real.log (2 * Real.sqrt 2 * (N : ℝ) ^ 2 / ε)) ^ d)) := by
        exact mul_le_mul_of_nonneg_left hexp hNnonneg

/-- **Cost of a QITE time step (main text p. 2, "Cost of QITE").**  Space is
linear in `N` and, for a bounded local domain, time is linear (hence
polynomial) in `N`. -/
theorem qite_step_cost_linear_space_polynomial_time (N m Nq D : ℕ) (c : ℝ)
    (hm : m ≤ N) (hNq : Nq ≤ D) (hNqN : Nq ≤ N) (hc : 0 ≤ c) :
    ((N : ℝ) + (Nq : ℝ)) ≤ 2 * (N : ℝ) ∧
      (m : ℝ) * Real.exp (c * (Nq : ℝ)) ≤ (N : ℝ) * Real.exp (c * (D : ℝ)) :=
  ⟨qite_step_space_linear N Nq hNqN, qite_step_time_polynomial_local N m Nq D c hm hNq hc⟩

end Qatlib.Papers.QImagTime19.MainResults
