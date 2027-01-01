/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the direct first-order edge test and indirect transitions

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

open BasisChange

/-- The off-diagonal perturbation printed in Section 2.3. -/
def edges (γ n : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (-γ) • !![0, Real.sqrt (3*n), 0, 0;
    Real.sqrt (3*n), 0, 2*Real.sqrt (2*n), 0;
    0, 2*Real.sqrt (2*n), 0, 3*Real.sqrt n;
    0, 0, 3*Real.sqrt n, 0]

/-- The endpoints are degenerate at the crude rate. The restriction
of the first perturbation to their two-dimensional span vanishes. -/
theorem isolated (hn : 0 < n) :
    H0old (1/(3*n)) n 0 0 = -1 ∧ H0old (1/(3*n)) n 3 3 = -1 ∧
      ∀ i j : Fin 4, (i = 0 ∨ i = 3) → (j = 0 ∨ j = 3) → edges (1/(3*n)) n i j = 0 := by
  refine ⟨rfl,?_,?_⟩
  · change -(1/(3*n)*(3*n)) = -1
    field_simp
  intro i j hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [edges]

/-- Figure 6c, retaining also the order square-root terms. -/
def old (γ n : ℝ) := H0old γ n + edges γ n

/-- The full first perturbation connects the endpoints after three
applications. Zero direct entry does not imply exact absence of flow. -/
theorem indirect (γ n : ℝ) :
    (old γ n ^ 3) 0 3 =
      (-γ)^3 * Real.sqrt (3*n) * (2*Real.sqrt (2*n)) * (3*Real.sqrt n) := by
  rw [pow_succ,pow_two]
  simp [old,edges,H0old,mul_apply,Fin.sum_univ_four]
  ring

/-- The length-three path is present even at the first-order estimate. -/
theorem third_order (hn : 0 < n) :
    (old (1/(3*n)) n ^ 3) 0 3 ≠ 0 := by
  rw [indirect]
  have h : (0:ℝ) < 1/(3*n) := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h.ne'))
    (by positivity)) (by positivity)) (by positivity)

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
