/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Squared norm of a truncated Taylor history

[Shao2020Diagonalizable], Eqs. (14)–(16) of the
[fixed preprint](https://arxiv.org/pdf/1912.08015v3), attach a Taylor
coefficient to each orthogonal history label. In its squared norm that
coefficient contributes its squared modulus, including the squared
factorial denominator. The terminal label contributes once.
-/

@[expose] public section

open scoped BigOperators

namespace Qatlib.Papers.DiagMatEig19

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Taylor coefficient multiplying the state at one history label. -/
noncomputable def taylorCoefficient (z : ℂ) (j : ℕ) : ℂ :=
  z ^ j / j.factorial

/-- The squared coefficient mass of one Taylor block. -/
noncomputable def taylorWeight (z : ℂ) (k : ℕ) : ℝ :=
  ∑ j : Fin (k + 1), ‖taylorCoefficient z j.val‖ ^ 2

/-- Squared norm of the orthogonal history labels, including the final time slice. -/
noncomputable def taylorHistoryMass {m : ℕ} (z : ℂ) (k : ℕ)
    (base : Fin m → E) (terminal : E) : ℝ :=
  (∑ p, ∑ j : Fin (k + 1), ‖taylorCoefficient z j.val • base p‖ ^ 2) + ‖terminal‖ ^ 2

/-- The history mass factors into the Taylor weight and base-slice mass plus the terminal mass. -/
theorem taylor_history_mass_eq {m : ℕ} (z : ℂ) (k : ℕ)
    (base : Fin m → E) (terminal : E) :
    taylorHistoryMass z k base terminal =
      taylorWeight z k * (∑ p, ‖base p‖ ^ 2) + ‖terminal‖ ^ 2 := by
  unfold taylorHistoryMass taylorWeight
  simp only [norm_smul, mul_pow, Finset.sum_mul, Finset.mul_sum]

end Qatlib.Papers.DiagMatEig19
