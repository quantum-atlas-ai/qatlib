/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms.Fold
public import Qatlib.Papers.QAOABddOcc14.MainResults.Expansion.Aggregate
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The four-sine formula, its true remainder and the measured aggregate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms

variable {n : ℕ}

open scoped BigOperators
open Moments Incidence Readout

variable {A : E3Instance n} {p : Triple n}

/-- Right side of (25), averaged over exterior bits. Extending that
average to the whole cube does not change any exterior character. -/
def contribution (A : E3Instance n) (γ : ℝ) (p : Triple n) : ℝ :=
  (A.d p : ℝ)/8 * 𝔼 x, (wave A p γ x 1 1 + wave A p γ x 1 (-1) +
    wave A p γ x (-1) 1 + wave A p γ x (-1) (-1))

/-- From (8) to (25) using the physical negative phase and the three
fields of (21), with no independent-field assumption. -/
theorem equation25 (hp : p ∈ presentTriples A) (γ : ℝ) :
    1/2 * signal A γ p = contribution A γ p := by
  rw [signal,← average_fill p,Finset.expect_comm]
  simp_rw [fold hp,← Finset.mul_expect,four]
  rw [← Finset.mul_expect,contribution]
  ring

/-- The measured objective is the sum of these terms over the active
equations, with the phase convention printed in (7). -/
theorem measured (A : E3Instance n) (γ : ℝ) :
    qaoaExp A (-γ) (Real.pi/4) =
      ∑ p ∈ presentTriples A, contribution A γ p := by
  rw [physical,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hp => equation25 hp γ

open Expansion

/-- The actual term on the right of (25) is approximated by the linear
term and the supported higher odd powers, with half the displayed error
budget of the Taylor estimate. -/
theorem error {D k : ℕ} (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D)
    (hd : 0 < D) (hk : Odd k) (γ : ℝ) :
    |contribution A γ p - (1/2 * γ + highPart A k p γ)| ≤
      1/2 * (9 * Real.sqrt D * |γ|)^(k+2) := by
  rw [← equation25 hp,← split_linear hp hk,← mul_sub,abs_mul,abs_of_pos (by norm_num)]
  exact mul_le_mul_of_nonneg_left (clause_error hp hb hd hk γ) (by norm_num)

end Qatlib.Papers.QAOABddOcc14.MainResults.FourTerms
